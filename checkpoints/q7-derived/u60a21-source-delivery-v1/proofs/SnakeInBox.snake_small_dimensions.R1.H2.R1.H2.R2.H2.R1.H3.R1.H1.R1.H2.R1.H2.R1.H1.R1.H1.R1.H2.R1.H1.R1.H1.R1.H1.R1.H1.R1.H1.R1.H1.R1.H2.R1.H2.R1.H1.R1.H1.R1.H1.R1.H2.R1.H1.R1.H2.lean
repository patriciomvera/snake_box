import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1064700371882249584611865968686)) (leaf 4424149)) (.fork (.fork (leaf 4407791) (leaf 127005338443943)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 478275953455)) (leaf 4587989)) (.fork (.fork (leaf 66526426865689) (leaf 70926889590881)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136905775325399)) (leaf 4227353)) (.fork (.fork (leaf 4210971) (leaf 113810124972175)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 140204444672215)) (leaf 114912858317001)) (.fork (leaf 138004481728715) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4505987)) (leaf 4227373)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1049843277800703140339202981928)) (leaf 4309293))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 58384753)) (leaf 4391289)) (.fork (leaf 4456905) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 29139004497941)) (leaf 98)) (.fork (.fork (leaf 4530727) (leaf 137997098901595)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 141303956299993)) (leaf 1049843277800734667185996464168)) (.fork (leaf 935920755438411884356153589818) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4260121)) (leaf 123709622493385)) (.fork (.fork (leaf 55614063) (leaf 577)) (leaf 4227357))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 99517816152117)) (leaf 53332555767885)) (.fork (.fork (leaf 66527500738601) (leaf 4489665)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66527500738633)) (leaf 99509627953173)) (.fork (.fork (leaf 141304358985951) (leaf 69827109511223)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 476933612333) (leaf 970595771292620742025836265480)) (leaf 861672762837928402911926845468)) (.fork (leaf 655) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 70926889607277)) (leaf 35737416605737)) (.fork (.fork (leaf 453979579121) (leaf 53025075)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 52642485)) (leaf 822024830477183337389646970892)) (.fork (leaf 118208171548823) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332555735117)) (leaf 4309253)) (.fork (.fork (leaf 4522451) (leaf 119311441666201)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4571561) (leaf 469148033815)) (leaf 112707257376845)) (.fork (leaf 1223161534459014884902752075886) (leaf 1044890913106860332580175134758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54319569)) (leaf 437603017411)) (.fork (.fork (leaf 44964896879) (leaf 136904835915945)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 70925010280481)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 473711993635)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 54155709)) (leaf 4505993)) (.fork (.fork (leaf 70927023349823) (leaf 4555239)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 56367819) (leaf 66528037642341)) (leaf 85214231765019)) (.fork (leaf 58399683) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4243755)) (leaf 434515632827)) (.fork (.fork (leaf 58384665) (leaf 125908377215173)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4292893) (leaf 4588003)) (leaf 47833655336967)) (.fork (leaf 137997098901619) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1158785629216065251710269030484)) (leaf 139103322218701)) (.fork (.fork (leaf 4292907) (leaf 633)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 454113813233)) (leaf 4555235)) (.fork (leaf 4555201) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4538829)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 123709622493337) (leaf 56875785)) (leaf 4522465))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 47830836387863)) (leaf 120407194820635)) (.fork (.fork (leaf 123709890896077) (leaf 4555257)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1138976170883411369896697168012)) (leaf 129208120270947)) (.fork (.fork (leaf 4587981) (leaf 120406926254107)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4211019)) (leaf 30238650343447)) (.fork (leaf 83022322917507) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4407687)) (leaf 4407759)) (.fork (.fork (leaf 105014032031895) (leaf 86322064891931)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4522495)) (leaf 138004616012003)) (.fork (leaf 4407711) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 673482904471784551806394269704)) (leaf 87420906365063)) (.fork (.fork (leaf 139103322218653) (leaf 54499815)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4506083) (leaf 4424089)) (leaf 136901614280857)) (.fork (leaf 101715094462601) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 812149115899473287231209766920)) (leaf 635)) (.fork (.fork (leaf 66526426882073) (leaf 70927023808609)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 4506095) (leaf 85214097530899)) (leaf 62129454227497)) (.fork (.fork (leaf 56187573) (leaf 871577492225609516479219892256)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 460154348287)) (leaf 4407703)) (.fork (.fork (leaf 461496689413) (leaf 4268551)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1257824460501553204927940493436)) (leaf 127005875314855)) (.fork (leaf 1188499817268455153417153937504) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4407707)) (leaf 4522421)) (.fork (.fork (leaf 54663675) (leaf 97318389293101)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 119311441764563)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4522431) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4309289)) (leaf 134705812644067)) (.fork (.fork (leaf 64328477483107) (leaf 1158785629363652716749034913876)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4358445)) (leaf 95115071070253)) (.fork (leaf 130) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4473271)) (leaf 86322065793051)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 34636696870927)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4506029) (leaf 78624276406403)) (leaf 4325661)) (.fork (.fork (leaf 31339638497305) (leaf 4456849)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 42951385169)) (leaf 4587977)) (.fork (.fork (leaf 647) (leaf 99509896421429)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4374809) (leaf 1267728283084220674327277469824)) (leaf 52231030431771)) (.fork (leaf 473577759523) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 452637237995)) (leaf 139100905971885)) (.fork (.fork (leaf 92918464454791) (leaf 57219891)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4374829) (leaf 4440477)) (leaf 4456879)) (.fork (leaf 437334549187) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4374811)) (leaf 56171187)) (.fork (.fork (leaf 99516339658901) (leaf 56515293)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4571585) (leaf 136903762043093)) (leaf 70926889394241)) (.fork (leaf 48934106505241) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 125906229502117)) (leaf 4538783)) (.fork (.fork (leaf 4440533) (leaf 649)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4227425) (leaf 30239321546759)) (leaf 114912455172233)) (.fork (.fork (leaf 53332690018391) (leaf 109410601984131)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 475188568873)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 44535388905489) (leaf 140202699514015)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 54352341) (leaf 55630449)) (leaf 653)) (.fork (leaf 85214097530891) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 226)) (leaf 468879565591)) (.fork (.fork (leaf 4243837) (leaf 5021876)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4563499) (leaf 53332690001999)) (leaf 110512261111943)) (.fork (leaf 4588027) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 42280214599)) (leaf 121509793849421)) (.fork (.fork (leaf 58384725) (leaf 4292941)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4424185) (leaf 53221707)) (leaf 123709890928845)) (.fork (leaf 101716973494325) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4440499)) (leaf 114912858284177)) (.fork (.fork (leaf 130307497500845) (leaf 55040553)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 455724622579) (leaf 990405230067978467210733617168)) (leaf 4260161)) (.fork (leaf 99509359501333) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4407683)) (leaf 48934106603603)) (.fork (.fork (leaf 68725718556701) (leaf 4374849)) (leaf 172))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4538849)) (leaf 990414901474535384244131266576)) (.fork (leaf 4227429) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 112706183602245)) (leaf 58186665)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1010224360840251973481320742936)) (leaf 4506063))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 56154801)) (leaf 140200686117039)) (.fork (leaf 123709622509721) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 931005867666333557035696324664)) (leaf 136905775440087)) (.fork (.fork (leaf 112707257344069) (leaf 7129)) (leaf 4235779))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4260159)) (leaf 727958917284696619459446849542)) (.fork (leaf 123710025212113) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4587991)) (leaf 100615985488007)) (.fork (.fork (leaf 57056031) (leaf 105015105904783)) (leaf 4473301))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 140204578824415)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4407767) (leaf 136904835899561)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 85218258280459)) (leaf 62129453998121)) (.fork (.fork (leaf 4473321) (leaf 4260135)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4407727) (leaf 76424849481731)) (leaf 62128917192777)) (.fork (leaf 53331750035473) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1134023806189564056888371396682)) (leaf 55401045)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 72018481422339)) (leaf 4522389))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 841863304062557166928214507588)) (leaf 130304007577645)) (.fork (leaf 464449839883) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4292929)) (leaf 4440531)) (.fork (.fork (leaf 464852542219) (leaf 58384705)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4538779) (leaf 103915728511021)) (leaf 841863303177095435342177665044)) (.fork (leaf 4424105) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 54628696190)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 31339772813353) (leaf 141303956119769)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 762606125262424593148619816980)) (leaf 136904298930377)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 55531042086981)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 455858856691)) (leaf 4497955)) (.fork (.fork (leaf 4473239) (leaf 53332555702301)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 97318390276241)) (leaf 99513654485013)) (.fork (leaf 53959077) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 50467438656)) (leaf 4424169)) (.fork (.fork (leaf 4571573) (leaf 4260209)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 911196409186092210183895384112)) (leaf 469282267927)) (.fork (leaf 631) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4489647)) (leaf 123710025179351)) (.fork (.fork (leaf 117111747322053) (leaf 1129071441495734758279226654792)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 851768033450251791294591041560)) (leaf 4227333)) (.fork (leaf 57039645) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 62127843418185)) (leaf 68727329169461)) (.fork (.fork (leaf 44535523156041) (leaf 457335431929)) (leaf 53582199))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 95118293082253)) (leaf 35737953542169)) (.fork (.fork (leaf 58022805) (leaf 585)) (leaf 61028197523471)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 62127843434569)) (leaf 29140078370853)) (.fork (.fork (leaf 444985893593) (leaf 643)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 127008828350631)) (leaf 4210959)) (.fork (leaf 140204578824383) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1247918824308831417896466317432)) (leaf 114912724033613)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 23641312026627)) (leaf 4391281))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 55237185)) (leaf 454248047345)) (.fork (leaf 58384693) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 135805324288227)) (leaf 52822711)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 437468783299)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 4374827) (leaf 625)) (leaf 452368769771)) (.fork (leaf 4473315) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 827006209981051255601953849358)) (leaf 54532587)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 46734412161093)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 881482221023039860632889884708)) (leaf 4407743)) (.fork (leaf 53332555767837) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 68725987057749)) (leaf 4210987)) (.fork (.fork (leaf 57662313) (leaf 29139004465157)) (leaf 4309291))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 14844950634499)) (leaf 64328209031237)) (.fork (leaf 30238247673863) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53328528793617)) (leaf 135805189939383)) (.fork (.fork (leaf 21441483431939) (leaf 812149115899509319876720754696)) (leaf 54335955))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 70926621089889)) (leaf 461765157637)) (.fork (leaf 4506031) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1188499817268455151218130681952)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53330676293663) (leaf 931005867666333557036501762104)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55220799) (leaf 673482905652448238364382052364)) (leaf 671)) (.fork (leaf 871577492225609516479488393248) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 56335047)) (leaf 123710025162959)) (.fork (.fork (leaf 136901614280873) (leaf 1124114240803434059977488121926)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4276485) (leaf 55974555)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 45636067449) (leaf 33538661785629)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 679)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 106115691372719) (leaf 693292363247137775041065943048)) (leaf 55827081))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 69827243663455)) (leaf 4399639)) (.fork (leaf 62127843385361) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 47782756376)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4276601) (leaf 68727732084829)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 124807791796355)) (leaf 121510330736837)) (.fork (leaf 4358441) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 72019286777859)) (leaf 55253571)) (.fork (.fork (leaf 127008828317795) (leaf 135805726941411)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 114912724066501)) (leaf 4325755)) (.fork (leaf 140204713140347) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 440556167885)) (leaf 4309265)) (.fork (.fork (leaf 57465681) (leaf 112706183602251)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 140203773255855)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 128106594902153) (leaf 140204577906811)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 140202699579599)) (leaf 464718308107)) (.fork (.fork (leaf 53795217) (leaf 18144022454287)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 107212249784323)) (leaf 4571547)) (.fork (leaf 583) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 69825498701903)) (leaf 96217938911367)) (.fork (.fork (leaf 53330676293661) (leaf 53332287234073)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4325757) (leaf 4243717)) (leaf 123709622509769)) (.fork (leaf 68727597867061) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 138004750229731)) (leaf 45501833335)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 1105924)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 49796268086) (leaf 16084304263614980227)) (leaf 119309428007063)) (.fork (leaf 70926889525345) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 96218744414351)) (leaf 106114751783085)) (.fork (.fork (leaf 53017886822) (leaf 827006209981051255601953849414)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 54139323) (leaf 1238016210762704572061983604852)) (leaf 4530727)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 56924943)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 693292364427837482149534138376)) (leaf 4407731)) (.fork (.fork (leaf 58203051) (leaf 53762445)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 66524279136309)) (leaf 53942691)) (.fork (leaf 16079734143533146123) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140204578791547)) (leaf 66526426767385)) (.fork (.fork (leaf 51407077454) (leaf 121510330736797)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4260137) (leaf 139103322218709)) (leaf 53330676293649)) (.fork (leaf 70927023825015) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53385567)) (leaf 4522397)) (.fork (.fork (leaf 140204578660475) (leaf 4276569)) (leaf 4456919))) (.fork (.fork (.fork (leaf 58384741) (leaf 130306155323469)) (leaf 18144022437905)) (.fork (leaf 91818818592899) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 38521659407)) (leaf 72019286728707)) (.fork (.fork (leaf 56548065) (leaf 137996964618331)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4473337)) (leaf 4276521)) (.fork (leaf 4432411) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4424137)) (leaf 128104447402121)) (.fork (.fork (leaf 99509896388629) (leaf 54843921)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 123709085556937)) (leaf 95111044505643)) (.fork (leaf 46734143692805) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4342021)) (leaf 105015105904807)) (.fork (.fork (leaf 62125695672361) (leaf 4366867)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1143928535577249675704961974350)) (leaf 985462536780692576485103419406)) (.fork (leaf 18143888236565) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4456951)) (leaf 4555181)) (.fork (.fork (leaf 57105189) (leaf 53332287348761)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 53331750395921)) (leaf 140204444672231)) (.fork (leaf 473846227747) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 26941055115281)) (leaf 69827243729007)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 58219437)) (leaf 4440493))) (.fork (.fork (.fork (leaf 52828443) (leaf 48934106603545)) (leaf 69827243532351)) (.fork (.fork (leaf 141304358969569) (leaf 85218258296859)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 70926084087873)) (leaf 127008023044231)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 443777786579)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 57285435) (leaf 57990033)) (leaf 931005867666333555936184696888)) (.fork (leaf 4538777) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 17044242358287)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 7194383321030331514884) (leaf 58384737)) (leaf 4268551))) (.fork (.fork (.fork (leaf 53598585) (leaf 26)) (leaf 58384685)) (.fork (leaf 120406926319643) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4456895)) (leaf 95111849811981)) (.fork (.fork (leaf 4440475) (leaf 836910939368709853920291733522)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 72019286745091)) (leaf 250)) (.fork (leaf 4497955) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66527500509225)) (leaf 80823433846787)) (.fork (.fork (leaf 17043571204103) (leaf 99509359386645)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 39058595863)) (leaf 4456961)) (.fork (.fork (leaf 53823291506) (leaf 4276581)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 48934106505287)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4276505) (leaf 57629541)) (leaf 4538755))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 438945358537)) (leaf 579)) (.fork (leaf 112711552868493) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 124808731320451)) (leaf 68726792233005)) (.fork (.fork (leaf 42334217707533) (leaf 35736342732825)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 58384681) (leaf 35736342749209)) (leaf 122608365592731)) (.fork (leaf 95117218521101) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1025081454921766890906921844766)) (leaf 66526426865737)) (.fork (.fork (leaf 70926889607261) (leaf 51129505521691)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 106115691323567)) (leaf 4424093)) (.fork (leaf 121506572230797) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4456911)) (leaf 121509793341517)) (.fork (.fork (leaf 35738356211743) (leaf 4538775)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 43891023967)) (leaf 639)) (.fork (.fork (leaf 136905775308983) (leaf 103916265447477)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1143923699357457876775989264462)) (leaf 53778831)) (.fork (.fork (leaf 113811198697607) (leaf 119311441272983)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 53286355050)) (leaf 55958169)) (.fork (leaf 53332287348809) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4211027)) (leaf 35736342732817)) (.fork (.fork (leaf 130303739125805) (leaf 117110136348821)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 56679153) (leaf 85222151577731)) (leaf 87421443301511)) (.fork (leaf 136905641238745) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4391293)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 137997233119323) (leaf 110512261243017)) (leaf 4227441))) (.fork (.fork (.fork (leaf 450892194535) (leaf 42334217674757)) (leaf 4571537)) (.fork (leaf 55530505150469) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 66528440148023)) (leaf 4424161)) (.fork (.fork (leaf 107211712913411) (leaf 1109271653573455062323789299776)) (leaf 54680061))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1109252612881106658073752371264)) (leaf 45631544647683)) (.fork (.fork (leaf 57613155) (leaf 4473257)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 57596769)) (leaf 54876693)) (.fork (.fork (leaf 136905641205941) (leaf 464584073995)) (leaf 55024167))) (.fork (.fork (.fork (leaf 53926305) (leaf 87421577420827)) (leaf 1109271653573455062324326301760)) (.fork (leaf 56908557) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 432904823479)) (leaf 53331750395977)) (.fork (.fork (leaf 469013799703) (leaf 68726792429613)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 55450203) (leaf 1163730740281207899548793618518)) (leaf 4473241)) (.fork (leaf 57416523) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 140200686117023)) (leaf 443509318355)) (.fork (.fork (leaf 53008689) (leaf 732911281978543932467369508872)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4538769) (leaf 461630923525)) (leaf 871577492225609516479488393296)) (.fork (leaf 101716973658265) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1010224359954776731096469012504)) (leaf 35737953558581)) (.fork (.fork (leaf 70926889525313) (leaf 4342041)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4489629) (leaf 16084238292916330507)) (leaf 4407783)) (.fork (.fork (leaf 4325729) (leaf 657)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4292961)) (leaf 457066963705)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4555261)) (leaf 4522391))) (.fork (.fork (.fork (leaf 4325659) (leaf 4522453)) (leaf 58383297)) (.fork (leaf 931005867408065628105368862776) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 59930430972003)) (leaf 615)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4587987)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4424193) (leaf 688339999733990172990103502854)) (leaf 4358525)) (.fork (leaf 4325697) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 137997233135739)) (leaf 98416693764227)) (.fork (.fork (leaf 48051224604) (leaf 70927023824991)) (leaf 5021748))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4292989)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4555177) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 43354087511)) (leaf 56531679)) (.fork (.fork (leaf 53565813) (leaf 70926084202601)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4538837) (leaf 51132727140421)) (leaf 136904835801289)) (.fork (.fork (leaf 122609976598687) (leaf 95115071037483)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 66524816023605)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4571529) (leaf 4465183)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 119311307448473)) (leaf 131407143362735)) (.fork (leaf 99517816021045) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 134702322327605)) (leaf 5014110)) (.fork (.fork (leaf 53205321) (leaf 1064700371882249584611597336622)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57072417)) (leaf 141304224555201)) (.fork (leaf 121509793800269) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4227401)) (leaf 4260193)) (.fork (.fork (leaf 14844279480323) (leaf 4260113)) (leaf 681))) (.fork (.fork (.fork (leaf 4391269) (leaf 4292891)) (leaf 85218258313243)) (.fork (leaf 4432411) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 476665144109)) (leaf 57449295)) (.fork (.fork (leaf 69827243728991) (leaf 85221748859011)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 62129856716879)) (leaf 439079592649)) (.fork (.fork (leaf 4489725) (leaf 112705378295877)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4465183)) (leaf 57645927)) (.fork (.fork (leaf 100617059377319) (leaf 4456841)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4587983) (leaf 43431850270727)) (leaf 111610833232003)) (.fork (leaf 70926621089897) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4243797)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4276503) (leaf 34638307581975)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 54696447) (leaf 40266702889)) (leaf 436126442177)) (.fork (leaf 1158785629363652716749034520660) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 92919001391241)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 44) (leaf 57432909)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53328528744465)) (leaf 91819355463811)) (.fork (leaf 138003407855771) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 51132995575837)) (leaf 4227449)) (.fork (.fork (leaf 120407060602907) (leaf 4358443)) (leaf 58384669))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 451026428647)) (leaf 4588001)) (.fork (leaf 136904298930329) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4342045)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 575) (leaf 125909316690019)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4571523) (leaf 4227369)) (leaf 55056939)) (.fork (leaf 48856629288) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4538781)) (leaf 4301323)) (.fork (.fork (leaf 141304224751841) (leaf 106115557138605)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 443375084243)) (leaf 1188499817268446144018875940960)) (.fork (leaf 76425118900227) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53331750363153)) (leaf 58006419)) (.fork (.fork (leaf 4571549) (leaf 105015105872015)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 445120127705)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4555253) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 120406925860891)) (leaf 455456154355)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 53332287348821)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 70927023743041)) (leaf 127008023060679)) (.fork (.fork (leaf 68727060930605) (leaf 106115288703129)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 62129722662957)) (leaf 54494462076)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 58039191)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4489645)) (leaf 4407799)) (.fork (leaf 105015642808479) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 112705109844037)) (leaf 24740152582149)) (.fork (.fork (leaf 4489697) (leaf 97318390292525)) (leaf 55433817))) (.fork (.fork (.fork (leaf 470893077275) (leaf 139105067032699)) (leaf 4522491)) (.fork (leaf 29138736029701) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 54712833)) (leaf 124808194449539)) (.fork (.fork (leaf 99515801968661) (leaf 141304224768237)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4440571)) (leaf 139105067163771)) (.fork (leaf 58384761) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 55810695)) (leaf 4391241)) (.fork (.fork (leaf 140202833862871) (leaf 4563499)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4473305)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 641) (leaf 4407779)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1084492905179650891422031331382)) (leaf 52229017165851)) (.fork (.fork (leaf 457201197817) (leaf 4588033)) (leaf 4489627))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 67626072694811)) (leaf 4596271)) (.fork (leaf 4211023) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 116008879808643)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 623) (leaf 112707257475149)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4489723) (leaf 112705378295821)) (leaf 39035280089091)) (.fork (leaf 110511187435657) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136904298930391)) (leaf 70926620958785)) (.fork (.fork (leaf 50601672770) (leaf 87421711769627)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62126769446957)) (leaf 53332287332425)) (.fork (leaf 37934560485379) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 1242968575345848894931856703606)) (leaf 4342093)) (.fork (.fork (leaf 4424109) (leaf 4571575)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 460020114175) (leaf 441898509007)) (leaf 140202833862815)) (.fork (.fork (leaf 4235779) (leaf 138003542139035)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 136905775440055)) (leaf 4506061)) (.fork (.fork (leaf 4489679) (leaf 66524279119897)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 118209782145159)) (leaf 101717107974313)) (.fork (leaf 70927023611969) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 58384719)) (leaf 4309361)) (.fork (.fork (leaf 4292909) (leaf 4440501)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4227393) (leaf 134702859460661)) (leaf 629)) (.fork (leaf 130303739076653) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 100615985504407)) (leaf 35736342749201)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 66528305913909)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 4342099) (leaf 92919001325703)) (leaf 599)) (.fork (leaf 4506001) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 139104933028021)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 990414902064898750246649167888)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 55531042054213)) (leaf 46843117578)) (.fork (leaf 4522497) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 123709622395033)) (leaf 137997233119347)) (.fork (.fork (leaf 4473267) (leaf 47380054034)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 38790127635) (leaf 46574649350)) (leaf 42336097181701)) (.fork (leaf 4424129) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 911196409186092210184164016176)) (leaf 99517413531813)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1208304440598833875863278780520)) (leaf 57727649128487))) (.fork (.fork (.fork (leaf 42145980485) (leaf 136904835670185)) (leaf 673482905652376172523805573128)) (.fork (leaf 4227417) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 123709085573325)) (leaf 70926621139049)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 127005338427527)) (leaf 4522493))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 2163392811492445440261135065858036871672676356)) (leaf 69823350956087)) (.fork (leaf 665) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 5014111)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 15971647750865510403)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 101717107974297)) (leaf 43432789811215)) (.fork (.fork (leaf 443643552467) (leaf 53975463)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 96216999387271)) (leaf 645)) (.fork (.fork (leaf 124802288099427) (leaf 66528037642313)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 4456857) (leaf 127007486189767)) (leaf 70927023743073)) (.fork (leaf 100617059360903) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 54893079)) (leaf 139103053652125)) (.fork (.fork (leaf 136905775554777) (leaf 48934106112023)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 50064736314)) (leaf 51944013910)) (.fork (leaf 123709085556881) (leaf 4260185)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4555259)) (leaf 53332690001951)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 118207768879239)) (leaf 53002939))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 43435608825863)) (leaf 4596271)) (.fork (leaf 95111849844781) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 29140078338053)) (leaf 80814775779332)) (.fork (.fork (leaf 67626206978075) (leaf 4522395)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 466060649233)) (leaf 4292939)) (.fork (.fork (leaf 439213826761) (leaf 841863304062557166928214392852)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53614971)) (leaf 46732801122309)) (.fork (.fork (leaf 55528894341157) (leaf 4506057)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4243741)) (leaf 56892171)) (.fork (leaf 101716972740661) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 123709890863261)) (leaf 54303183)) (.fork (.fork (leaf 4358513) (leaf 4473303)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 66526963769429)) (leaf 4342043)) (.fork (leaf 4227405) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522393)) (leaf 69823350956063)) (.fork (.fork (leaf 53332689936415) (leaf 1188490447982663666200514658400)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 53332287299657)) (leaf 56138415)) (.fork (leaf 85214231748619) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 141304358985967)) (leaf 4243763)) (.fork (.fork (leaf 118208171532423) (leaf 4571571)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 57809787)) (leaf 106114751766673)) (.fork (.fork (leaf 127007083520135) (leaf 47832447000599)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 118210990497927)) (leaf 68725718556749)) (.fork (.fork (leaf 131403384971431) (leaf 4440525)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 140202833862863)) (leaf 473443525411)) (.fork (leaf 136901614297269) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4473299)) (leaf 141304358772929)) (.fork (.fork (leaf 47834058006599) (leaf 4505991)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4358521) (leaf 109411541508227)) (leaf 67627683438675)) (.fork (leaf 52212482138) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 67627683438643)) (leaf 57088803)) (.fork (.fork (leaf 95115071037453) (leaf 99517815234611)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 122) (leaf 67627817787491)) (leaf 911196409186092209084383756336)) (.fork (leaf 70926084153425) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 99513654517813)) (leaf 138004481663099)) (.fork (.fork (leaf 4374801) (leaf 1247920940039705221737177874552)) (leaf 4407803))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1049828770395719859609753681960)) (leaf 114912724066449)) (.fork (leaf 4374813) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 56695539)) (leaf 58384717)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 737863646672391243276268879882)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4440523) (leaf 4325753)) (leaf 4456953)) (.fork (leaf 55073325) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 48933972287513)) (leaf 141304358985975)) (.fork (.fork (leaf 123709622509781) (leaf 46173003905)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 62127843434573)) (leaf 445254361817)) (.fork (leaf 4260169) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 127004935774343)) (leaf 4440573)) (.fork (.fork (leaf 4374789) (leaf 1262776220732490710621275799678)) (leaf 4506087))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1242968575382764907675556167798)) (leaf 473980461859)) (.fork (leaf 1059748007188411278803332268172) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dbc6958b7516de34741658c47189634a43574d2b956e312462782cb0d5e1e540644d2999f61e541358d27953a349630a8ad49a47338c4b08aed16f22ddc035842f136e14dc55b8873082234864ec84509a3f2c3c5ba8b6f09261a5401c8d149a3b342c1d280c9105a1e5430a86af15aa31441358cfa9a37196430b849b17920ff41914d1994421a741674cfb94c233ec59a8b37136e14dc04484d499f7338c4b0810310e602244db8b3b0a6d345e6888d0b1a2e167454e8615122e03246798ad504d6022467d853716d2312c1654cfb8e1e167454e86150192245c67d4d179a16344448b859d01922db45b98d158596344e62386ae9a231c3c685c22b1a1f23741358a611a1a343c59b8b3b1a15343e68782f30fea23741b4826b156e022460b85369a1f040c26a896119c62cd44db8c11182614dc55b86cf06d21fd2686cb39167a342e5768ce3136e342643989609a0f2e7455f4d05862a0ff424d4d0389260e9408e881115e218cc0708a3901ee253a680c49318a6313458780390d2a33fe3578b69059533f6228853699f71abc6798c5115aa14dc135808899f309b40364cf594b233d267bc6cb19eb203c2354cf399e62da45b882cb18922ada679c6af188e313c1658b6b156d33c62438be7104933be5f48bed19db121c65f882499d70c8c5f489931982121a674ca8719cf280c672caf90721338e3b3862c99c31df42e14cdf872a170a66ec9050b85336e0d285c299b31a042e14cd78542170a66ac81f0b85334e23f85c299a300fc2e14ccf958e170a666c7350b85332e12a85c29993170c21f81de998f170c16e81de998b170c42e81de9987170c4a381de9983170c2e381de997f170c1e681de997b189435c4cbb84721ae265cc8590eba170a65bc8590702170a65ac85911da170a659c8590ae2170a658c99510b132be3048858995b011c42c4cab959a2162654c73b10b1329e46a8858994b132442c4ca38f5e2162650c859039e130264fc859059a130264ec8590962130264dc8591576130264cc5c303f603aa64bc5c307b603aa64ac5c3003603aa649c5c3162e03aa648c85910c60f22647c859098e0f22646c85901e60f22645c859129a0f22644ca7b0d71321e28f86b8990b269435c4c838c321ae2640c7c90d7131fe20e86b898fb016435c4c7b87fe1ae263cc6b9007a0b6a63bc6b906ae0b6a63ac6b90a8a0b6a639c6b902ca0b6a638c6b9138a0b6a637c6b904a60b6a636c6b90fca0b6a635c6b900f20b6a634c6b9148e0b6a633c56301d531960c080ea98c7195c0754c6184e203aa62fc7fb01d531761f180ea98b7007c0754c59895603aa62bc0eb1562250a62ac0eb0686250a629c0eb0a62250a628c0eb1366250a627c0eb0c4e250a626c0eb0476250a625c0eb0852250a624c0eb00c6250a623c0eb15ce250a622c0eb10ce0f22621c0eb09960f22620c0eb01ea0f2261fc0eb12a60f2261ec7930d7130ee1d186b89873245435c4c378792166c0754c35879206c40754c338792286c0754c3187921a4c0754c2f82020f22616c95f079130ae2ed83c8985307f41e44c2787ba0f22612c01d0791308e58c83c898431e8c1e44c1f87620f2260ec9290791306e1e489ad000130661e482330001305e1e48423000130561e4805d0001304e1e48757000130461e4837b0001303e28181de981b04b40ef4c0b931a077a604c60703bd301e10d81de980b100c0ef4c039596077a600c73903bd2ffe1ae81de97fb29340ef4bfb85c6077a5fcc86103bd2fde0ef8b2d0b852fd60ef87b50b852fce1e081de97e3077c51e85c297df077c16985c297db077c25b85c297d7077c56085c297d3077c1a885c297cf077c46585c297cb077c46f84c097c7077c2af84c097c3077c4ef84c097bf118c16d4bdd81360b6a5edca7305b52f6637082da97af0c1c16d4bd5910e0b6a5e9c5b509812f4635684c0979f0b242604bcd909613025e5c4c10c5621625e4c4c1051e21625e3c1df0292250a5e2c1df134e250a5e1c1df0c36250a5e0c1df045e250a5dfcb0d05b52ef60c382da9777279c16d4bb98cc60b6a5dbc27d05b52ed640182da9767118416d4bb185b601f435c4baf85b6292435c4bad8d7a0b6a5d5c2db05be1ae25d4c2db09861ae25d3c2db0b921ae25d2c2db03ca1ae25d1c2db079e1ae25d0c2db16561ae25cfc2db0b7a1ae25cec2db01c61ae25cdc49505b52e662d48942972f06f44a14b959452250a5c9c6a512852e464218942971f129c4a14b8d81aa250a5c5caad12852e2638f8942970f2b8c4a14b858eb2250a5c1c37d12852e064a1880701d52dfe4a1809901d52df64a18a7101d52dee36f894296f3250c44280ea96ef250c08a80ea96eb250c2f580ea96e7250c1f780ea96e3250c01580ea96df250c58180ea96db250c1cc80ea96d7250c48480ea96d3250c2c880ea96cf250c299800096cb250c4da800096c70b6c1b186b896c305d416d4b5f93a60b6a5aec64905b52d6e13182da96b31fb416d4b57888e0b6a5aac0010106250a5a9c00114aa250a5a8c0010d8e250a5a7c00105d6250a5a6c56700012d2e32d8000969309d40004b478ffe00025a2c3e700012d0e000898507912d06000860107912cfe00088cd07912cf600089c307912cee000863d07912ce6000843d07912cde000807707912cd60008a450791) (q (ReplayFast.packedGroup 6 0x16ec42784b3118e056c21a8071033219d4541830f00721e542498a9d0286185467989d919fa2adc56a826b1cd20b9a755c17100fe27cc2458ea992f22432753c5a703c13a966d581da9d47327c10e4ea182b204aa74fc28d1d3b253c0f6886912753a3e7478b35136e135468b84f310222bc431980e1147203dc4a74e9b97ea110a74cc965174e0bda74bcdad19360edc3d4833d155622e43018d9b186230d463d4d1d9a1634743ca8ab7189e1aba74ac5c118420b5a749cb571bce0e34748c19317160a2a747cce312c2040c68b84f310222bc431980e1147203dc4a74e8d9c622ada745ca9d0b3a13cc744c811129e2bc407b863314720382743cb37166a253c07b8a3901c218cc578881109e6345c69b84d50c9e26dc742c6cf1d07304429b4e8195aa349c73fc615105a0b2a73ec2951cf72bc431980e1147239e607b894e9c7b38f45994e779c0e0b944d58da502d539d61e58e6703a139ce1e88159137139c66e9893e9cdf2194531884c99fb2cfc67e8d0c9cdb362c17a8883086133ce1d287430822185454e882d0f2a33ca72bcdf71902395a735c67d127d39a660a8c1919f5399e51381f29c9730ec1a78e5f1c9628da732cd4916c22efc5be8aa5011608d2731ce0b0f9a04bc6c480bc9cc335546a881711bc61b342a44e5f987632f4268834f116139761e18b329cb7226c54f4e5990ca373c72bc19512653956101896915561f642bd4e539902380c1678a3706ce02ac03f821504b939463d88e4f87d611c2726ca2707a1392e54f889b165139262d385d29c8f1dcc1454e458682390e44d82189c831f644dc8aab144e25a41e882031b721aaa71fc7211c7b0f0c0094e3b87ae14740054e39966638de1e18b209a43306c60c8ab7167e2dc468685371a42114467989d90f2a38cc3a14e3595aa2ada693cb6916d61abc55b87951a4d38ce54e86149c5f342c2ce84f3039538c656a826a9a23072c4bd81b31a2134ce6998e3119d6126c1168d331c5e38844c98c9d194233241af8beb1c4e34bc2d78725085619b42748789104e04e41734e31932633241918bf106bd38be4c98cc5199220945f7835e99d7264c6608cc519d638844128be717da38b2675c79909f60a7433f831507fa33aa716c48706463394715c31507f938a671088249a67264c64e8ca105ce04e4413878909d219b421584ad076634cc26f4e27853a0c541fe849b0836185c551899316223304712c4fb0cfe121a711c221018624344bc880d15d22acc2d786591a5a137c1d984ad085619b42748789104e04e41734e2195f21de2672cce50341339e67380b29c3f245c6884d0b8192342a687c9a31a1d38763b389f69c37029c53f4e198dd60c3270bc88d09d938562fa82109c270fdc01a4e1196161e3a707c3a1122538362cc81ae9c1728643484e09855220aa703c48f018d381654a87069c070c9c4544e018a2604f26ffc409009937f6568873e9bf70d9446c4df98aae05da6fbc9d50c9537d613387ee9be7112c0434df181fa256a6f7c5d703f137b658a879c9bd70eb44914de98b4606da6f3ca210d39379615d883c9bc706d467a4de18d3233d26efc2b319e9377641b8cf49bb733d423486b89bb333d405186b89913322467a4dd78be233d26eac20d19e9374e1f98cf49ba300c467a4dcf960e33d26e6c78b19e9372e1cf8cf49b93243c67a4dc78b2e33d26e2c1ad19e9370e1768cf49b8333d44358cf69b7f33d407c8cf69b7b33d44ab8cf69b7733d40fb8cf69b7333d41ec8cf69b6f33d400a8cf69b6b33d45898cf69b6733d43cd8cf69b6333d41d58cf69b5f33d44908cf69b5b33d440c86b89b5733d423b86b89b531d9c0404da794a633d26d2c6c319e9368e1748cf49b431d9c4d04d9f8ece184a6cec767081d366e3b38527079136663e08cf69b2f105467b4d9580a633da6c9cad719ed36463a38cf69b1f0db467b4d8d99ee00dc16d4bbf977e33da6c5ccf70f220b6a6c4ca9719ed361e3848cf69b0b0ca467b4d83915633da6c0c51519ed35fe09f8cf69afb267467b4d7b8c1e33da6bcc22519ed35de2058cf69aeb33d43cf8cf69ae733d41d78cf69ae3249467b4d6f99ee169467a4d6d99ee06e467a4d6b99ee288c67a4d6999ee1a7c67a4d6799ee0af467a4d6599ee20fc67a4d6399ea128467b4d6199ee034467a4d5f99ee2aa467a4d5d99ee0ce467a4d5b99ee2b7c67a4d5999ee0abc16d4d5799ee20bc16d4b9b973633da6aaccf7058e33d26a9c4af19ed354606e8cf69a9f2ad467b4d4d8e4e33da6a5c34719ed35264608cf69a8f1d9c1034d4599ea33dc37584a10b4a0c3441987709a871c0c2c985ef101a0a244bc8171121a26ac245807e9a07340c0a14d41914a0b9a69fc443090d34f667a88db07e624e43728d3b802634e61e1857299d333a46728af9007617fc18a8323053a06843bc8cee99f3220c67b8bbf177633e2690c3a51836306460a8d1d105a2adc30a8b3f1a1a1d0c69085369a6f3444685859d122e2a74064861515aa33ca69acca113261c942d78d2d0c2e126c69a8ce515f233a464f829d034234a43bc835f19de12b419183b30bfe137c15a81471a6534d618a83fd17920c8a699c565043934b64b58c9f1a5934c6154882b191a32444b94d2f92d634b64f0821c9a53339457c8bef17d60a740d0877919d934ae6858b7716ea) (ReplayFast.packedGroup 6 0x24d27f5c4fb17822f145f58bef1a5233b437a82d9017a364c0f14fe990d20c3c795c5bb1d8f3b1c33a4c239bfa2b9461186229a2b0e9454e882d0f2a3452689c59d1c3e342c68a4fcd9f9a13cc1658e1f1a253e4e7c98f2b1a593f9e62886ef08da1ca40be8cfa9fcb32246fb89329fc738540494fe1991e322c65e86cd116138ae5f88d291c560c8a7efc2210c8d3f761a785d91f713f6e60a8e8f03953f666448df71465349651988649a4f315c62a8c53189a0e946798d2713b20b2c67e882d1a4a2ada7ebc0731aca23e27eaccc7198633c614e8ce51c4233c275fc0f71d7d3f4e759894e9c8f2ef443a8e469fa33b143d84fcf8a3a0f5a7e6cd0b0b3a13cc0e54fcb9c7a24fa7e4c8db1ce13f1e25d8dbb147d3f166f888db1f7d3f066fb8d8b1f813f0e44e86bf025d3f064b18d810c5d3efe6d5893f1f7b38f468c4ebb9d7611c27ddcfa71c7e3462733c3d11cce34627dcce071922322c7678aef1dfb3bf410c4fb793a221927dacf7f02e13ece70d8bd71d353ec614e86f49f5f363c05e4fad835623fc5204fab89be33ac64e821c9f533224355815512653e9e6458c8d046d3e964de8f4e9f470a9c50a8789027213a4173866d1a6a10aa7d0cddb09a232f44c44f2d9c160cec1188f2d02e13e7e19e8b2719453e76644845f11e607227cdc19915053e666fb8c8912653b861e1893c9a830d7c775823d03220c24017868d133235044138d351dc1341665f8cc5090e34141914f9787d60dc27cac2e51f062b9477d88ee9f272f241914ea389be33ac7514f9198fe06547af4f8f89e6387c3574f8d9a722c82782c58b17923d1c5f38f049f1700b43608ae49e9f37dc644856b09a23d3a7c4cf4717ce389a7c3cc83189e31440ca8f5f076e2c8419e84a511722ccc6cd867d1ce13d260d58f489d8733244c986171d86126a776c4b31dda0eea7c2c3eb01893b0e6638ec29f0736944d586e49d873b0c5f38be9104a0c8c7108ef987fa0a7418a4ec39df23b0a7c0c9ab1da93c964b589e10ffa087464e899306463c943e34f2d97c62cbc7968d9301793dfe6cb8b2e9eef162c7bb4f7b982230647bd4f7d9826306c7bdcf391d1d3de627d84791eef19fc4808cf09ee732844c98c9f1ee608127bac8b714f13dce5e48323162208745518f718f8e09ca7b7c80d022d3db611089d104c23a3c3058c1505cd3dae18b800917e53da64b585ae9ecf2e7432e4f659bc239da7b1cdf712653d7e6448f5e9ec332d465c865c9ebf37dc4994f5d991632343e74f479e82126c20d86171546264c7a3832299df0a746728e2119dd3d6e7038b2e9eb3169c0f44f578aaa21927aacd2d0b5d3ba677482e69dcf19b477382e69ea7385c40b4f518cda222412e4f2d99ce1bd46728487064633047964ef59dea264a7a7c57b1ce61aaa7a6c94f10d216ea7a5c0bd090e339437a4f49863e017a7a3cb11198a3d1627d88251e87240423c4f418b160a7418a83fd06453c9e713865909be0ecc39284ad0b5e0d7c4b58f270ff92f8e7038be29d6717547594eb183a63ac2674cce90041344614a8d109dd73bac1624ceb99d61592699cceb1a653cfe39083c3048d33b62c58cec9e3b3c744c14f3d95462c441914f3b8442191c26683bf109e231c21a857f1cf63b2c18787eb0c2a182c1738e691c62348279cc2e71e6f182c3f54f359bb632f46f189891cee0c6c799c3c30c093cc64778f2f8a3a000a601ce110f1a300c1074f2d93263cae1fe8ef49e53386c30e4f27998633242438323132619fc3e384fb1e4b2c445514ee988563ba2791c90d09153c861d987a5095a0114215823113e605c278fc57511113b7676e80c29e3b209478dc90110352f8e5f08be300093c6606b8f1782b20f2a78ace051d8139ee73d8d109e270f0c3904ef997da330c6638cc9090e209477c89929e23162c23c867f120233ba787c4fb19db11e433f890119d93c3656d827304393c2e16086f69e1337fc3e84f07878629ba713ce2706453c1671383229e070c3c3ca4f0182e201fc2ba82a709d21e22761cec306453bfe2ba84e89dfb226c3ec4ed98f123b6273ecd111d16343c73e884c9df70b045574ef99c42185c33f849b09f61e6277bc7c70ff93bd624d86169cf339e451c4ef39bb6262273ece711cfa0eea738cdab1ce13bc61f583049ddf0c3c0ad80710ce93bb60ad807113f533de6f98cf699eb2acc5744cf7889a1fc467b814d19e93bae58e8ce985fa060c675cceb19d20ad276ac0c3121a3b544bc4ee98cda3b9e09c84e91dcb1e244134ee389260e941878ec99d9219d2770c78908563b7e33684e89dbb24342d789790e4a20342158ae90cda27cc45f84e902e224bc3c48045054e108403f4edb9a5e24bc0224ed9854e01fa76bc3fd19ce02f276ac66d13e613a40b887891d9e0a9c172807e9da7373416b4ed18b4e1d7a767cac91b821cda766c84f118d3b2e54e859d09e627ec764c071129e056c43485bb09653b1e259815b00e13b161f581849d87330c66484871a0b264c6728d050c2d39ee73d82949d8331146488c9703cd3afe51c8ebd902203843198af099d708b40a38ceb09353aee1f583b69d731abc756894e9d6f085c63d4eb5996a0f82759c6b31d632af4124876d08de3442757caed136d3ab670f84f310222bc431980e1147203dc3f582210c16191c2668869077e))) (q (ReplayFast.packedGroup 6 0x234280bc9911d313a1661c8c4d189631246d58de71a363a2c23e8afb12721ec4594833d155622e431f86031b3631ec6508ccf19953a2e6f88dab1f7e24fc7e587b9140a2aac30189dd18f5346e447867d1f953eae26f8fab1a36264a7e5cdf11b56379c7e589389a473fcc7fd81731a56348c2bf8435118e213c4a78cff8d8a0efa7f9cbf117de2fac7f94d0b9a160b2a70fcc33186a197273ecded050d40765e58d571aca407279dcc1505ce182c3f58ded03963cec73e89d7077538be0e58c53189a13cc7178e1f19fd3ac607b8eb09c6b38646b78d6315e93b0670289491d813b2e5df8b7d1aa220ec11a4e87977e38343668e7b1aa205c2699cd331c46185c24d83fd064539ee5be82349a5f36345fa87811b1e34fa7fcc80b1b7229e2679c3a51a3a124c29b814308a233cc4ec500597ae1e044c885de9d030e94249814319e63fdc179864f02fa33ec60b8c4b18a23a0455b4d23861e072a792c81115e218cc0708a3901ee191c4e8886910ca16ec6bf8eec9a272f1c5e08bd90b6e1582676cad50c9d3d1e1a08c229edb31fc63e8c81175e2fdc4a78f6d018624344bc880d15d222fc5188bc91e8e3fec0e581730d8a0efc42788c7086a06645418ced16de2dd45bb8b792006347c68984fb028613cc7b98f2510220b9c2d78af10e4a3fa4319842b1a462f54070866d147213a407b8789104e04e4802864713a23044609886910ca14dc55b85bb0d9e12cc0ad80710cea27ec18783bb1a2a14246bf861515aa193c3948b5707a63fb2676cf6d018624344bc880d15d22f240e58d5917962fdc7a3894f18fe31f46408baf198e0d7c5598e230b5e191c792886909f616ec67684b317aa36540ad80711ff22bb4697820b10ca274473d8e8707761ca42848b571d960f4c5764ecba03a3fb2697cf6d018624344bc880d15d22f245fb8f47198e0d7c55985af1a5e3c9427d8ced129e388c32388690b7612cc0ad80711ff22bb40e58675061e34746c6858b053a1bd46ac8c7f18fa32045d78ecb1eda030c4868979101a2ba45e48bf71e8e331c1af8ab30b5e34bc79284fb19da253c711864710d216ec259815b00e23fe457b858b053a1bd40e58c7f1c6a21944e88e8b01ee343c7588e851ae6361c6bc8d85202d3a167b680c3121a25e44068ae917922fdc7a38cc706be2acc2d78f2509f633b44a78e230c8e21a42dd84b302b601c47fc8aed1902072c63f8e3510ca2744743872916ae14245ea8baf07a63fb2765c3bb1a2227ec7658e7b15e213cc68789d10c663a1443280e10e52405449d8b57203601b40ab8539062e2a2425a87e71a0d407649a8d6303d6351c2c682fea0372bdc6b98d811b0635dc80bc0bd03da213418185fd0eca1cf419d860d018a0cf44f881d905aa37042334e359eda030c4868979101a2ba45e48bf71e8e331c1af8ab30b5e072c71186471dc6050c4a788690b7612cc0ad80710cea0c3c67989d91e4a13ec6768ff9182233f468e8d8d1ab235fc71a90169ff3072c33a830f1a3a388c3238ee3028633cc4ec8d8d1ab231fc63e8baf1fee3fe468b886509e6082c4fd83bb1afe142480d8b391c6a2bca80dd01b167a01ac67e501b9afe31f45d78af31c6b31fc5d789bb02ba3dec18b8a89096a1f9c6834d1d966e2cfc5a18b6d16e62bb468a8cfb1a3a18541358c491c6934765b68b731a3a0b2a7e6ca890fce2eb2742cd171a6e3fdc3278e849ef726ec29e831708f60a04462824500da2e345c28b7a9efb023480cc6370a79341e6838bd917593db64a782210c8e21a42dd84b302b601c433a81cb061e3acc63f8c7d19022ebc5fb8f6d1e76406443283bb09f633b47be8c1515da0b9c30587eb1d0e1ca45768b57166e35fc5cd8d8b175e2f6c80b89bb02ba0c5c54484b50fce341c5d64f7d9efa3dec11086471dc6050c67989d919fa2adc79d83bb1afe2e6c6c58cfb04d63ff456a87290c2a4034105806d118a11ec29e850915e540664a782210c8e21a42dd84b302b601c433a8cc7061e406463f894f1d663db44328c7d1e760eec6408baf182a2bb4173860b0fd63a1c07b872914722d5c070863315e2204427990151afe2e6c6c58bf717923f345e48d7f1736362c5fb8b6f16fa353c2848af31376057429e8317151211ec00489af118a2fcc11a8bfb00d93f367e68b750a122bcc4dd853d062e11ec00488c517e6082c03650199d1e34ac3f5835f0096182c38182e70b2617bc0508761068a3dcc5185017973631f45d7850915e5405626b84531a25404e45f8ae8a02320344bc500f9736092a806c4d708a63452805c9911daf3b5c19150098ece08a2803cdd91b4630f443782029d53030c4068ea8a00b34ac4a7830f0cea01c40ad84b30b7621a4323813905cd3fa6392842b0cda13a43c48827198e2d0417381390396191c74787eb0c16030c4868979101a2ba4559835f1a563fa44a7500397d62fbc67650018a0a358c37d4fc99be23f227ffcb6d16e6345408e881115e218cc0708a3901ee253a7fec04f0ab605f467e8411156d3fee32c84df0766036c11e8191061200bc3468999114a209c17387891a5a13a42d7866d0e4a10aa7fcce2313a23a3c0e54ff7820613544b089b7166a338a7facbc91fe7389c788cd051c513d067888f409fe31fe42164fef8c1609827f6cbcb1be2355c579815d151225b43d58d471ade) (q (ReplayFast.packedGroup 6 0x2bc431980e112760f1c1288401076e3764769903118fe386c5b88df704a232446459027146636e46dd8dcd1b9e1c146e88df5077621340f680bd0b6233dc1218d4b113a382c18088d102e13b4e4a78c5d1bee0edc6ec8ed31ba21d4481389e303913b4e2f183b70442191c43485bb0966056c03889fb10222bc431980e1127640c42328401078a1c3405e8ed30bc62df48034ed3909a3b4c6488c8b204a364c18080bb0b0540960b880ff1d9e369c2a48e0b084235d42c1882300fd3b4e1dd8dab19063b4c6238c1b183240941808d4d113a04bc5c486af1d5a072a812cdd916fa32446458c1502e203fc7678da70842080c61c8d9e9da73b4c64f8c9b1922322c7098a77205a05c407f84211d9d3ff68108fdb0fd6012c38185930bde02843b08c4d1a0e0d7c1a28a311ee613ec7bb87bb078e2b14650899319e20c547c985af15662ba44068979121a030c11089d10c8e122c14486f5199618fc19e84010bc627c46238c151fee345c734826b183630644328d8b1ffa3f6c11089d110ca3dcc27d8e210cfe121c6c58c911916082c5eb902520522ff424f817120563b3c05e8e0b0842360c2c18a8f00fd3ff6412894f10d216ec259815b039601c42798ee31d5a19d40a186af061e3ff42778d2115aa146c8178fdb13a2241c432502fa05e35cc7928d811b06213405e8da306761b945dd88db0862135c394502f89de362c5be87d712c6401c4264cf797361ccc0b18919086e13dc67b4c5d982a3fdc68b84f3039540b66c983010b053d8e7098a76a06337646b990310ea202f46c38d7d077607b4641828d1ec540c66b98df71bb2409c4f181c8a04b383407f8e9b1b2e05c2810cfdb0fd6012c38185930bde02843b08c4d1a0e0d7c1a28a311ee613ec7bb87bb158a32844c98cf1062a3e4c2d78ab315d220344bc890d018608844e8892f188e306c60c8045204238348129031194231344c98fdb0fd6012c38185930bde02843b08d0706be0d145188f7309f633c418a8f930b5e2acc574880d12f2243406182211eee191c7348c1b183240b47fe81431dc6072a816cdd919423134665863f067a0edc4c98fdb0fd6012c38185930bde02843b08d0706be0d145188f7309f633c437a83151f2616bc5598ae9101a25e448680c3125e01148169021204a31746238c1b18322b1452187bb205e121c33f8e21104a072c75c8c151fee345c2798e0d018608843238e6904d6306c5b88ab7129e2b543648ee32066146c43a901f190e1ca2819ce0d0cf600ca818c8651b1640c47ed822113a2219460d8c19129e2eec0e58ead0d5e13bc7365031904a388433f8487129e2f5c5dd81cb1d363ab46b286af05ea01b27bbcf7708f140be6fb8e0d1bb22f9c4128e210cfe2f5c69780bd1ba2409c4f181c8a0470bd45dc84311732408a80fc6c9203e409c6e78dd1109a02f4082809507e9407e3648fdb018608844e887eb0096122c4328d8b05ea13bc21883f500661f5c5dc8e0b13de380c792872900fe1d047dd50279bee1aaa810cfdb0fd6012c38185930bde02843b08c4d1a0e0d7c1a28ca1132633c418a8f93125e01145188f7309f64084812c58f104a388433f83ed090d40867ed87eb00961c0c2c985ef01421d846268d0706be0d14650899319e20c547c9892f008a16bc5598ae9101a25e448680c3051228c47b984fb199618fc19e84010bc640848149025104940a671090290cfe2f5c243502d9c3640b47069020a05b386c7ed87eb00961c0c2c985ef01421d846268d0706be0d145188f7309f611e4816902718b632846268ccb0c7e0cf40a58e1b0f9626a46e88fdb0fd6012c38185930bde02843b08d0706be0d144c98cf1062a3e4c49780450b5e2acc574880d12f2243406182210c8e122c1448a311ee613ec20089f1188e39a41358c1b18322f9c243894f0cfe21a42c585bb148612cc0ad81cb00e23b8c756867502861abc1878ffd0d92348456a851b0cf6408c2f980330e52382c05b884d202a1b940b88367203d40b64128e21120219fc3dd84871b1a2f5c6ca8e9aa057324464581711b4e37842a450279c363f6c3f5804b0e06164c2f780a10ec23134683835f068a32844c98cf1062a3e4c49780450b5e2acc574880d12f22434061828914623dcc27d8479199618fc19e84010bc632446459025104a3884480867f0f76121c6c68bdf204e34fa814c4791922322c71089010cfe1eec2438d8d1d36409e6ba8d9702e2369c2a450258442191c7b984fb1bb2311c5be8e6904d6306c60c8be7090e253c33f88690b1616ec52184b30cf6056c0e580711dc63ab433a81430d5e0c3c7fe86c91a42408c2f9803315aa1ca405b851b1872080c6d1884ca04721d44fe8032a0433f6c3f5804b0e06164c2f780a10ec23134683835f068a32844c98cf1062a3e4c49780450b5e2acc574880d12f2243406182210c8e0a245188f7309f6332c31f833d0802178c6ec8c4716fa39a46488c8b1836306438b88e10a42121c0b8867f1d9e369c2c58e211c16290c412894f03963b8c75681430d5e3ff43648b0910ea080c61c8728a03f179c03f4d07988e2fac2438fdb0fd6012c38185930bde02843b08bef129e20946838e21146219fc27d8f729a0f31346258c49117e0d14574835f101a2dd40e589790d5e24340618eaca03738042fd50159c0e3244645814f1bc2) (ReplayFast.packedGroup 6 0x2ba455987a51cc6011280fcecf0432181444d83c30f521f6418d876b1312319c63a8a329f672fd46ed82190c0a226c1e187a90636409c63a8988a0672d647654fb59d460884061890d12f220345748ab30f4a01147118f05078e382c1bc88b71e420cec2a7807f017a1c4c6c988a107153f7644d8fdc9a4f08646934d0196b22efc6238bb91a3a358c6c18d81046a02f44268e0d04f60cec7ee889b0432349e80a8ecb02e13f763ec8f2b9e5615ea68ecdf700da0a443174eef8442030c4868c5306be388c7828eef1d460884061890d12f220345748c5306be2acc3d280451ffa16bc7c9831519ca121c7118f050f760b641288d350fa610ac4f98fa319fa18545bf8d15177e0e94249851b182a34347408b871a3a114c5318729109a3f746cb8bdf0416110a68eccfd0c2a2dfc68a8b8717063ff47c9831519e2145c6728487074a124c28d8c151a1a3a0468e886511e6117c6938ffd1f260c54678845f19fa18545bf8d15170e33942438dcf1f3a0f440ac812b1a02405405e8bdf1a5d340667e861516fe34545c38b831ffa3e4c18a8cf10a2e339424381711a02382c45b8fb5126e01fa693c84d0da21ca46438fd907a2056469381711a02382c7da800f146a090c03f85250ada02f42a78d890f4e2272777cc531a6a10ac4bc89f30c761eec751880d15d22acc3d280451ffa16bc7c9831519e233942438eef02e2145c56287e319fa18545bf8d15177e311c1d284930a3630546868e81206620345748ab31ffa16bc7c9831519ca121c7778cfd0c2a2dfc68a869b19fa18545bf8d15177e311c1d284930a363f744268d4916c208d2819c72916b240cc6fb8bb90d363ecc11a8d631a9201b442680291e4202f480a821911361f6479588f4a06733f430a8b7f1a2a30546868e810e522d644bc880d15d22acc7fe85af1f260c546788ce5090e3bbc5df8c4710ca40cc751880d15d22acc3d2804519fa18545bf8d1518a634d421589f302e20e94249851b1922322c6aa8d49109a373c7908f9d07a2056409585d90e6d40ce34d82349e57380c1454eef99fa18545bf8d15177e311c6a882b916c208d27d7ca3500fd3f76751880d15d22acc3d280451ffa16bc7c9831519e2145c6298d35085627cc7908fdd02e13ece1818faf1f65349e69380bd0f9a3f72693cbdf1a5d34064dc876b066223d280acda520293a866488c8b1b9e3d7c6d283d11d421522699cc9119163524730884d0a02373c7ac8f5e9ca73b4c4a78c5d13f601c40ad84b30b7621a42aa81cb061e314c3238fa31a6a10ac336822101862434444897913e620345748c151a460d7c5598ffd0b5e3e4c18a8e231e0a18ec5628a430f7634fc4328c8919ca3dcc6738cfd0c2a2dfc68a8bbf188e0e94249851b19e2121c47980cf1ca6072c1878b7f19fa18545b08d149ca708d46b78d551aa235240b8884d1b9e2f7c2218e1b1602072405e83d11d42405269fc29d1c42339467e861516fe34546238d3f19fa18545bf8d1504da37dc7088bbf188e0e94249851b182a34347408c91191632fc412839716c239945528235109a358c730806d0fae08645dc8c0f11361ca40198b291876394a69fc487019e09b45df8b6117be08d46b784870bd234fa7eaccfd0c2a345418781ca99df37cc4534d299be61442673cce70dea34a46778fd5129e0d7c4348d330c8d3dce7b98a31117e2ba44068979121a030c110864710d2253a684cebf0fd6253c110860b0c8e3424680886904d6050c2dd8d2709663bbc0e54e6b9b5637c41348e6a9c6f38dc49e4d01929e34044348f2b11213e8e5fe8fa304413ae65908f25878620a2817c27b0606341a815c54f12f21f4c4064e839892312c68c8fbb0f623abe6cd83eb11712cee70081209fef1b3c17984d51fee2cec59b8eae9fef3a0c7fb4f9b909e231c21a8f9a97fb00bc184903183223eae11e8eeb9dd6036c1d98fab062a3f5426f90310cb140a67fd86c5129d3ace759894e9a6f0ecc2564ebf929e3afc7175025a04a32741b98d3708b20872812d0250e96264a812ca691a6d401e3b08cf7814235062f78fd38b261c0c79bcf37088a3f4a7fdc1731da73b4c7fd8ff31a8140c67f9835e9da73b0c7fd4d3787ca1aa40a98761014217bc2c9870303963cdc22281f5147203843198af1102213cc69b826b1a12253c759840708893cde02587eb080e3cda747ce8f0fd6182c60d82e69a2f072c6098d169d1f072c6098e8e9e6f3f6c1734f418f323d0427d4d099cd20b9a718ce311e6e3422718cc1905cd33ce0e58c111a2f3fdc2798d169a13072c6088e8e99c734246714d0d9a1a33cc59c8b3d00d53ffe7568fff0c293ab67568e3116862cdc7714ead967e408455b4ee395da33ea7fecca1132540868108ffd01d627b41e44ffd9ffa250c48580ea9ffb000450783c8a04340847fe80010d0e0f227fec943073a03aa810c0eb031a0f227bbce1905a933f6734826b183630643a18ad513b233f455b4d079942264c67883151f2616bc7ed87eb00961c0c2c985ef01421d84734826b189a332c31f833d1a0e0d7c1a28a311ee613ec37a8ab315d220341448979121a030c24582210c8e3ddc8108ffd129e21a42dd84b302b601c433a81cb061e348456a8ee30a360884323894f10d216ec259815b00e219d40e5830f188e306460d8ead0d5e347462e89fb1022)))) (q (q (ReplayFast.packedGroup 6 0x37c48074f5f9b9e3d7a7aecdfd1eb93e9e6fe8fa69f5337dc7d44e719be239c267ccdf719f13b3e7038ece9f8f38647e34e239bda3fe26d4cc3f1b51351e6ab8d469d37363474d4fd79c323f5a800cded20013e8e70389451ade1712749cbbd1d25395e6448e569f9332147e450039b9e3e42793cbc91e4d3dce810842e9a3f37f423981cd14e934ae7038bc1178a0ef46a985c4a05332246e790269a2b34540e59029077e213c463843503322a0c6298cfd182a3fcc6958d1f129e0c3c28d867500e2056c25985bb1ee621a427d864720063e8c711816300fe398c629894f039630541af8d2b061e19d4038815b096616ec43486471f4601fc1108f7319fa40a41df884f118e10d40cc8a831a3e146c7f98d2d1c22379c6468c8b190a1d043778e6f0d62213400983c30e423d7411b89771c16108476e4e638776398c6468c8b1bda0d9c45b82370952173c3af8ff918be32047374e63909a398c5d785091fd5398e6f38c8f1916398a7f5cb9b1b0a2bca76ecedd1a9a3faa686cde7191e322c3778e4a9a2b40a41df884f118e10d42bf8ed319fa18545bf81cb061e34546299029129e0e94249851b182a34347408c5d1d46323c64589fb00e2056c25985bb0f663dcc67388690c8e155411080c3121a25e44068ae91a460d7c55987a51dde3b4c7fe894f18ba27ec038815b096616ec43486470442030c4868979101a2ba46298c151a460d7c55985af1f260c546728e231e0a1eec4a08a43158a18ec69a842b13e619b44448fa30aaa3dcc6738cfd0c2a2dfc0e5830f1a2a2efc1d284930a3634347408d3f10ca394c0458b870fee21343948dcf190e33c44328c151a1a3a0467e861516fe34543fb8729190e0e94249851b011621346e78b87191234840a184111fce39641e88b2102b20f0c0f9893d1ffa3e4c18a829d1c4232fc4128c871c2230ec51b8e030ede09742c7886d00c217cc80b8e991c1602f47098ddd0cc2039a678ccf11f520f440ac812b090e0fb45eb84431a5e365c05e901502e1394e0e5830f16fe33f430a8d1516c23b4c7fe894f18ba27ec038815b096616ec43486470442030c4868979101a2ba46298c151a460d7c55985af1f260c54729855503960c3c7d18d35085619b444489f31c463c1431d8ac514861eec69f886519fa18545bf8d15074a124c28d8bbf188e32446458e65154a213411a8dcf1cc2086444d87a91f213bbe0228eef1bb634046928c531a6a10ac11080c3121a25e41af8e23101a2ba45598f051dde34048068cfd0c2a2dfc68a8b8717062fd475187a5008a0b644f98fa3206e3a8c11080c3121a25e44068ae918a60d7c55987a5008a13447518221018624344bc880d15d2314c1af8ab30f4a01142b58ffd0b5e3e4c18a829d1c4232fc4128ddb1c463c1416c8d35085627cc7d18fb511362a7c27f8dcf0ad62fd46478c8b197a3e846ba8ddd017a3cb47d7807f137a3e9463988b09f6b373c6fb8ea30442030c4868979101a2ba4629835f15661e940228d350fa63e8c3d487d9039219c463381ed0ed60cec7da8d7d017940de43284531e5a30546868e810e520d3c6478c8b1cbe134454f889b0fb22bbc6328c811c9534964268a630da22194394856b190e065469283d102b220c472f4e638dde392a81ac17113e625e2785cbf5191e322c72f8fa11e16125a7d9c51d0cf139be0728dfd1bce32346458367116e1ac471f82369f5f381c51a84e3165d3cb645b8faf1e5940366298d35085627cc67e861516fe34541d284930a3630546868e8102e24034751880d15d22acc3d2804518a634d421589f302e225746f18bf519fa18545bf8d15074a124c28d8c91191e322c72f80cb092e0f0c28e86050dee15247d08da50ad639ba806c729201a1b444328fb31099340611080c3121a25e4629835f1dde388c782863b04a234d421589f319fa18545bf8d151a0240d475180c3121a25e44068ae915661e94022817112ba378c6488c8f1916397c38880cb07d60f0c07786051cc605c46f18d551cc23b040b54e638a923b3c6d28e629a0330546868e8119fa0e94249851b0c2a2dfc68a8c5306be388c11080c3121a25e44068ae9156616bc7828ac51d461e940228ffd1f260c5414e8e211dde32fc412863b04a21f8c69a842b13e61ca45ac8d0110ca40dc5d781951d0e34cc7658171203e378c750884ca06f3a8c11080c3121a25e44068ae918a60d7c55987a5008a34d421589f31c4616bc78287e30c762b147fe8f93062a0a747108cbf104a34044328b5904a22efc62390371a9208d47069033203d40de7518221018624344bc880d15d2314c1af8ab30f4a01142b58d35085627cc71185af1e0a1f8c31d8ac51ffa3e4c18a829d1c4232fc4128d0116b21f4c7d18c911916213481b8ea312f220345748ab30f4a01145ac8c531a6a10ac4f98fdd1d963c827eecc47177e2d646b182351c1a15ac6ed8fdd1b9e19c40e483d102b226e47954fdd83da35f405e8fdd1a4d40de7da903302e2378c4ae8da50a923f7410c503596c23b2a731ccfd074a124c28d884d1d46030c4868979101a2ba455987a51cc601127d9cea3101a2ba455987a5008a25746f1856b1922322c6e78f211f663b3a80fcea3018624344bc880d15d22acc3d280450ad62fd46ed8c531a6a10ac4f98c91191605c46f1901f1bda030c4868979101a) (q (ReplayFast.packedGroup 6 0xb5a8c6cdf11b5617026ffcc8f1bfe32644224b679c0a2d9c561518b80d614dc4db8743211136a66aa889b0fd236a28c4cd550c8a36a27fdc94f03da3fec36287b29d63253c75881ec99ff253c7fd8cfe9d9b0eec76684350afd34461dd8d1101c218ca781c1cb1e061aba7c7cf8f03953e6e7cd81caa30f072c18783a4a30b072c279859ca3070b2c42686950a35343e165884d105a343a812c2cb0d2a050a78dc323090e02f44128f1b204a049c2cf50259166409277ccef906453ace19183a9066533de1af854f19ee2acc0324ce986be011467484ac9a6f0d7c26f8d3699eb33d41af5007a00e0d141af4f1f82e209747d58f1e9fa705c412e8fd313e6045a6a0cd41051205c277fc1711f563bfa818d0310dce09727b7c25d1ede3f4a5fec2e700fe2ff450a81389fdf0b9c4328fef1d653b961738ee50271460601c86aea2ff121c05e867f11313c7678e84869e8702f44128f4311313ec67d880bc9dd73bac314854ea2fb1f4c2a74f2380fe3c8c79b4f7193263dc410e4ef79dee264a8bdc99300ae02428bcc9e1043933ae675821ca2ef011426f87a49eaf01144b5892e9da73b4c7ab4bad8ff219045d64d478ff213846a351758ff2115a8b9c7f9119145c631b810d1a8d45be31b824ca2db18dc56e516b8c6e1d6a8b4c6370159459e31b82a2a2cb18dc12d4ccb82b2233c665516382b22a4409a4ca382b217446514c7b82b213f463d516182b21c628afc159166145760ac874ca2b7147437f8134a2b314740f88ca2a2af14740948c7a9683147452f8b409b3714744208d9aa2ab147408451538a3a19aa8a8c51d06e9453e28e8730a29b14743ed514b8a3a12428a4c51d092d451e1e183d51945370e1e180851b8545161e180d31b35450e1e18284a2830f0c493513f8786217a89ec3c3054944ee06f816917592dee06f88e916f539ee06f833f1cf544e606f82ff1a8d44de06f8ab8a26b037c396513381be06a2898c0df047d44be53e89c917593a6e53e854b1d3544b653e826ea25729f40af512994fa1caa893ca7d069944962e782651b85417e2e787c520bd31662e785ad18b1448e2e781bb1b3544862e782aaa23f173c50b4f9787d600947cb511d87d618fc665511b87d6142c09a511987d60dc482f511787d6212462c511587d621c45a0511387d6161a888c3eb0401443e1f580eea21b0fac3c1510b87d614d2884c3eb0911441e37c828116f5441637c83a6a2071be44d851018df2165287fc6f910a543f637c86f09ae3190c00c8d70a1f7190c3338b7aa1f3190c12c8e9aa1ef190c4d78e7aa1eb190c4b68d46a1e7190c42d50f18c861d22877c84d055a0cba876c84d0926146a875c84d153a343a7fbcab70e5210440be4ced956e1ca46768ff6a1d3226c4e38ccaa1cf226c0088ca2a1cb226c52b8dc2a1c7226c3018c7aa1c3226c1618c58a1bf226c38e8d9aa1bb226c26250db913606fa86cc8d31d35435e4e58e9aa1ab05b474d50d38f763a6a5f9c0f117e543462e68bf2a19f0d546b850cd84ae2eb2865c441175943262a18baca18f054473d50c58a5239ea861c8bb1cf543063108e7aa17f18ec73d50bd93d62dea85dc18b16f542e62b78b7aa16f21f46a350b58bca351a859c0751a8d42c64b88f96a15f059c66550ad86b2332a855c547199542a605f8134a14f254465150a58892370a851c98718f5428620c905ea13f015482f509d838a316284dc6a718b142665178c58a12f1a8c6cd5095923e2a8a849cadb0ff942461028a30a11f2434061508d92aa16ea845c493028534465788d1099c7156c671508993b2338e2288ce2a10f379c39084a5002616e2750ce071d413eee6fe8fba9fdb40747f64fa59c223e927a7ce111e9d392e6f38e4a9fd737c47f54fb99c223ee27c5cdfd1f153dd66f68f749f5f364c7d74fc39bda3f0a816ce1920593a466f38e90a10b38445774f839bda3e0a7bfce071efd420e7038004a103382c251507f9c2201ba83ece11071138067008310a0f7380427a50799c02224a83bce0112f941d66f68a8ca0e7382c15f50719bce16e2837cde7146d41b66f386b0a0d7379c49c50699c261b8a833ce0b0cbd419670589e4a0c7382c13c50619be604ea82fcb7f11c541766f388f09c133824013505b9be6183282ccded1139415e70c8582a0ab381c2a450539bb2080a828ce1910a9413e70388d0a09b381c0b5504b9c0e0d6a824ce110ed5411e70888f4a08b37b423350439bda027a820ce110af540fe7088aeea07b38244b9503b9c12044281ccdfd0849349e6fe8ae49e5737f411b4f219bfa017a7eecded0dc940ce6fe862296832d04269501f9c322bd2765cdf302f134ce70c86b69d0f38640734c739c161a82796ce1116113e866f6812e9f6b37b418e50379c22083a806ce110be5349670883f49a03381c0f14e619c320e2a732ce190ee134be6fe809ca02f37f453a4e219bfa0a0a72ccd7512393f9e70084989a43386c4d44cf19c361f2a729ce110f1934fe70880329e0b379c1454ce59bfa19a27c9cdfd10113ff65e589349ddf379c4fa4d239bce15da673cde70cdd3a8e6f381929d03380434b4edd9c022872737ce01106934b66fe87ce9cc7379c0e84f9797ee2bfa68ecd8b1a393e465bf85531b9e11b40ca8f9111c63e5c1db50279912409a7eccc871fb139ee5df8e7aa01f) (ReplayFast.packedGroup 6 0x4b966f19054a5c716dc85952e1a24a47de6ad91f6a5bf479c594906aa5bb36ac6ec8c3b11b6479c8e88fc51652455c40e906a9ee3424464f8ca11ee14b6e76f8941211e3b647a88133039a3a648f080611b2a3fd296cd07522ce231296bc29b23194b566488c8d20754b4e6288c4f21bd4b469108b0f16ee2dd45b79207230231446278c471dc6460c74652cf9a9a4162966cbc91a0a1962965cff30cb14b265db8bbb25623bb2963c45520fd4b160b186fd23c235948e252c38e2e17a486952c19baa463295fd05324ed4af66598ef5197a38b295dc6ef20d54ae62bc919ca56f312c6248d9aa40f43b49038d0ea56b28048c652b396de2dd47818d0aa5633b4c7a652af99aa337483e52ad99c2336483e52ab98a64472954cd5b07860adc06652a799864262952cd931cc94a8e8c28f8f21d6311c5318d0aa543241c1058f10a53f09a44eb90ed19d94a7679190110e4a33d42158d0925373b7c76c529996ae2c6c7484b679eb6420c83184b906ee43fc5b350639eb6420c25c9062a52f34e48e952959e06342a949cd191c7a463a755c5d9137a0b947958ecf113e3c52780d1851f1e311c6854fab9f5607bc3d68f009e6f3cdc00785b71d55350e6a18f36a5231cf40cf89d71ba631f494683871ce236c41e2928f9f0a33ba946cc7d0cfa374c4eb91931e6239f291ed187247949fe93f8e70a5173cf477b5289a0223dbc0988f22a50f365c9245285916e08c4941d0351e4534963648d24a50336047d0527fa22a0f1293ecd7f235949ee8fa808f1f9949e661e91e6a11b38cc8468ec724ee311c7815277a30e39fa93acbd9219149ce26b845324e3460473f5269a30e49a2937cc7d24db375474a526b9f1e46145b48d0aa4d3343c92f90eaa4cf32046ea8e6aa4cb422c587918116d24092931cb39167a4986576918aa4bf2da47815007a026401c808925da11e342292dc99123c149665628bdf0e2e15748698d652365495e34d8e9aa4ab36648f0525396be49466a990b2a49f02ac837524d87da434a7bcc58b1ef1492e6759176a493420c7bf84b916cd491e73c8ebca48b423c91b5243958a162c89b8e251f6200a46c790d8a42b368c6238e7d242a48ca81ec89f2079424e9058bf117de2fac8498ef71d6633046628f1ca417482c5f88f3ca483461c5ba8b6f247948fe8769183188e460291ed0eb1a1e311c781523b978e2f045ec8560a4732dd47c78b6f188e4614685523784423ce432392359d92483a919cda31fb948c667e90e6a44b4894716522f96de342c9108b75230239fc67e8ee51e06191c764522da4422dd48c090eb21da3c0c67e921f9d8e3b9490f522b987e310473e522997de2fac913cfb11e96489665f8e28982f3b4c7a68ec716ea2dbc719920da41a3c0a676cced182e1ca43a1817c982f304c60b8cfaa4474604687522199fe3e6a90fc6471e9948762788553243741ac69d8e7c9f8b368c6428c3d1ce23f143dc865323cd48666e69192a42f311c8c090ed1b4639f47ee921595264732909cdcd18fa0a6c1469211a32638e47f2520f96ea2dbc7ea520da30e311c73f4e1d96f22ddc7b982431c39482e5f78beb0b163c3a904d20916ee2dd45b791871e0631446278c471dc639fc746520996ee2dbc7198d0b240f312c6248e8d1dc548165ba8b7719da3c0c7194d1798761dbc68c4cf39906321c7768cf31a2e3fdc7714f959bfa26ac7ca4e5596fa376472a4ce380d614dc4db8ab70e520ab445787bd19c5408e6fb8e11204539066fb8c891c813876576806b1c3934f66428ded1a793efe6428df11f7d3e1e6f88dcd1f0d42260358537136e2adc2089088a40701ac29b89b70e52013c6714fc5990a374c7e24f498ab237f47a44ffd9ab21fe40068ffca4032e743fc86b5157d47fe6ac863716463ff2779cbf502b22a2c7794e5982b20fec72c51fd973a037c0ea8abea3f72e7453e8a3b157d47e62e78a1f0199414e5be85cf05f6414a8fbc3eb093a03328facb9d0df212d455f51f39ab2190c3d58ffca3e3356c321841f0ea547be5ce864310a22afa8f6cbf5113613fc77951eb91361e5c72c51e9913620e406651e796fa226c4b49052a3cb35640f58ffca3c735641dc8ffca3c335640ee8ffca3bf2e741688abea3bb2fd418d8ef2a3b72fd405a8ef2a3b32fd437b8ef2a3af2df42f19052a3ab2df443d9052a3a72df40859052a3a32df426e90529ff337b43f985531ff140b66c4902c9a2720545af8d129ceb32146f88dd5187636ac6f387410a7e25dc73a82d69f5b36ac6f885591f593e766fb8f9c9e6b2fd43668f34a39f31046f58324a39b31046f58136a39731046f58700a39332346fd8a0ca38f385429651c5973637c421b51c3973637c43ee51c1973637c45794e6d977637dc73651bf96a2379424651bd96a237943474f09978e3c228ddcbc11c1a16828dccdf5015146de6f58b65129546d66c58df70fad46ce6c58df700d946c66c58df7086146be5cd8df115e546b65cd8df10c6946ae6c58df7048946a66c58df70c5d469e70b89fea34b31046f5850ca34737bc3f051a19bde047a8cfcdef0bf138167028c970b9546766fb8c890b65466e6fb8c89146546666fa8240a32f37dc64481c89d6b385475a51959bca30cc2be51939b5637c449f4ea59be23a928c8cdab1be2290274acdf11b563a528c7cdf11b56))) (q (q (ReplayFast.packedGroup 6 0x31346238ec723024e665ba9376a72f36147d053959a924c529c9c42120694e468ce8e3925ad4c6e98d8f5c9d733ae482d538f96e62dc4128935f161e306c60a938919c64e366a5938b96be4b8a9c4c1c720014e1e65e8e2ca70b339c5c89000a707071c1215381a5623b1a9bfc4210ada149481a917d1dae35344988d891f694df671487171a094dee6c18d1d236638a40148d04a6f3314c9bbccf51e9a4dd680893738c8e423c11053719c1a176485f8d511a814c2e8458f4d26154dbe76c8220a6db38342ec90bf1aa240d2970cc4d1a6a10ac6488c8b202240d4970917ca6d7241c1059328a6d3358c8595367933e341a9b2d2a123654d8e6e08e86a6c33fcc7618cf4a6272ee4989535f99fe3e6a9aec58f07da25d4913535b991a322c98d903899cf339c5d28d22a6b34b548e65357a5d23dc46508f4124163bd47a68f550c8e0884847901119ea330c6638f78a6ab2d64782535397b2136a9a8c69b26954d3e24f934d9b2e434a9a5cd4916c242fa9a4cbdf21a54d1e6a58242a68b46cc5d98f4d1dd94d0e6638cc326833be499cd3391c5948d667e933d1c654cfe99f8c53246a33d299fccfd1c663d34763933d9e062da493b533b9e963ec499ccbe71c514cde587918321da4cd65b49180a6674c9c7098c8f191630ec29f8fa711621d045d88ecd26632edc2ef531596c22a9485f53299c5238925ccc8831cda2e6469f532f97b2177a996cfdb19fa483c8c38fd521da4cb49078d3508563b7c7058fdb1942043c5368095265e4ca494e8ed91eaa088477a8fb71e8236049888ac514864c548da532fa5d23dc47ed8c5d1922322c9978fdb19423bd47a08ac52662328477a8f4102c634d42158edf18ba32346488c8b211e3b64808903519ea3b3c4c58efb266614643a090331c263fac776931325614cce29f8fa6a66308847db8d81110646ca997cf55179233d497a929d1e7a4044767908f1316088477d86471f6e3d346c09325264e384c7f58eed12ee3ec4441858b158a46ca996d2f319ea404484782211f6e3604995cca125de3bd47a08ac5177634748d9820b1fe94ca669a842b1fb632846488c8b26523d5477a8bc91dae4cac99383411c863b3c81a908f04422eec7db5329a41e3f6c62e8c8d1922322c67a92f520223b3c847898b04423bec3238fb71e9a2ecc776853f26514cae62e897725914ca63a08f2aa64f323464590390a3240ca992c16320324c6446291b2a6473914795532196b63a42811cb7316b62ee46c5902316e62dc45ad8bb91b162e545cb82232362090c0ab834b2252355c8fa8bad0dd24c7a811ceef0ec61f545759131225202948d990231ac2299c93d531f94ce34fa98ecbc3178234fa98dcf19231d4c662c585e9072e3c3a98bd1ed0b7e3a1a98ad3111eaa13bc5cc8d3f0e2e3fd2989d3111eaa290c56291b109de2e6469f87171fe94c467aa85e9072e3fd26d0cf411de944866268ca11e823bd47a68f551d53191c67a8ea904414c2e7639186a60b311c67e8e331e063d34763530f96b63a4297ecc4d1a6a10ac76f8c471c1633f46508ef519fe3d047cd87e3158a2c3c97e8221211e4c3c97e822119423bd47a08ac5189a34d42158b7d1c164c1476392b11b022eec68e91b304163fd2987d0ed21de461c8c093091d8e4ac45dc930f16e62dc49848ca11dea3d043f18c1b182a4c049858ed8a61f18c4987930d1db14c3e6468c8b182a26f498782b1019644847898da0a61f2ee46268d350856323c64588b1197a2d6c6838eef172a143c8d88f511c36267c83f530d96e62dc460d8c1526173a4c844822319cd4c2660d8e69182a480e7fb8b39167a2cfc90153058fc63b7c60d8c911cd230548c38fd521162dc45b98ff716b64c1476c930113163b5498390890446348a983c00f24a54c165ad8b7316e21f8c691822304864c0e6a592e2a60326f497c52fd9fb6191c97e8fb6a5ff461c7a68ec6a5fb2df467e8c1b194239a477a8f4d1e823b1c3f18ac5230e3f5484590ed16e23fdc5dc8b5b1f822e547774e3798fe37444c086db1eee38dc95c52e1a5c23b3a979cc9f24954bee6508ef51df233f487691871d8e3d343238221211e40447348cff1f362c3c8778c1b188e46045b88ff71e82290c6268d3508563b7c70585e701da281c4b78ed922fa3b5c97d92f9012e1edc9798ddd1a0e38b44c092d51c1e0fb469f52f399423bd47a08a4325e6260471486c90b1e34fa97dd08f16b631da97ccefb229632346458c151b433e9c819832d1b4131de6508ef51e821f8c2c08c771ea14bde6268d3508563b7c6238cfd1eaa4bbc5e492f725d23dc479e8c4d1a6a10ac76f8c471c163f6c6488c8b1d9e4be491b922d211e2bf404a901124524b848be52f99c16322c6488ecf16fa313467e8cf52022423c11086471e9a3b1c8c38fd5211643b457e809519ee4b847348b7118363fdc9748f711e7a3ec42c587e316b6391a97bd2f5021e48b48768cf5230e40447638fdfa11e3f7c7a652f59a6a10ac7ed8d41206a49169228cf4a5c337849704c778a1e2ef477752e188023bc4095915f1e6614046ec8c1b1ba24bcc18989811a0e19848ee8c7725c14bce6e892d51eee335c978c6611a0d4bbe9748c9f22f23d5a976cbb7090a177a975ccfd18ba3b1c7769187176e12147f590eca5d33f6c809900720224912973cc911916) (ReplayFast.packedGroup 6 0x327c6478c8b182a4fd47a686470442423c1a7886f26ca4dec9588c871c824fa483e82b1000e139472f88b11a0e38b463792ad255e336c8cd800b0f522c847e7914f22a2479c89e8f251a3236e46e08db11b4e368c8e7903520c24ff44008ed72802468a9b2d2f310de0d3c5ec8f5517923d343238221211e30e47618d350856328477a8ef91e82323c6458e55208237046d386311e1640d48a48e2d1162365c24f8c7521a64c3495092b0a80b49dc763940527c64ac461d834f26c950161a78c3b1eaa328467e92771d8e3b0c60d8c19191e322c640936525624fb41588e5f215a15e48cd800b0f523f3c87086ef20dd4d9667e92771d8e32847aa8ef51e822b145e48cff1df24d7c58792a126ca2eec8d991831ae635dc6bf8ffb1d9a236c14d8fbea80730e48298d551b4e368c81a90ed06024bf2a00c4bd1a654dee5ec8f551d8634d42158edf19423bd47a08ac517923be49508bbb26f63b5c2928ed927ff20549ee53fd9b262f6424f93278f02434a9bfca351efd4f8672a90411b82091c7708f76a7f728d480b53f5a7e230e462392f319423d5477a8f41158a09445e48ef919fa38cc7ed8c5d191e322c76391871e064fd48769365069e21bc64093fb27e23204979886f069e33f4763918727ea43b47aa8ca1188e38cc7818c391d8634d42158edf1dea3d041288bc9211e40449f08ed926fe30e46508f551dea3d040b18c5d182a4c348208e830c621d0477d8eed25924fe499353fb84423edc9f48e41261a0ac43d0800720fa382c72f88b109ca4e0c6838c6f1dda4ab49578cdb1b9a466c00587a91f9e45448f38d19100237046d38741097a34cc84053f99c263faa9fbc98125a94fd67aa8ca117b230e49798ef51e8225045e48c5d191e322c6d1834f10de39548f3905306762ca43d482b11dae397c4588e2d18ea1e046c78d192052434c46d81ff1dda4b249ebc0bb0bbd4f5666d9046a7e70d9c74152a9a552370a986ce4120814f867618d350856328477a8f412766382c43f9035261f369c07f8e54a7a722dc1b38fbaa7e34bcc9af8b0f27e24f4c9878ca11eaa3bd47a08ac517923be49f093d126ca4ac29f0cf55261e328477a8f410fc64f845ad8bbd033a3c129e9d02526122d6c7aa8ca11dea3d043f18bbd033a3c129f8d35f161e4fc4979930f19423d5477a8f41158a2f2477c93d3205e3b5c9e893d925614f4e6508f551dea4bcc9878f4d0c8e08849e98f410fc64c349f98bd9187a2f246508f551dea3b0c69a842b1e9a191c110908f27aa311c7a08ac51df24d7c587908b21de46046d191e723a2414c3d491490a024f5c7aa8ec31a6a10ac76f8ca11dea3d044a08cff191e322c8148c75190622c47668e03137a4bb476c53d7a5622eec9bd91b323623b5c6b284ef202a38a49eb9034a7e74c245ad8bbd033a3c129f8d02526122d6c7aa8ca11dea3d043f18bbd033a3c129f1d3e31df14fbe26890aca7db3d547618c1b18323d6462c819523354fae19d8ed6a7d33d648298db9204d4f9e5ea813309b54f9663f9026a7c7117c2b59338a5fb36247d0538f96b60a6478253e1988e37b47aa8bc91e9a191c110908f20223b0c69a842b1dbe328477a8f4104a24d7c984908b230221bc9f0886f187a4d7c6239309211646046f6908f1eaa3b0c69a842b1dbe328477a8f411c0626f476c92fd271d4f869f0886f187a4d7c6239309211646046f68ca11eaa3bd47a0938f102a4bf29f0ced926fe4b86980863120814d965dd9364a5fb4b8497e537f9c164dfa970d35f188e4c2484591811eaa3b0c69a842b19423bd47a08bc9271e382c43f83e908ba40d476b8da701fe4b829efc6830f023c429eecca11eaa3bd47a089410266177a9edcbd919423d5477a8f411d8634d421592daa6c74d8c7ee53d997764dea9ebcd05093e434a9eacf411c1a0bc407f8e2d206a2f7c9a653d39eaa4bcc9878ca11dea3d043f193d316b62ef40ce8f04a7a7386c7aa8bc919423bd477c935f161e4c248778da325424ac461e886f23ce1ea463f902898ef45248e8530d988e423c7618d3508563b7c6508ef51e821f8c67e8e33230e3c0c84590ed2612368c5ad8bbd033a4c3476c8c3d10de22dc63b8e54a61f3d54763918721164c3c98453d188be15ac683530f9d8e33f49879276a79f3734813530f9d8e33f47198c471e06328477a8f410fc62ef40ce930ea79b08847db53cb8e263f5a9e4cf4d0c8e0884847901119ea330c6639328a78f380c3b78f2d10da3d429e2cf4d0c8e0884847901119ea330c66393b6a787033c5eb90d2a78314fc73153bf8b1e0fb478853659b024d9292ed2451ea249729decac5262a35bc6b191b3236a2e9c60793bba5863c429dad3b70cf64ed29dcc5851e5a2e4c80053b78b1e0fb499453b59e5a394c364871726514e0e5b98b71272e40046a59382a7672dcc5b8825127124e341215343a6864dda9d8cb7316e24e241218d4b25014ebe8c390eca48b1c942158fdb1ede3d4492253ad82ae44a43748f2d1ca61b249d5c7171ed53946728907aa75336048d953a7815641e29becf2d1ca61b249be53a59aa220ec85f53a38a423d6a9cccc4d27314e865e18bc1206d4e163f1825127094e7e67e920f24ee313467a533f9fb633f47698fb7182e0884847901119ea313499f539da6c24dd47a6539ba6be2c3c8459025230e)) (q (ReplayFast.packedGroup 6 0x38cc7ed8f0326fa4cb49888da31f6e414c110850128114eee9dd8ec726224ac29ddcc4727e232847aa8ef51e82290c7618d3508562f2477c8cfd1c663f6c8c38f03277e4c449be8fb7044232049f94f35a7e232847aa8ef51e82290c3f18ec31a6a10ac5e48ef9277e4c4479a93bb280e3b1c7a68c7f27da191c2808221211e50fc7aa8ca11dea3d043f18f35280e3b1c7a686470442423c98893bb18fe4fb428093f11d8634d4215935f161e50a47aa8ca11dea3d043f18b5b177a3c12a14d309204a2a949d2934b285150fe76b93eb281238b4a138cbd1c1a1484a1f540799fa461c93b908b280d4eee6508f551dea3d043f18cfd1da64ac49858ec7280e49da79acf5519422f645e493f11dea3be49df8f4112822df479a93bb1e6a30f47aa8bc927e2328477a8ef9277e3d045218ec31a6a10ac6e894431d8e3d3463f8647204e08843d48b21211e506c78392fb1ca5510e6238f5519423bd47a087e319fa38cc8c38f0321164c245de9320a7773b5c4c88d9124b6177c43c8baf1fa93cd66238f5519424c445e493f11dea3be49df8ec31a6a10ac76f8f41148633f4719931325620884763908f230e3c0ca20937d1dae025436c896f27d643b476c90351e6a38b2988cbd91eaa2f249f88ca11dea3be49df8f4112822b145dd93112366041c6b28c0d2775510661e8c471eaa2f249f88ca11dea3be49df8f4114861f8c7618d35085633f471991871e06422c9be93091c162d6c5de94191dde40d45cb85211a7d50fe8ed8de3206950ee9f88f551d8634d42158ca11dea3d0498a943b1aaa50f636692e6a877290c55293a51a7e21b47e95439a04a4c22a1bcca11eaa3bd45e48f4127e24fac716908f1d8634d42158edf14863be467e918724ee4c5455293a51a92509c81a90ed0db23cd476c53bd94862a949de8d3ea627311c9f88ca11eaa3bd47a08cfd1c663f6c3238fb71e9a3b1c8c38f0321164c4c9844ebba0f63aec8135435925a41eaa19cfcf20d54b5661c8cfd1c16025436c896f25aa40d48478f23044214fc3238fbb1e9a0d9c9fa54318a7e3eea9f9d08f18723b7c7059419206a179c9f9853f1db150268478f411922382c36c896f206a3b5470686cd1c5a2f5ca04542f9a7248ca96acc3d1922322c52e93e90a023b3a97dcc3d1c1650649f88ca11eaa3bd47a08a431d8634d42158bc9202240d40768a07021e4bec69f917d1b46383c8f392d5089e2604683542d99fa29b42f3941d21d93c465808a091e2150ae45a9034a853507487754279806394c7148b011a0950966f18fe10d9a45248ec54238c3e40caa10cddd23d9507e88c83b69fab4fc45e48ca11eaa3bd477c8f4127d634147148a09188e290c7618d3508564d7c67e8c031a7e02544b786c91faa460476390ed1e9a368c81486470f520884721908f282640d2a0ed0152069506e706852123ce369c81a54199b4e2974a0a940aa82f3bcc8ea5415a0a614029f9cc3919fa30542f3810f1db24fcc8765413a7e23d547618d3508563b7c6508ef51e82290c5e48ef91922322c80a8ed727d634147168e291bc6413c70589ab180611cc76c53658e2e434aa01d08f1dbe4d7c5878cfd012a1b644b791831db23cd481a536d9c9a4752988d3f119423d5477a8f41158a4c448d853eb8e2e2f7c5809408a81732446458da71bc2413a9f8cca11eaa3bd47a08ac50fc62f2477c8c8f19164bcc9f88b7d28164f8c8a78ed727b250449588ed31c5a3b1c9859235280e1bbc6408e4aa29f453c77c54099b1e434aa05d3f116fa4bcc7aa8ec31a6a10ac6508ef51e822f2467e940b274a50249f58ca11eaa3bd47a08bc90f9a3b5ca088e2d1bc63c2a9f5d035211e08843238f4d1d8e461c91a8c811a1a38b49a8941127d550267aa8ca127e23bd47a087e3281232847aa8ef51e824fc49d28b6128162df49798ac51d8634d42158bc91df24db481a87cd1dae4f64a018c7f27da50447168cbd26c950465ec869b264f363c99353f59d8e4ebaa05d3f116fa4bcc7aa8ec31942502c61d834f27ea423c11086471e9a3b1c91a8c810dde503c686906f1f9e42aaa07cc810dde145c8379047281b392429d540b9eaa32849f88ef51e821f8c9fa9409a11e0884323930b280f4c245de819d26a94fd66508f551dea3d049f893a516c22df49798ec31a6a10ac60d8c911832322c9fa936d206a277476785010256390c62c87d92092145c66591a39bc63bca97eccfd21da352497e53f599423bd47a093a516c23b0c69a842b1922322c9b693f52069453e181827b26714fae9f590eca6f7405476b53659bc6476aa01ce0b27e24bcc7aa8ec31a6a10ac6508ef51e8209445e48fdb19fa4ac47db8ec70442461c84790350f9a08c476b90ed1b1235247d053f5a0823bf677e8ecea80b323464f8c8b19364be47959033202a2b4c83453a596c24e929f8d2f317923d546508ef519fa4fc4a0293f125e632847aa8ef51e822b145e48ef927ea40bc9e88ed727b24ac49e88fdb1eaa2f246508ef51df23d04562902f1dae4f647db8221211e21bc1a78c471d8634d42158edf04a233f47198c8f19163b1c8c38f0328060ac472f8d071c5a4d949fe8e0b206a10841188ed9276643b29b2cf551d8634d42158ca11dea3d045e48d0519ae4ff47dc9034a7eb4fc461c8c4725e63d547618d350856328477a8f411792) (ReplayFast.packedGroup 6 0x45241188d830226397c97a91b32486127c71253b1a1da36049fc8157069623149e3917522ce177c4c893b11f61510e79a933f17762f645be939b188e362c9748f7119fa38cc9848b5b284e1f8c3b187d515d6482c89091291d8e3c0c5b993c7236647d46b08fcca70f236c9bec53f26353f566268f3525d23dc49058cf52022423c110864719fa4484763918718ba3af49fc8d771afe360474e8eed21da0a6c9d3c8db1f8950a633d888317762f649748f711e7a3cd45628a43128246cc8d881071aca303496194291d8e4c749e4542997b22eec4418ac523663594961867b1282041c8d88c0d1ac2290c6c58cfd1c66483c7818bf316e62e648fe808f2191408e33d888317b2311c9748f7119fa38cc5ad91b92416448476390231e0546e65dd8d8b0fc62b144a08eef236646c40838b511ac235dc5ca8c0d219246e48f789f8a7e73cd49828cfca7f3162c5dd91b31a3a082c7875305a5de4cac9ce8d8127e9506e562816304a230f45dd92e91ee23cf467f8c471e6a4d7c67e886f069e3204a0d8ec72732460498290ed0c8e360411091b31a3a423c105811320224f2491393f917822f1416c84bf04a2313479a87251a2638749f9930f28524bd29fccfdb0a4a3eec8208e550e82091c6dc8dc11d9a3b849fc8e86a85321fc51a8fa2a7e7382c47390010f4e45f2a0dcbbb188e33f4719920f230e3c0c87693b11b0246cc68e820b0226489a96ac7411f753bce1a7886f187a323c64591e723a21f648a49367a0fa397c9b353cd9f8a0884323940385363a729decda301d230f46268f35191e322c437834f23ce474472a87d92292382c45b823106f241f472f8fdb25ea341c51a899f248a3884929825f139e387467b53c78416241c7b55427833a2d6c782543b991a322c4de9437916e3caa9e1cf311ce13f4e9cc8f02a65b33f48c390ed16fa313479a932d021e297497a5419a8324bd27edc72508563b7c7ed8ed9246e4a729f0cded187a313479a8e2b19ea3d0416c8d651ac6360c5b38ed725ea350ca0c52259df20e5c2f49224a76321bc1a78c39189a3cd467e8ca1288243b46c093b12832395482092f51b7237046aa89b927c23e847858ccb1302240c67b53b19c164ec2a20cda306763952989cbb31afe3472a09cc5d06ce236c94e8eed176635fc37e91aea77721bc61e8e54a7e336e48f35311851a3f9279acca11eaa3bd45e48f3526224ce476b8e1b27e23d044a08a431df22f6433d93eb1a0a38a44c88d9124b63a6443c8c0b1a7d4ce677c86db0cc24ce2978c6db25e14c469f8867b26224eec79a8e1b27e232847aa8ef51e82290c7618d3508563f6c67e8fb725620884763908f230e49dc91a9011262a2a949d28d551a92394c69f903521da382c7078319282645f420083611de234c29ddd3f10cf64eec9f8867b26263b1c98892b0a6273cd470d93f119423d5477a8f4112822f248c3908b261227f49898221211e2f64a208bbd1dae26442ef4f35a7e219ec9f88ca11eaa3bd47a08a431d8634d42158bc91df2323c6458f3518763f4c9e18c87286e3b5c9f58f111a0a38b47148cbd28763b1c7a693ed0c8e0ac42808221211e5024a1393c71c1a22c2a1dcbc919423d5477a8ef91e824fc4a1b8ed727d634147148e2d1e223cd49e18c871fa630ec67e918724ee48d4552934b21da40a400587a91f9e390c377943b0ede41baa1bcf352786321c7e98c3b27e23d547618d350856328477a8f4117923be460d8c191ba2409c00587a91f9e390c87094371d8e3d34377864720de08843b7853f277e2f6496d543798764fc46508f551dea3d044a08ec31a6a10ac5e48ef919fa31748c39277154a4e949a590ed202a40d484782210c8e3d34377906f20d614fc46d8f231dda4efc5ec92eca7873f4c9f88ca11eaa3bd47a08a43158a3b0c69a842b17923be49e18ed727d63c446828e2d1c5250dc7638f4d2562191c6c193bd044246d4a018c0f1e5950de7aa8bc919423bd477c93f127863b5c7888fd31e823f6c67e9277286e4ef49e653c39fa64fc47aa8ec31a6a10ac5e48ca11dea3be47a08fdb19fa4efc9888fb725620884763908f230e49dc98a8aa5274a4d2c6b7903521da4f0c6f090151c5a04ac65e86cd1de53f4e79a8c3b27e232847aa8ef51e82290c7618d3508562f2477c8c8f19162df49dd8c871fa63b1c7a686470442423c9df92d51eaa2f249f88ca11dea3be49df8fd31d8e3d343238221211e3cd49dd8c87188e30ec7a08a431d8634d4215935f191a323c6e8902700161ea47d9941b1ca634fc9f98e0f230250a43b793a6a8533d44a0d9428a5ab3b5c9f592d51faa34147168e0d1c5232f49f493c7056222c27e9cf352776321c6238c3b27e232847aa8ef51e82290c7618d3508562f2477c8cfd1c66323c64591871e063f4c79a93bb190e4fc46508f551dea3d045218ec31a6a10ac5e48ef91e224b549be4fd39dae3744813800b0f523f3c8a493bf17b24df47059419287e41bc0558fd31c1a1c5c9c34fd3a77e290c69f86c905de38a47e994431a094e1e9c388b0a887365c926542985de34faa1fcc3b0ca614fc8f38da321da29b40879282a77732847aa8ef51e822b145e48ef927763b5ca1f8ec727b24ac2a1fcca11eaa3bd45e48f4127e24eec76b93eb1c5a113c77c8f11188e2df461d8e1114863b0c69a842b19fa))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc65e8d070af2267c957919b001645348a8919501254fce922850f19cd4e1e79a8c9119164ec497a8ecf1c1609fca13d42720014ec65b98b71146a353443f90f52712090a99ad35f21164cd49cd4e4b9df6002a996d32d206934c66b08d5f21914c762928303281d4d367a0934d1c5950a679a8e0d0bb243dc6a892f4a373236c7e552fb9926325483e54439792510c79a933f25d23dc467e8f3d25f646e497d94431e6a4cfc67e8ac514862eec441867b236650a46b1931524ee3b1c98e9378a3734d5c7639277246a19ec5528b6116da4ba47b88f3d26ae3b1c8c393192416162c6c591b918a62a945b08f3519fa32446458539225244dc87b86e91ade35546a88d491a7e394c97a90ed1c1e0c647058cf706c24dc46988e250dba378c721904ea3732f645dd93f91ac2358ca09d0c31a2b47ec8974ef39cf602929b8cbdf21b14cae9af8b0f19fa29b42f39183202a4bd25bbcb7726f14bee9748f711e7a510c79a933f19fa32346508c8f25f6380c9958f4126ae3bd476392ef230e49dc91a908b18a625fc0ce924526122a040a090790336204c7248e5b1e6a20547ed93571d8e461c845819d26123c3c5ec8b610b16380c67e8c8f191607fc61d8e5f20e238941b3925721da4fe46a49355a252430a995d2fb1c064ba47b88f3d1e6a4cfc5628bd91776067440a932b03fe259c763939d25de4d545b790bf1de64dc29aacec7158a0944a218f3526be2c3c67e8e7f204a4c2461d935526f22fac5f78d151c4a504c71453559e6a4cfc5dd8ac528861c942158edf26be48bc8c08ef3236646c46b284ef21a64f229b8cd63236550c63a08fdaa6574bec4b381ff28863cd499f8cfd24ee42fc6b1932b19fa49dc9d28f35246a314c97a918703fe4d2c87693cd2116483c4b38e0328624dc411893091f72048c0a09244a5f74ba47b88f3d28863cd499f8cfd1942323c6458bd925f64ba47b88f3d28863cd499f8ca1191e322c1288ac526aa4e7497791b918a63aa472587e317762d6c7824e4ba6120d3c61d8c810dde41bc7258b291c9243a429d851728262dbc5b0937120fa0c0c9d851b992822b1479a933f17762f64a21872508563b7c9af8b0f19fa48bc91a8cff1de646c48d981070bbe35946b98d7f1b0230347098ecd266e4f2463e90d30d36023c099902523723f6c9c39308a6ab1f8c79a933f1776510c67e8c5d1d8e49dc91a94070dde4e949aa8c53286230ec97a92ef27e64cac6d293d91afe053c69e8eeca5f7162c7a093571e1e3bd476392ef24ee48d45b68b6125f62eec6c587630faa47d48949242a5f7501c64086ef1c96389434d925727f214e487c8d6f21ed495e34d8b611aca358c92b90c2a48744bc6b093f8a827145c3778c8120de1ec403491191bd63cd4a218c53267e2eec9af8b0f19fa3d343238221211e404467a94130a2e1bbc640906f0f6201a488c8bbb11ae3fec6bb91b31c36044ca07833b2451504e8c18d812366386ca078e0b20014c166c091a8a79b314c9e653e1869e314c6508c91191e322c7678fb913163ccc28b91491cbe42ba779c20b120e4f22a0dc83b1aa243da9e6d20f26ed50c61a78c3b1e6a33f46508c8f19163b1c907927719021bbc5b093711c9641bc3d88b291c923b149558e5b0a7601a49d6c8b1255e31bc0495437991a322ca1b4e3d9c7a464a7eac45d1fb544867688500a0472ddc9bb4ea9a6be2c3c812930b16de3aa29b8cc9319ea4dc2a13c93119ed3c3e2c5820b120e3c3aa21cf35267e510c70d9427179219ec5dd8bd91e6a2df49cd8c4725d23dc467e8e3318ba3cf48119309187250a490591211faa3b1c1a58f0322ea4eb42ef8e0b0a1204cc7768fdb190a1d04a1852c397be4b0aa13d4431e6a4cfc62e8c15284e30e45e493cd1c0620547ed941b1e6a4cfca21942717924f3440a8fdb189a25fc9228e03205e30e46468c9f191e322c60a8c9b190202ac83787b10026393c789914320f2046c74190330e8241a2a0dd2ef26564fcc9ce93d91afe0d9c38d8eed190a3a0a9e6cf3518ba3af49e692e91ee23cf45dd8bd91c363134817834f10de4ec42c58fd51f620d2c8ba89910bbd4f36977932b27e64d849ce8d771afe4044776908f11b64f329d8cbbb17b2386c79a8ac5128246cc8d881070bbe35946c18c0d244e3ec471490d319ae127c09992f51fb64cb62108fb8a7b3328477a8f411df23b5c56293d8a84f3cd499f944317762f6470d8b7d27364ba47b88ca126122d6c0ce91b90b163d0477a8bc925de3cf48178fb1284e360c3ea912927f1510e5e48f3516fa4e6c623933f25d23dc467e8e3318ba3cf45ec8bbb28863844441867b20464c24a14858b241644847638f031faa0d2c9d69175265a177c70989910a1204cc7d88eed1fb6375c6429386a8873cd499f8bd925d23dc479e8c4d19fa510c9d8897f102a07fc58d9245283632846d18ef325de4cac9f08ef4a8374fcca0d8ef30b16482c8908dc11b4e3b1c78592f5230e38948768d97041643e46c0853927f14ec65dd8bd925d23dc479e8c4719fa38cc65093b11e6a33f498281631e6a317475e93bd25de4cac7f99361273a35dc6bf901128263bb484793cca60b506c98253b18b163d0490591211dea3b1c97791871e064ec46508f411dea4bbc1a7886f0b1630f45dd8bd9189a3cd46478c8b1b4651048e88e551f62) (q (ReplayFast.packedGroup 6 0x33fc67e935f1282058ca218c871e7a382470d875108be15ac99d8d451d8e3cd467f83c71282510c6438dcf1fca0a347a68ffb0c8e35f4110908f202233d46498c951d52346459480131c92390c789853b277a50dc8428d931fb6382c54790569a8b4cdc6c48d452886321c7e78f2f22a641bc68c8e9b2886321c64f8c9b1b9a1d047f28f6315f6463274dd2451d9935168e58fe51b9a4cc2704cec71e6a33fca219449190e4ba47b88f3d2336409c2bc8dbb1b9a37447858ecd26762edc05d85df0d061e049e451a79b120f1c1288a8f08ba415c6b78fa0a6634cc476651cb8eea18c404b868b19fa4d7c99b8d89246a3b1c1e3825128863cd43928c8d1836327c6488c19182a0a3484c8ffb2396469c6498c951a123824842908f1c1640448be8b1f1a8a3ed2922cbb7017646ba754c36711b63f6c8d1d2ed1d993d763a08f5ca77b1c942158c911916404481a8cf50462324c767539fa8923cd49cf8ec7273a4bbca2193d126be3cd49cc918118722df41288c8719fa323c6458c15069e21bc9de930d27d2390483e90ed1c160ac42728e5f1a0e4ab466d919b0f522c848f3913d1e4a36e46aa8db1239e3e84830d0611af63fea9cfcb7d1e6a33f4719920f230e3c0c9cf9011211e08843238f3527322dcc5b89449189a0944a218cfd1942468c00587a91eb23f3c721853b1d5230e462680e92886321c79a8c5d1b46479c52e865325ea41bc68c80ab06ce236c9228fdb1dda121451a8e9b1f253aa68768ea91dea4bbc1a793d110de410483e8e0b09ca509a8d1d4432892321c65091a31e6a4e644a0816304a233f462e9453288651246438c5d1b46373c8148fa91c364bc46838ed7199e334496e8bd926623bb2a29d0ed28a6510ca248c8719123cd462e8ebd1b9a3f948138fa91d3e3a1497885b10e823b5c7ea9000a8a74bf477651a39dea4bbc9e8919b204e15e48d14ea99f9e3cd49cc94491872058ca218c8718ba3aa47ed853f1a321d0497e8eeca34736ec7858d06a5fb2edc2848feaa70f21bc986533181764cc297bd30f25e93a6e4e7925304853aa66268f352766382c22e887f1dae502ea0592f4a207361c41191aea8933cd4a249103266a27f49845335a1164e6c99a918716de4de476351039e6a440c6298c471d524c24a2492e91ee23cf4a218cfd16b63a6c3f18aeb2262162c9ab8ec7230e49dc552941b21ee4bd46b78d551a9243b497b85011eb2400a74dcf352206314c6238ea926122d6c5de8f04a5ef4054a1e8fb11c4a2c049b850f19a9e16dc725cd4721894fce710825f19ed440e79a9335261251249748f711e7a510c67e8e3318ba32346508c8b22063cd499a93f32611440e2c58f4124164d5c77a8ec7246a3c0c6268bbd17b2440c3b187d500ce44c48969167014a392c3ea912d17b22ef4a2492e91ee23cf4a2190f118fe510a878d0f11c364bc42ef8a8f1f61392e7ed94450bbe384c4c885091f623bb46e88c831c963cd4705861f1ca6148497a4e4ba5e2409c7258bd9187a313470894431e6a194c4ee93e925ee37046d391db25ea389429083ed1d354ec68f387b8a42f484c90b4e4b9c9640caa22c58f28893a6e6cb8e9aa88b0fb47b55103977a4c82878d131014a019c8b5916715d643c43b1910316e630f46268ec7230e2d6c7088f35288a019c8b38aeb189a3cd467e8da71b464bd49d890eca88b4bdc706844f14ba389497a8bdf146a179c2b08e21206e051478452f79d8e461ca218cfd18ba479c3d490272052373487692f727063bb292ec725085649729f9c7e316b62ef478251958bce4bd2a27c6d914123cb2811cc4d2045512679a9449289e314c6238ea9033a4c22a27d4491e6a4cd40ce9308a80f323464f8c8b19363bec8a990331f4e0cb48345449a8924ba47b88f3d28863284a03944f2891501e7a08ef525de501ca28c45f0ad63de2a24cf35266a4c24a2494511e6a4cd498492e91ee23cf4a218cfd1c6631748ca858b24164d5c76392351e062df49e88c3d10de4fcc3ea8aeb00ce2ef45ec9127225a459c2ef9445270e3f6c4c885091f623bb42928c83261951469778b5b19423bd47a087e3177a3c12a24cf352892314c6238ea926120674a248e1b25d23dc479e8ca128a23d0477a940725dd50d66468c8f0ce650d2a14cb6f26f1501e79a8c53188e3aa49848cfd26ae3b1c93b8b59230e162c6488c8b280e2bac03394292836459c97a92fd1d9e04ac72187d9208241244ee851723463de2a03cc4726ae3b1ca0352fd9c161f3411892fd1f615146a24944f9e6a314c6238ea926122d6c3f18bbd1e0951365bc9378a897266c1215449a8923cd499a819d261145368f38340a8933cd499a930919fa38cc65094491e6a4cd49848e1b25d23dc479e8cfd1c66465490593571d8e48d478193f315d6019c8b39445229951269778ef5273a3d0476387e31e062ef4990544790de30f45be8e1b2886323c64593e9261a0ac429288b11f6232f43c08e24a70f2d6c4378c3d16fa3b1c8c3944319fa323c645938718ea320c45892eb0562368c95f544596b621bc61e8ec7230e510c79a89bd1fb631fc9c3cc4d288633f49f48501270e43b46d193d9a6da40a28cac7e31e6a4cd49848bbd16b63c129f9cc4d1e6a4cd4984914d1e6a23dc9f9514d90de30f45be9443191e322c60a8c7f27d2390415888b120fa) (ReplayFast.packedGroup 6 0x2edca059383090244cc74d9445014a3cb47298c0b27553a2e67e92e91ee23cf49ab8ec7230e4ecc876920b1e6a3f6c53693b8a817382ca0594069d3712045059445225a041a895d4491872510c64392e91ee23cf462e912b1f620254a0b93331dda2edc05d93831d363faa999cc87191237343a08fdf9fca3ea47424e9ba2e61a129d9ce11289230e4a218c871e6a30546d18dcf17b24ecc9748f711b46512461c8c4d1e7a4d5c2c59443190e3cd462e944f0266002c3d48fcf2292479c68c8e0d11b63bb45db93bd14ba389497a83ed1b2e3a6c2ef53b39fb60d9c7418d190e362ca40f991e71c9a458481491959f5233446904e9ba2ea4352a05cc4d1c16043ca05512ba88637449789026a77304cc68f88eb084e45aca22913311164ee2a27d4431b9e162ca248c8725d23dc479e90291f52386c9788f451f621b24a278a8f0db21ba4895912d1a8b3f5ca23cc051d314baea2492e91ee23cf49cf93571d8e48d461c8b7d189a33f47198f03230e32847a08ef50b16510c6438f3518ba4bbc9e892eb069e5122975d2eb2886328477a92ef27a2512461c8c871b4640a43d4886f23cd4bae87692eb25ee409c0058fcf1a321d04776886f288e4c34705852508424e0c7d892f5141602ec895902ca5d74ba47b894431e7a4d5c763923527a2482c79a8c4d19ea404484782210c8e33f47198f0316e62dc4a248c3916fa162c6438c8f191630547ed92eb204e002c3d48b211eb23f3c8a4914b22a24504770853b1a3236744378e5f261a22c483e91e71a0e35146378cdb19ba37049568d33097a20029ead40727aa3dda97bd44327a2313479a8c5d1b9a37447768fb1176e02ec7f5912714164e0c705830125ed4bae67e8ec7230e43b4a218c5d1d7a37346e88dc525d63ec474e912708ba282c9a34d45a0fa479c1138da721014e7ea219449190e4ba47b88f3d1e6a1c942158edf26be33f44a0939f1a8a48bc91a8cff1d8e3a6c5ec93c518764654a248f3525d23dc479e939f19fa4d7c6a2872508563b7c91792351d8e30ec67f93c517b23a6c4a08a432886321c55293151e0e4d2c7298d5524ba4cdc70580ab1b9e3aa47ee8d3b20dd465673f9181232a002c7e78d191d524cdc9d98fdf1fb54656a248f3525d23dc479e939f19fa4d7c6a2872508563b7c91792351d8e30ec9e28bd91d3633fc4a08a432886321c8ca94491e6a4ba47b88f3d273e3514392842b1dbe48bc91a8ec7187633fc9e28bd91d3625045219443190e306c60c8dcf1d523f947d48d191652004c7e790e11cb63c4c9538c931a124ed48478e0b2666510c4a08bd925da3b346e68a432892321c6f392e91ee23cf46448f350e4a10ac9af8b0f19fa2da49d993b52306382c2f38ea9206a3a2c6d28afb1a794cce9998fdaa32b4cdc9d98fdb1fbe3eec7058e531e5a1c5c36493c89fbf1d047668bb70a12177a74dcf351a8a48d4763872508563b7c9178cfd26be4e7c4a08a4310ae51249748f711e7a1dbc29f925d1fb64f147838e7f23020bbc7968d3f0e2e28b49e480611d321e1476e4f07a78a2f645218aa5262a34fc6b7886d249a4f22a1fc6fd1fd94cc681a908e98ef36348644d4599fe512461c939f1282290c0b19443190e3cd49af8cfd1c6635149cc91811e062f6463b8f35289230e4626894114860b641288725085633f4329853f13ba3f6c99887a923ce35546d38da3287e4bd48768521146a3d6c6b28fa098ef31dc00587a916423f3c8a48f0720de3464055925d277a341c74d8c4d14863cd467e88db0e8243b47ed8a6d274233d48088fde9d373b345db8e9b19fe3134a2492e91ee23cf479a8ea9232a4d745e18e0f12b233dc02d93f69d3743b46c28e9a98ef2f6467f8c392886321c63b9443190e322479a8dcd204e3f947d48e851a0e1d046678cd126623f6a63bcecd176e505c70d8c769a8b512461c8c4d273e290c1289443190e3cd467e8e3318ba305476391871e0635148d3800b0f523f3c8a5906f1a3202ac92e82ef1c123bb48ca90ed1b3a4e0c705810f2832501a74dc509235d4ef66478c8b089e32f44584c778a12177aa0bd443204e466c6dc8dbb0af2341c2278cbd282d468e6c28bb7090a46ba998cf35189a510c67e933117b233fc6438da320524b7470d91a2a66343b453693a119ea404484782210c8e3d32988cdc52621465661c8c4d1e6a368c1b391e71fb6383452e9195206d382679a8e0919f9469e7639187187231341289443190e3cd467e8c5d1922322c8d38eed26624bc463b90ed27664e0c7ed8e0b021e501c97a898b14ba3b3a998cc4d28863cd467e9029233643b42bc93831a0e043c65e942525e931dea218c8f1916368c6e78fa91a0e333c6688c771161469ea218c8719123cd467e8dcd204e3f947d48e851c13236c3a08e089a8b3b1c8c39449187231345219443190e3cd467e86530ede14fc92e8fdb05de4ecc8768da31b9e479c82987a90a0240a47d48e1b1a0e3cb4a1e91949c1343b49d98fdaa68f40046bd83b5268e3e829d9ca6d27654e7e79a939f246a3b1c9ce92ef19fe2504a219449190e4ba47b88f3d26be33f46478c8b18760d3c5ec8e0900161ea47ac8fcf229214ec68c8e5f1a8a386c3a8845f1d524cec99b91a71fb61d049984d45869e306c60c92fb21c1382679a923525d23dc4a24834f18761c942158edf245e))) (q (q (ReplayFast.packedGroup 6 0x510670888b71b4639529cbcf551d8634d42158bc919423bd477c8f3526be2c3c984908b21de461c8c08ec716d22e3c7a690250c8e368c110908f272e3d545e493092116461c7638f4d0c8e0884847935f161e46045b49025187a368c7618d350856328477a8f411c2221bc8e990531e660ac49cf903528823d54984908b230e3b1c7a686470442423c7618d3508564d7c587918116d240946d18c3d1e6a21bc8e98f33273e40d45c58b8f16e62dc470189bd11ee3d547618d3508563b7c984908b230e3b1c7a6864704423b6451a908f1ea2328477a8f4110ae03a49af8b0f183630549298ce3139e3f9c7c98a2b27b551069de8e2d27fa3b5c8a79440a72f4bcc17a92b11b9e2f649df8c7f272e38342278a5d269a40d29cbcbc91eaa328477a8ef9277e19ec8478c3d1e82290c7618d350856479c8e987a91e66409c7d492f11a0e3b5c9cb94092019513e79a8cfd1c66461c781908b0bba4c22745cd871dad4d9e569931a9d0728d42f39016a72f383429092e72069510e450944997ba47829cfcc91191603fc1188ecea83b507476b51219922322c1188fdd22423b3a9bdc335217d368629d907ca5fb390c7674f3597923cd497e8fdb1b424dec9cf8cff188e51249748f711e7a510c9af8b0f19fa4e5c9ab93cd2852058c8c18ea11d063b329cbd39f28921bbc9bd9443190e4e5c61d906e9d431bbc6438dcd0e82395c71d906ca72f4e7c79a8ec719fa311c93b8da1230e43b46a48b6116da2efc97e8fdb17b24deca24944318ba323464f8c8b1936004c0f98f132286393472b8dcd1ba23bb48348b9b176e40cc7059397141647ec89752fda8864e7c67f8f3525fa4f3467e8da1188e4d7c587942923064ba47b88f3d26ae058c8d18ecd1b9a4deca248c870dde395c0058fcf187641ba97eccfd1b423b1c8c390ed102a2f649bd939f288651246438c5d032a1bbc61d906f03e6393472b919b1b9a386c77691a31efa4bb26d0d37b273e510ca248c3b268f321c37790031c7641ba9c1ce4d23353c1e6d88ceea6f7512479a937b0a7e3f6a754cdcf20063e347c1537b9c064e7c623944925d23dc479e8f3526be2c3c67e937b273a4d5c09980e9069e4bbc754876f24ba4cac8c18b6f1e0d4cae5368d1e9d533cd49bd939d28924ba47b88f3d26ae25041a792ef01d204cc9cf93cd17b2380c67f8c4718a6510c6438c3b0dde400c00587a91f9e390c83588db1d52347c766935d26562edc9c1537b9c064e7c6238cfd1d8e483c8c3927716c24dec8768d49268e2a9453690f7218213aca228e52a68f33f4763918726f643b4a248ca1069e4d1c6d092eea68f4e7ca21819519fa311c76392771a922dac5b68c531e6a483c67a9011211e08843238b611bfa51246438c5d1d7a327c6488c8b193609440b193a5217e468c97a8e0d1dda373472b800b0f522c8479791531c863c947678e0b20024d1c6f58e9d05364b5c82d81611ec54dee67e939f188e3b1c93b8b6116da2dac5ec8e0318a6510ca248c8725d23dc479e8f3518ba3244645937b154a30ec3b78653032a1bbc801925d00161ea47e78e4320d6236c8788eed048612145db89cf2706162c97e92f51b4a3a84a1e90151d9e35d4712935d1f62382c86b925725ef45bc82b52fd96c228d42f3941b06fe33929c1c163262a358c8d7537b99fa4e7c6238ec724ee510ca248c8718ba328461d834f0dde400c977800b0f523bd47e78e4320d6236c7768bb726f5465646d918ea6673d648ed53b397ba49529bdd39f18a63cd47a08163274a440c9bd92f4a73f3cd49cf93b3246a3b1c9ce93330cf64bba8e5ced11f054cce9748f711e7a4ecc91a8ec726ae058c79a8cff273e380ca219449190e4d7c67e881512fe3f6c92e9417266e4ccc79a939f12fe497440a8fdb1c06510ca248c870e82472c0058fcf2329472e79a939f276648d476392e91ee220547ed94432892321c6e68e030e824c6c4bb897f24ba505c79e9357204e3f947d48e1b0ad64cec8e580ab27054cce7418ecca7073f3c8364e83976e14247f5541786ce22dc7d384a91c924656055906ca7674e7c33d944918724e7c7019443190e4ba47b88f3d1e6a33f47198ca1191e322c9d9944918724e7c7019443190e3cd48ca8ec7273a4bbc9e8897f24ba505c0058fcf015641ba8cac16304a2512461c939f1c06510c6438f3519fa38cc62e8c8d1916461c7819399102a3f6c8ca90ed1d06002c7e78efb1a321d0477693831c1640cc7098bb71fd53a0e79a8fdb27320944a249443190e31747418e0b27063bb46e69333204d3a0ea219449190e3cd47ed939902c630e462e8c151d061d0497e8eeca767162c7a093571dea3b1c97791871e064f449d992eb21da25fc97b925d204e002c7ac886f229214ec9b35377989a2de49bb53b39e6a20547ed51959872510c6438da31b9e0d9c9758d1927a24bc459481f323ce39348b09194a5d7321c81483671ccd4e7ea219449190e4ba47b88f3d1e6a33f47198c5d273e162c90593571d8e461c91a8f0318724bac9d992eb28924ba47b88f3d273e4d5c7638cfd1c663c0c8c3920b1e6a3a2c975944925d23dc479e939f26ae3b1c91a8cfd1c663c0c29f8da3289230e479a8fdb289e1ea432991e69d1743b47458a6d27713a2e29f8fdaa7674ecc8768e8b17b244ac00587a91f9e390c68c87411dda) (ReplayFast.packedGroup 6 0x52266948cef0182473aa43cd411d571084755548584d2373468d54818cfa36ac61d8c810a7e19347318b29002607cc72e8e6b1d4a36d4a059480a9072f3c8d75481835600b4651547fa24e282c7d0547d9b0a2f348d7547b9af616c483a5479987a369c52e91e6a8ef258c2d892d99b024b648d454759e42227c67b547382c646baa38cdeb20e951aea35906aa8df30ec1a78d18a8db30eca32946b9f9e373ca34c00b1fc9519e71280291f61519629f8d18a86750cc00554638bda30b479054619e725066a0c90eaa8bf388c6168f2aa8bb307c822545b96d23ce469e4b4182620a4c5a054598e7a4f72a2bcc7f1b9e0a3439e8fe51f1a39f2a2acc3d1b4631fc6e78c891b5619f49fb87b91cba3cbca0591e71642113c7d490aaa3d3356c8f44fd582620a4c88a5247a48e2d1aa29ce89168d509e7199419a48e4612704cc7d234f275c33e8e70a7ef275c7384d3d9d123e3a9d5ce791a213a6e6a99133877a42caa05ccb91966438a895cad324314ee65769088a81336941188fdca7b7069c7a253dd871e33ba7f3c7511ec54fce89a85409f0f275c7c34f0d9d663c329cfc163216646bc6fc8e131a4d4f0e4eb8c7d0aa619f49e18e22a7df354c9f75439a08e0cc48244e8184be3a0275dcf4105b22f8c7ad8d931dad512e18f9114a0472f845f290cea727069c71453ef877a351c35d8d991eb5503e3778c3b19020d3c8378e490a76503c9f79040968f461468551b99ba646e290bd1a90f7e46aa7b3c7f31902374c68d4b65990235cc6bf8e6b1dd9498e9318e8c9ff31fcc7fc8d3b20d54d7e79c8fff273638cc73c8ebd23094e6e9318ceca57f3a2491c523f9e7239e2910d221161e2dd45b7923ea2433694890544f9b4630f443793d127b14e5e22791e6a5d33cd49748f71272e37b4a278ec717923cf49ab87e3257e31345be8c3d27364e5ca278ec717923d547a686470442423c7618d3508563b7c6508ef525d23dc479e93570fc637b479a935f187a2d947638f551e6a258c5c4810525623d9c9794b65a302422c98489db0ca22d6c97992b127c621bc7b38b65177a067490b8ea31db22d445a389bd04864b849839392a73733fc9cd939d26ee408c98489db0ca22d6c977933f10de4f445de819d1d4631fc72093e90562512c79a8b5b1d8e4ba47b88bc91e7a4d5c3f18bbd033a3a8c328933f273a276c97780e902c6468c09993031d9a090c6e68b4b1d76010c697544b9fb626f4970907d277a108468392f5133e4c1ca25925ca57f3cd49af8cfd257e3cd49af8b0f16d21774a1c52bfa302422c73f92538da24c227b3cca11d8e2f2477a93e310de30f47a686470442423c7618d3508563b7c9748f711e7a4d5c1288f671bda26f49708e0b0842149481a8ed71a9a362482c4f679db2205490bcec717923d343238221211e3b0c69a842b19fe4ba47b88f3d26ae03a40b18ded182a37f48d18ecd1b9a320c813800b0f523cbc8a591e71b3e369c8c790351c264fee43f93faa72f3cd49af8cfd1c664e5c99a9309242e4e5c99a93091e6a4d7c67e8e331ece4e5c99a930916b64ba47b89253266a4c2479a84d7267e2da45ba8b5b19fa323c6458c15189a4e6461e886f27a23b1c8c390ed1b9e368c95f91e70562140454d818f0f524e7c81392f5175e31d464188b11c0626f447b8fdb201249747488a352466019c705837922d64fca929d2351d8e2f2479e9357177a06743f18e909ecf460478190ed1d8e2f640ce8f6725d23dc45e48f3d26ae03a43f1819d177a2d6c6269377204630f44378da323a63ccc9cf92f528823f6c51a81331d46494c7c98b4b04853d9e73f8b6b16da2e0c229933f1b9e3aec7ed88b7137a373c76392e91ee22f2479e935712822ef463f8fa51ece386c22f87510bbe264499d4f679b9e306c60c90270f523d6429d92fb21c1485e90b8b5b1e6a328443a92ef1dea3d043f18bbd033a3a4290bd1811e0643b4763939d25de0e142ae87f7267e39fc6268c3d1b4633fc5ec8bbd18fe40bc8f3844f14ba341c97a8b5b1e6a0e142ae933f17b231fc5de8ec725d23dc45e48f3d26ae03a43f18ea31bca485c0998e82a42f3f6c6e78fa9164234e489e800b22a233fc76392e91ee22f2479e93571282058c2bc92171d9a14248d791c309b634c46f78e151ecd338e0079252a42f373c9af8cfd182a2b4c90b502f8f521ee46e78ec725d23dc45e48f3d26ae25048148e1b0bbe384c09985091fb63b34569918e9d773b1c9748f7117923cf49ab89410fc606745de8bd916b6323464781331d464b8c26d85df1bca090c70a8e1b1336497463f88f71d7551064378c3d1b4647444de88b7288240bca0353979e6a4d7c67e8e3319423d545e48ec31dea3be469a8f4119fe10ac4a08edf272e338c9cb8ca11eaa3bd47618bc91e6a4d7c67e8e33183630645ec819d1fce4e5c7aa8ca1033a2ef45ad8ef51e821f8c7484fe7a3023c0c8768ec71fce3d545e48ec71e9a191c1108bbd19423bd477c8c3d10de368c8f387a906824f7470d92a1256231fc81453dd9eaa3b0c69a842b1dbe328477a8f411282323464593dd0bbe3b6470989bd116e40ca7f3ce7f213a114c72692b127c631fc8144ce3a5e60e142ae887523023c0c8768ec71e9a4ac43238dcf04422f645de93bf27ba177c63f8ed91c2614244c88ecd1dae2e2e569871b26b5)) (q (ReplayFast.packedGroup 6 0x350470182990246297494e8d43251205ec1728f2b20a612a2867d39b0fe6223c96f8a5d19c6350296ed3ab1b5619f4a2a8f3b1fde1ee472e8d8b281643a465e844f21464b745ce939b177243242f08e90a9db353c5af8ff31d8633d4808908f19c642cc9718879253a350c85f817b08a652cc7f754efa0ba2e548d44be19e7a106a7afcf391af235fc7588fef0ce23d7a7dacc251cf950be52e942ea9e729740a7942e9f131cf473e4e279c4e2fa47c454e99fe63b0c67a9011211e3a3c71894e9198a3ce47ff8e791d7a461471990eb24c63b8c67d8b5f1a963bd47a0938d253a53cc623846d168e53d49cd8c811876193429f8e630f6207cc7e78ec51c9a3ed4640806908da298c7f78fd919ae33549c2909e9f6b42fc43c90b2a70b30ac53554f384a240448478e311d1e461471992631dc6352c67d8f391ffe516c7c78d0b187a53cc9d58c7d0cfa15649c2939b111e14fc7318e3d1652004c6b98dcd1b8e3c4c7f78eb11f16258c2d88e0b1f6953a67f98ec319ea40448478e8f1c623ce47ff8e791d7a461471990eb24c63b8c67d94e917c2311c5a394ef271a53d494e934b27352f867f98ec319ea40448478e311d1e3ce473c8ebd230a38cc9318cfb1dc63ffca2d8f8f1a1653bc562938d253a53cc9d58c7d0cfa4e149cd888f1c7a37346e38fef1d62258c1098bbb260953a67f98ec319ea40448478e311d1e3ce473c8ebd230a38cc9318ee31a96355c67d841b29d232e465a8cb31e7a2f845f28be91c4e4e3494e94ed188e11b45a38bbf219e36046c28fef1a2231fc9ee867d22ba116a9a5c46d0c9a320429f8c3b1cc607cc7268b290f6240448478f391cf23af46238b471a962d7c67190b31a8237e443c934b14c63fbc6448e571b6e36e46dd940b1d821b3488e4ec19652390c3d8910f20aa3b0482654f59a962d7c36890b310f242fa9c2c559271a09443f18d4b16be1774859947b1bf22c6c75893851a46371c705850f23263dbc9448ea70b0212a479554f38fc630f4808908f1c623a3c9318ee31a962d7c67d8f391ffe338c8598d4114ba369ca78939b1902223c32692dea9e32ed494c54ef9ef22fd4713515d9d8a0f12a76d011211e38c474791851c66498c67d8f3928b63e3c6858dd9187a53b461e81630fc640448478e311d1e498c7718d4b16be355c67d8f391ffe36148678ce321662e8c6c58d41253246b47f78a5d1b4e4e6c6f78c7f23aa223c8ae845aa9db4eac6d58c7d0cfa156487187b90ad2230c9ee91931002371c8cc54eb990a37347d454e98f323bd2a73cdcd1d293d1ea3c8f4696b323eca728f0526422d6493854e590ea1fdc93854e386ce320474f946ca777368c9dd54e1985a40e2a6fd1370149537613682f52529536e26b84532529536643a87f721f5535e0058fb320f1516663f8e2f1d7a3a7474f931128ae2c846d88f2528b153566b390f4a9a721d43fb9294a9133a7474f91091f0a52227f3cfe725f55346082808b24e1533e8c08a631cfd533665e90e2a59f21fc9674d2b90fe34aaa65cd8929933e845279074a98f31fc6e78e9d1d3e4c445908d391e4a41146d89458a98b331c6618f792987404c7ab8cc91dee2f2479e4f4397e23d0c759549d9aa65272a60c8ef208552fe77694bd9ba631f433e919327863cbc91788ef246552ee78a904aa973382c808842b0726179c8be9035159e369482154b7987a21bca1754b58cfa464aa59c55320063e34711542f9b4650bc8e954b19f0e515491754af8e4a10ac76f94ad19ea315462b8ee324c645fc7728646a4c7498c59f8e8ca95b48247638f4d1dca191a8bfce33294e2dbc5b48f4d19ea3b1c6298f029e1b3c747864f438b162fbc5f58f43197e45faa42cc81290952ae61d834f210a503483754a7a94e33d45ba8f4d29533b1c90654a7989a3b2493b54a598760d3ca4f87b120dd5286a5192b318a2313ca5054a398963124a50d26319f54f7633e948c9f1715647c58f4924614db66a58fe526da1ea4a4e8e05a8f240d278dcdcd18fe3144627819524c63f9467d800b0cfa3cbca46549d877a34ac82fd13900f540f6847901108563b7c76c903d08563b7c76c908f2022382c82f917d293a08243d4919b08be15ac78d503da0b22c7c8be856d20bf087c308905ea41b4834719505f989e527c82f84331496201481f903d0bb23812902cbc11dbe48bc6249479240a40d45ab887f27dd526e2368c7f1fca2c84792800b22a20edc3d492391d7a423c808901321263d5ca4f917d293a41646f58b1f1d3a526c9ee8cbd0ad613446d991eca93f087c3089118a93b382c72190dd211e4044215917d1e2a240c81a85d91da9526e2368405071e44647b0851721d1526661e8c7f1fca2c8479287a924723af45f88c89202642448498f5710de26f48f38dbf1b62502c8bd8eb32932382c2b6905922fa37ac58f93dd1d394db661e9011202629b443f8f57206a21bc7cc8da726d9507ea0f8f98a93330f45f78beb10de3e94986845f1e39525e95f8cf51d1238baa4acb211fc938f661d853f0e8238f47314d7b9af60ed483a548d9b9a5232a25caf72895524e61d853f0c9a227c83790959c7e3caa713cf410b16106c77a8e27212a33046628bed1e393e262c58f88a92321bc9f8548da91a4862a47d193291b0cb48c653f19a323efc9f88b28a91714fc6e687411f7d) (ReplayFast.packedGroup 6 0x1582a3ecbb516be355c59b87630faa2bac8fa83d321ea359c5ee912eaa53527481a55259b764132a17d035135650baa95c72508563b7c77286471e9a424c91c8bc717822dd45e28b8116be352ca958c3d1a962cdc84790110e4a10ac76f8ee50c8e45fca518dd9292e404ca9295291a962d7c8089013176a46fc4ed8f5707a626f45da8d851a96355c59b90f522e2351c0ae91df28fa1aec8d790cd1c2635a4841903505ca10847a355299dda54a463e8dab1a964f743dc83c5281644745de91bf13b6549c7ab552b9db20a642db917115b22f742b055299f6e19445dc91bf96be2cd482e8f0502462c6c8df91012169549e6418dcd198215ac7d6800b204d54966a58b5f15d60f4c87a5523937a22dc81f5521899e281c81b551f916e40fa7c0d08f206a3b7c7c08ed89f8317746c58bb91d2241742f08b952a0a3f02a0cce311d1e53f49318ee3166e4e6ca0c94fd1c623a3c9318ee31e724afc67d8d092a264a74a8f924728aa4eac5da9521176a16dc5af87d515d6449c87a8d630dfa46baa90d2dd1f1e39e475e551faa1a3fbaa8ecbb516be355c59b87d515d60f4c87a8d6723f62f74897551b89523c847a49519805a429aa8bc9fd1ddd3eb67978fad1d2a00b48ac55159fca002c5908f2f1f5a3a540169146a0c731f48c9550daa1a2ee46c5829916be355c59b8f050faa47ec5ec912ea87f16dc5af8bdd287d544e7188e8f29fa498c7718f39248e342495f8cf516be544c6dd8dcf1fde50546a0800f1aa642d495f8b39166e418c26b9106aa2738c474794fd24c633ec7718f391a12540c7f7950d20c5505661e8da314ba505473b50639772362c5af8d57166e418c6c58b5f1aae2cdc3b18aeb23ea2f647e650639e0a417458d85e12a0a54448d48d631a2b345485b5511972a34f2a82c157069647d45d65503a48e05ec6fe92bf19ea540ca828b5f1aa6351c35d950f0e9e2bac0ae90b5248e05ec6fe8da3257e37b459c8b3728aa515c9d58eb1176a35e48d7951103fe27f46cc832120c554467489106aa0b30f4a82550f96be003c6a990f4aa1b135c7c78e791d79542e3dc94cd215d542645b94b6aa0f135c8d455059a82350ca1755039b9e30f42db800f253a35046a1817b285d53f679c9426a8332cdc79c941929ee4e6c79c94fd1cf23af2a80cb5f1aae2cdc17c92990faa47ec89754ff8b6e351aa7ecf3921fa38c474794f724c633ec95f8d091f1e2d1c9d585dd0cfa31f4a7e8dab187a376467a8d4b16be2bac03390f522ce37e42db800f28f64a746a08eb10ab229746d38dc723261ee486e8e43281643a46f18f3aa9fb2ef496c50af8f723974a0590aea5b331f433e85dd1a963ce45af8d5725ba4c8482e9299253a17846f28b95172242dc6a392d90d0a3fbca3d907527ba3ac46af83c5051a44bc76294fb973a09da79dd04d20aa199478a50fd9a7a53e65da8d851a962d7c2ee94f90bba2ed46c28d4b166a1d8c3ea806721fa449c8b38f3b235953e682e94f11722351c34290749e7751ec8cf54f79e72509a811c2f921e953b62a98c8100d211b46e98f670cfa39ac63683c51d8a446466e865ca4931f8c5b090bf12563c1296ecb5b05323a42a74cff31d8633d4808908f1d1e38c4a7492dd1e723ffc73c8ebd230a38cc9318ee319f6355c5af8e272492311c2a98b47177e353ca76939b18761fcc2788c811ece01a48358d1128d61ec47f78ec522322ecc6bf8cdd2046024c6828b9d17be4322a76cff31d8633d4808908f1d7a311c5a38e3119f653b477152499fe63b0c67a9011211e38c47478f391cf23af48c28e3324c633ec7ff94e928b6342c61e9249275653dc7f98ec319ea404484792dd1e7249249d58e791d7a4614a2d8d0b1f1e389c56287e31c623a3c71992631dc62d7c67d94e918fa19f4a2a8f3b1fde0f1426b8bb91d8a4a247b78293125a29ac6fa8765235235dc75854f79ece4e6a944c1230a1e3bba924cff31d8633d4808908f25ba3ce473c8ebd230a516c6858c3d29d2368c71382d91c623a3c71992631dc62d7c6ab8cfb1ffe492473c8ebd1f1e389c3f18ff31d8633d4808908f1c623a3c8c28e3324c63b8c5af8bb5033a3a42924d39b0fe62f847f78d8b1766320444792df1c1a29746a0800f1aa62f8c6828bdf1b2e492486491fb03ad2f866d18c87219e3d7a7c4cdc91f113d7e6e78fa8a19f30f400587a91f9e479c3298d18a5bb389ca748ff31d8633d4808908f1d1e38c479c8fff1cf23af48c28e3324c63b8c67d92dd188e2d1ca76939b1876433c7f98ec319ea40448478f391cf232043f98c3b08da41ac0f98e4d20063fbc7fc8ebd188e2d1c6a78bbf1aae389c7af902317662f849448da519c63502944ce0b16521fcc61d8d4f177e2d7c6ab8e2705b248746da8db71b76375c9448b5f05f242ca944d0c9173a438c3a28051197a3b0499d8d411b2620ec0078f5aa19f3d9c68852dd9fe63b0c67a9011211e3ce473c8e311d1e3af48c28e3324c63b8c5af8fff1c4e2b143f18f8f25ba2ebc6408c7f18fa4e6c7f793ab09ae35fca7752dd9fe63b0c67a9011211e3ce473c8ebd230a516c6858c3d29d2368c6ec8f8f1c623a3c71992631dc62d7c6ab8cfb1ffe389c3f192dd187a368c7f98ec319ea40448478e311d1e498c67d8ee31c4e433c61e8da316be389c3f18ff31d8633d45da8ce31d22)))) (q (q (ReplayFast.packedGroup 6 0x320491c8c3b211e2d7c76f94851dda55842278c3b0c9a519496f81f31b72369c7269027206a386c330950f1e8629945ec8bb70cf64f5aab0ced90b6e11cc89c87c324754e867db8d8102fe4e84ab08ed929fe29b4aa9556ba1d61fcc6d192deaacb5064aa1908f202230ec59b872508563b7c772864722fe557467a8c93192a38bc7a68c81111e55943f98f6720d63bb4724853b2ad6558c1a7903f20fa4a741188e1b206a543c5329568aad7506459b9543211e4044392842b1dbe3b94323917f2aba33d47178bc91e9a223c61d8c812aca1fcc83581f31c9a004c72e8f671dda31346858ec71e063324809909122f63acc6619497298a55ac76394dd16c955ae7db8dcf2052516470d8d792a724a742399566aad32f6440a92ecaacf2f645db848525da3df48d75539911e30ec64087f320d607cc8b080131e2634e47248cc9198614fc69095558e362f2c71190a7185a1a247905565a8322cdcaa1908f20221c942158edf1dca191c8bf955d19ea38bc7a6888f190231346858ec71e06330c64a8c93187649a4ab2901119ea1c942158edf1dca2f24a4b81052aaa04143238cc92022404c848917b1d66330ca9c864d187604146a58e2f1d7a50cc74e955728f554e67db8d81177654e2aaad55525395596a62834f20de07cc72491610a7640fc83e8e0b144a3ca46a594851dda3614aab8fc2aac71fcc45b80e5207e5034a98531f9b82476a5b2cc8116ca54e45d98eed1ba639aaa9cd539263e3c72aaacd4b0b6e2d7c85a8a6d08e65114aaa55619e1a223c6408c3b0c9a398c3d88b292abf36046a5955720ea37aca258bcb24615576392842b1dbe528c9178cf518aa315caadd26319f552e679894b8aab3398ca8cc0131c92397475281ab2a3153fe6a58b5f29fd546e7058afd2a36227c8be55579a962d7c34283d31a8d55566a58d470d0a0c2c8008b931e593c365f88bef17d6424464e8cc11e194e866a58b5f1c0614fc76c85b714da44e405293a0aaa71a147d0555196be2ec41e9954f8a123fb2aa1d4191c623a3ca7e926319f6550c3f98c3b1e7234249238da31902223c96f906b089e1ec40098ec5221634e47c4954b23324474aa6ccb9196a024aaa5cec51b9e39f4615911d2a9332e465a845aaa875184a0c8e311d1e53f49318cfb1e723424aa18c3b290a4eac6408bb72a7d550e7f794191c623a3ca7e926319f63ce44478c81248e376461d8d092a864eac134953d1a3641ac6dc87b125be113c88e5547911e320461d8dab04d219f413b85691d8a438c3d889dd1cc555166c08bb32359550e5d9953eaa8337048f3553fa48e4afc73c8ebd1f1e51d4a1f929caa7b32d465c8dab0cfa502c2b4845aaa73362c5af8d57166e54e298fcd8b16be355c59b8d1d0d920e5c89495050dd2178498f553997be17a4a9c553b96be355c59b8f6b17e6434485a91fd05f22eb2a9cd505236554de9458f56a92b0e5c2f48f1ca52f368ca95886f252d54566e69514aa4739740099535911e398aa99cc9d1db554c6447906caa5f067c6e3948ea8eb19346c28c391a9633d429f94651652004ca3c8f131a82543c0ae8821235e3f0c7098e0b120651d2a19cc87111e50cc9885419a83254bca0c8b6d0e4a10ac76f8ee50c8e54c4847901122fe4e6ca998d4f1aae2d845b68bbf2a6a16dc8b890b723be2f645de912eaa6b2dbc847901119ea332462b8c5516d21c942158edf1dca191c8bf926319f63d347638c97192a324ca4b8f8f1a9e2d845be8ed902f654d4a6d87f71f6e53146e78c7f28b222dc4de9523292a18c429d815d1df63eb47688bbd1dda54ac6bc8c2d235e384c7905535977a392aa99c6471e9a45fc7638b6d27362df493486d1177a392aa98d45b283154bea2d908f295e4042a4ad50f292a40d48e5d1cb0a015256a8790f5206a37e44d58eceaa3b45c4033552d8262406aa95c17b116e388a7e0cc2b184a09da725cd4f16c2392c7828aeb21ea21e487b4e4b9a9e2d840ff8b1b1c955066a0c908f202252bca0c908f2022525c392842b1dbe2cdc772864722fe4e6c7e08b8116ea48e491790931e9a3764a518ec71e0654ac8758da3187a54b476f922f187a191c7a6923916ea3b1c78190eb1b4637645e38bc1170205eca938eed1b5619f463e8e710f7242bc22791e6aa5b3b64a968bb5287d54b67768dab13ae19f463e8e710f7242bc22791e69f83506484790110e4a10ac76f8ee50c8e33d46268d0b1e9a3b1c7818fc1211e404467a8c570e4a10ac76f8ee50c8e45fc62a926319f62cdc9cd952d211e40443238f4d1c5e325c649872508562bac033951d2a1e45ac77690351ba6275c33e8c7d27ee1ee47978e4311de3e042db949513fa52e40999016a92b5024a62552d96be06745de8e909f83423c8088cf5189a342c3238f4d1d8e3c0c62b917f18aa498c67d8e2f1d7a2cdc9cd8b5f1aae525c93485dd29f23bb47e08d4b16be2bac1e990f49f833f047db952d18fa352c5af8dcd27ba3974a4a8e9f28f61a141e98d46aa5b3a4c94e542f8faa2f64897552782f630f46d18b5f2022404c5da947d07a6549c0bd8c3d2022404c6e795091eae27f47a3942eaa4f3edca938e0313fa048c2f08f571ea222dc437813123ce0d047908e131fd9549e5da83d32022404c5af8f051e8e157481a8f57282a36eca844f4796be354c8b88ad917ba) (q (ReplayFast.packedGroup 6 0x3d34640888f1ece41ac776801303e634e47268e7129e22cdcaa1872508563b7c772864722fe5574a9e939b0fe6546ca4b8f3928be38bc7a6888f1876320483581f31c9a004c7898d391652390c3d88e4f1c923d9c7768ec71d7a33246618c99192e32546498c4d211e25046fe853f2ac653847c095552a723d448148fb7176635fc9cb94dd29864cec5ec897f02264f5a9cbcac5274a46a49cb93a09ce33b642db92e31ade35546ae8d631f123a74a1f8ba717663edc6e78fe51cfa37d46f58ecb0cee47829cbd1111d8a37d41098e9d0e7a0e3ca258eb514d5517e61d8b3722fe55743f9908f16be0b64392842b1dbe33d45e28bc1245e368c640888f20d64b7c009865306d6297469c8f13206a003c6a98fa325c6382ca2f8ed8aa7b53c4aa194971e72423c59b872508563b7c772864722fe55745af951b0fc654f44eb8dd3272e3134661867d18fa39c47538e5d1e5e2a9c59088ef27e2546c392842b1dbe3b943239543292e3ce4a78953d166e45fcaae939713ae325c6498dd319c6472a9f8ced925c6338c6aa8d4f206a3f749d0814f04624b745dc8fb71a42409aa70c1310526160483c539793ae36ac392842b1dbe33d49178dd91b4630f433e8c7d272e39c2a9ecb3722fe55745af81630fc61c942158edf2a7a423c25f842b1dbe48bc6719035282a344c76c553d99ea31346498c971c5e3d347768bb519c654f484790351bfa05ec17289ab1f02472c4c585011ae63bec76891af1c46384ca70553d9db24b8c96e8d4f27415056a3c818f02f650546dd8f82a9e32cdcaa1872508563b7c772864722fe5574a4b8f392a3653c461d8ed5190a09a4a9e8c4d19923d347639269111e19f49c6906b2a323b62a9ecb3722fe557476a8269190a30ec392842b1dbe33d4917922d1bb24e3476c888f0cfa14fca32953d27e21ec4227911c9dab30ec59b917f2aba2d7c128872508563b7c76a8c3b211e3b7c917922d271a3b64640864d28ca338c7028b289dab33d46268c93192e32646648e2f1e9a3b1c77692691902223c6c28d4b271a338c8598ed91bf2193429f94650f622ca472d8e4311623b5465d8e0b246241646f5944aaab314fcaac54f1966e191c8bf955d292e2d7c12887e30e4a10ac76f939b295633d46268e2f1d7a3d3476392691a964e34a7a8ed921664e8494c85dd29e251ec5dc8eed1d3a3edc2ac9212a9573b7c91694c59a962d7c1e990b2a8b32c1450890e6a743342c7648f02a39737f4847903523963e02759ce4b2529552e2808ed12085540e5e08bc51c1626ac7d19034a833187c6f0904aaa874044847945b1e7238c474794f724c633ec9238d092a8651846d1941918721fcc640888f20d64b7c3d880131f9e113c762910b1a723e24a818da32a95540e8cc954d21555066808908f28b63ce4923954328c2368c6ec8e311d1e53dc9318cfb1a122cdca8d939b187a506492392bf2022423c6848dcf28aa4eac5da9503287e4a72a0ccfef28324eac6d58c7d0cfa4fdc9cbc7b9272e42baa0ccb5f17722b143f1941909ae3e3c73c8ebcaad70a6478254199afe4174a8891a8aa874044847945b1e724afc7188e8f29ee498c67d9247166e546c9c6929d2a864e6c61c864d0a7e32044478e63165251e46718d409a2b36046a5825117664a04705939eaa87352c808908f1c623a3ca2d94f724c633ec79c924716be1f8c9838d41216643f458d947927561ee463e93dd1fde19445dc8f04aa37546c392842b1dbe2cdc77286472a8634545e49419187655ac3f9954316d23e3c75e8b6f200e4244392842b1dbe3b943238d4f16be516c7a68e79211e4044640888f1ece33d48358eed192632546618cc91c9245ec29d8eb327421fcc61d8c81111e41ac0098d3916de404467a8c9519261c942158edf1dca191c5af8dcf28b235e4a629563281252ac94e90351c1620ec9f754c599021fcc61d888f20d607cc72690291c362dbc8088cf5298a54e494e84732acd4e867db93a11e9a3b1c5b48f8f16fa2a94a6e949526aa4d129d0d4c5069e558c81f929d1c1608c481a883b27dd3456a2d908f202245fcaae551ba95e40448478e311d1e53f4aa8d2631dc54d166f88d7f268955aeaa18b6f0e4a10ac76f8ee50c8e2df45b48f8f1a9e2efca0c956b19ea516c7a68c93192a32646618ec724d230ec640888f2aa21c942158edf1dca191c7a6888f190230ec5b78cf51992353c5df8b5f1aae2cdc0458aa5218a43dc860920129fe13ac76c864d0a7e398c7248bd90cf651145d68e53176e546c7765551a98a0d3c83781f31c92458429d92fb207e2894794888f069e320461d906f1652396c5af8d57166e52147768bd9176e55444588df91a2955aeaa19011211e516a78ecd4f177e2d7c6ab8b370b6e43c48b88a6723be4332ab2ce3b1fc9484664082690cfa373490855438e4a10ac76f8ee50c8e2cdca0c9543211e4044809917f2122525caae8bc9187655945ba8beb17de48bc7868f4d22f63b1c7598f031902223c78e844f2ad62fbc5f5908f2022404c786909122f63acc78e844f197a223c6408dd9247230ec5af8d571a964e841a7906f1652004c724947923ce397481a8db91b7e37040078e6b21c6476c7768b9d0ad63edc8b88d8b17662f6486653a19a962fbc5f5908f2022404c786909122f63acc78e90931dbe3d5c9d08d4b111e) (ReplayFast.packedGroup 6 0x2dbc5e28b5f16fe53c4a8d872508563b7c772864726be423c808917f166e417c9cd8c51189e498c67d846d1902193461d853f1cc6004c78987b11652314c67a8f4d2472525c80994e91eae52046a581f31c9a1ec47628c8108da48e4808901321222d7c62981952422395caa68eed1b7236ec6b98dd122f642dc0f98df9001e40d476086cd199542de85990b71e86449c19091aea9033edca40817f16be3454786955ea90352047764f579a9611b4640864d187614fc73180131e262ca472187b1221e1c942158edf1dca314c847901119ea525c8098b5f1aae2cdc7ab8d4b08da32043268c3b0a7e398c0f98e4d00263c4c5948e430f62443c392842b1dbe3b943238c53211e404467a90131cae35ccaab95551d5652c45f84f579f6e362caaa8eab206a003c8b890b723be2f7489754f1a47a3fe470589ab206a003ca784f1b9db23c6c2db8b5f1a9644e43e18d129e3748f47b3943f1dd952c66719034a0bf546c392842b1dbe3b943238c5326be423c8088cf51e9a3b1c6288c4f22fe498c67d9239178e2f045b7949716be2cdc5bf905f174e2ed45dc8eed1f6e52c491e8d4b1e363d5c76c505faa36314c9af908f202233d491c872508563b7c77286471e9a53a46288c4f22fe498c67d8ec7292e417c7db8f1d1dda2dbc5bf94c5247a154c811951b18a64d7c847901119ea404ca74872508563b7c772864722fe48e47a68c51189e498c67d8ec7292e417c7db8f1d1dda31f433e846d16fe2dbca62923d27ee0f1479788ef0aa6275c6e98d8b16be355c59b944b1eea3b6c81e876323ea50ba811ced9204635549464f57853216dc89c87c30ac1408e2db829908da154c33e89d718fa4fdc1e291151bf62d7c89c84271c42382c9e154c59b162d7c6ab8b371a9653143b187d515d647d4811912e9e3b2fbc7148b6f211e2d7c5bf842b1dbe51f4a62923d1e8e354c81a903d1e3a154c2368bc717824044809945f02f62faca9b8f571c4a378c3668e7722f2512c2004f1da87e3b6281ec9fd0aba3c127a3d47d178e2f04847901120262dfc76f91bf0aba5554a2f943f1db1517e2a9817b2a56517c477818f1ea23bec86e8e4302463aac81a800f1e8d53166a58651237d417e6288c4f24c633ec392842b1dbe3b943238c53211e404467a8f4d1d8e48e45e08b6f178a2dfc82f8c51189e498c67d872508563b7c772864718a6423c8088cf51e9a48e45af8d4b29363bb4a628b371e35531676c85b722721f0c689505fa47a3e1c77694b3287e3b62a59d003164234e46e7855316be05ec75494b31cfa40d47058d55001e417aa4dcd4b18a6423c8088cf520262dfc392842b1dbe51f4aab91bf13b65554a4d8d851a96314c847901119ea1c942158edf1dca191ca628bf0a93750fc76c4bf1937a37f463f819508da48e475e8bf117de2fac629949b1ba2371481e8e9caaab2d7caaa920b07a642caa78cd5320bf417c7d1535faa36313c6288f3929ee498c67d935f29e23c7473c9211176e344278ecbbb1fdd53c69af951b29ee3ce461d94f11cf23af46288c4f24c633eca4b901116fe3c749af951b29ee3ce46408c3b29e239e475e918518a2313c9318cfb09e24afca4b94e90c9a14fc73187b1002607cc7628e5d22ca3144627926319f613c4640864d187614fc73181f31c9a004c7898b291c861ec48878ec51cf2353c5df92bf200e525c5af8b3718a6065478d94332006395caa68d111d6243ac6b994932696521c75594a51a8e350467b868512064f5a9a5c4f11902193461d853f1cc607cc7268e571ba235cc6db8c8916522d7c6ab8c532a6e43a49a58cbd0b16438c7d88b9d17b202eca6190cca2cb3fbc8b284f11902193461d853f1cc6004c7898d391652390c3d88dfd200e2d7c5bf8d7f26aa154c7fc8d432a56512c76d826d283614e467c5355a21e353c8038b5f21d64a8c9aa91b7290e3aac8b88d411076431a8dbcd7f236e555ca38944aa36f45e47ab51659a2219f47529549035600b46514f1d9e463c74908943f1a213c767f7943f1a223d9c9518f1ca6ab35fc6a78b5f166a2a949cb935522ca459c80c90752992551452d91b6a7af2c7c82c54939a9e2d7c9cb808b22ce45c47d094c91bf2382ca498cf6a98740648d75355a6aa46a2a99cb5f04da2a948785537aa6654da69dc0e52a5634eca985211832a48429cbc08b154a431aaaad5331dee3d5aa78d51b1e72311c5a38e791d79521e2db800f290e4a72a70cd9123c94d7ea8d94f71e723144627926319f64d7ca7494e11cf253c4a9c8bb51772555468854f1aa363ce4a708e791d7a4d7c62394f1177a392aa9ccf391a9e2efca4b901116be355c59b8e4b0fee114c7f7953920062c8469c83b70aa611b495f900702f654aca2591791ead54e679185b722e2477c5ec90ccaa6f2f24a9b55559f0e3fbaa70d51b1e72311c5a38e791d79558e74491849f173bec7c54e719a9642caa2fc553028223dc0bd88b72a5604c44778ed11df614ec795836b207d54f66e68c831fca507c0058c2b1e5e4862a78d185168e1b44875551baa3653f6a579011211e38c47478ee329fa498aab5cb5f2ad555765ee90c8a8db321ca36551599065452aa1ce131a5955966438dc52aca3462a8dc72508563b7c772864716be2cdca8d87332a86525c8bf8f392aba53c4a9e939b0fe630eca2f8e2f1d7a))) (q (q (ReplayFast.packedGroup 6 0x351c0ae86bb297b46bc5e79082a9fb3fa4392842b1dbe3c6c6638cf5295a3b943238b7516de4e845bc94a71e9a3b1ca5094971e72423c5af9239273653f491694bd0c8e3d3491c8b5f178e2f0476f817b282a40d40078d5319c6351c84986bb2a4e540ca5f54bd9db252f45da943ea97b3bb44eb8c7d0cfa52f49fb8e0b0f7252747024f5f98fe3d7aa5cd4b927ed53f67f48f1b0e4a10ac76f8cc719ea52b45b78ee50c8e529c5bc939b16ea525ca7e8f1b198e3fa467a872508563b7ca568ee50c8e3d3491c8b6f294e2de49cd8b7527423b1ca5094971e72423c5af94e90af231fc9b686471e9a31fc2bc8c3d1a9637b4763908f16ea2dbc809842b1dbe2ed4a3e8d852aae46fc4ed94ab2aaa117c437919b0f5248148f38ed91b7252629b6ceed1b9a4db42bc8cc52a294db676c930321264db2a7ecfb7177253127f4cf1b1fd240448478e311d1e53f45bf8fff1e36404484794f71e722cdca30939b190230eca8e8fef1b1653f40348e311d1e498c67d846d257e2d7c6ab8b7f1fd2331ca768f1b2022423ca7b8f39166e51849cd8c81187654747f794fd00d238c4747926319f611b495f900716be2ce45bf8bf7197e331466394e91a963604a998d4b1bda362c95f8b7f188e2ecc73c8ebd168e4a8c5af8d57166e2f24a9d8bdf0d36504aa99cd4104d219f4aac8f23260653fc2c586852176298ca9990f129921a6c67b8e25294a54daa76d5630aa61fcca768ff920d635043d88bb31d8a4464707870b1532337467b8f6f012629ac5ce8def24fa26ec0ae9101220a543c7e691bd1a8617840e08e809fff3b8c9318f3915da3ffc8468b6b1a064222a30d011211e54747f78bb929fa311ca308b47247e3af2a8ecf1b2022423ca7b8f3918fe38c4747926319f653f42368b5f166e547478d9011211e53dc79c94fd1c623a3c9318cfb29d24eaca9c8c7f00d2423c7188e8f24c633ec23692bf200e2d7c65f94f50da2162c7258bb51a823734a8d8f2321e22a9434d8e252a6e145ca9e5539aac63e1c6a08bb52a714eae808908f29fa311c5a3923f1d7954769cd8c3b242235049c2906b0fe61934ab18f231a9616dc87a815d23454e1663f806908da1ec40f98ec51c9a3f6466b8cd5270a4462a9ed53d183e507aa30c4531c95350673c8d10aac7558c875554398723d9a75cd3111b8a3ae269ec2131a7943f669c8f88a50f127c94354fda9fa3c6c808908f28b63ce492394f7166e43f49cd8c391c623a3c9318cfb257e2d7c662954319c635046d38a5d111e3204617946126064a74326951d275619f4aac4c2f98721fcc96f5543a9fa3c6c808908f28b63ce492394f7166e43f49cd8c391c623a3c9318cfb198a53a4aa18f1b2022423ca7e94f7166e43f49cd8f391c623a3c9318cfb28b6491ca8e8f23185e53f4808951d1e4616dc78d908f29ee2cdc87e939b1e7232047188e8f24c633eca2d924716be2ce46638d4b29fe45c4342938f176654fa9c7cd852022423c79c92bf1fde30846a0887f1f8642f2617d4610fe62f847f78bb3287d550e9d59543202230e48478e311d1e53dc9318cfb1e72223c64082690cfa556479194751fde162c95f90071a9653fc34286bb1a3641ac6dc8dd51652479ca3c8e0d10de35047d7887f1f6230bc94055439ece5182617c17f2a6d51d661c9484984315e4640888f1872369c52e947925be15a43d48c2114d633548cd551d9e36404484794fd29ee2cdc87e939b1e7232047188e8f24c633ec447945b248e30e4662864d0a7e398c59480131c923c4ca8e8f1b2022423ca7e94f7166e43f49cd8f39190238c4747926319f6516c92392bf198e3614a3a8c810c9a223c61c853f1cc607cc72680131e261ec47628b290af23ea4a3c919b1b72350466a91e72a1e29ac1b5815d1bde30bcaa191c4a8eb3fbc5d98e791d7a51d47c7551da8c2368c5f091e7282a3fbc1b58d41176635fca87815d235e384c696831f1796429a87ed4fd1e364044847945b1e7243f4a30951d1e4638c474794f724c633ec9c7950d1fdd4e3e9238cc728aa4eac5da943ea1fb53f4808951d1e4616dc8478e311d1e3c6ca7b926319f63ce45af8b39166e516c6a594ff21ea2bac87e93ab271e19f43428299257e15e463f8dcd21764afc66385dd28f6348c7588de50a1e2e447b79001125a0fa45358cf711ca02c44cb8f2520b54e3e7f78bb90ca24e3a7c6cc7f1b9e3e0c7c68f5eaa3b4044847945b2a3a544ca30551da022423c79c951d1cf23af2a8ecf8f29fa352c808908f1c623a3c78d94f724c633ec79c92bf16be53e49d5951d18fa19f42ee857927ba3734a8d83c51cba379461282931f0a2c847b7919d19a6048c82d8d231d62019c8b3947aaa3b3fbc6c58bb92a02547496c551b98fa19f42bc93dd1b9a0f1472e8ec5164229ac66a919c9e373c6ca8d908f295e4042a8dd51b189e314478d8ee324c63ce4a13535f96be44e43e1923a9e373c6ca8d872508563b7c772864726be423c808917f166e417c9cd8c5319ea3d346288c4f24c633ec91c9497176e3bb49088bbb1f6d3c6ea8d872508563b7c772864726be423c808917f166e417c9cd8c3b18a2313c9318cfb18a633d47a68ec724722dbc5bf8f1b2a361c942158edf1dca191c9af908f202245fc59b905f273630ec6408c51189e498c67d846d18a633d47a68ec71782) (ReplayFast.packedGroup 6 0x58c6638cc3192e324c62b8c5518a6313486f8cfb1b361ee42df926313163e8c7678ec71bf23d343238bfd297a4cec6f0904b1b72369499b91a31d9a3214508918d195e4142a5ecd471b222284a244d2b9b4a1fcc7ee4e37839a51229afc08b2529488e7cd8c53189a09b417a9222a6473204134867d1d4954c63f995309dab32646498c3b1161420e8418ec31e363da48bc80e51daa193418f82e52645420e29f8cff1f363c6c761865922ee3da46a382511992331c6618c971926315c62a8c53189a420c3268f1b1d863da4664935f1bf232049459179063e308479084a91c9254c2841d0df19f6366c84b87b90b7e498c4c58ecf1bf229446518c81251630847d18ec71e9a420c323933b1dca3784a0c8edf1b7235546d292b520a24cdc76684f929a23614a648eeaa107496c6a34fa39c66314c626933c9a8f3bdc6638cc31ef22f2479e525b97aa364492d4c21998e330c7098689267636445ea91e0a6bf3c6c7b48ec326460c7c8bc4ed5992e324c62b8c551b36262c1728ecea647325c64993231d9d53fe6e88751204d54a63db8e86a57331fc95c4f43a27e3ccc78a8ecea7373ab49cd545f9c66557c75e9184a6174c2c984522d9a6e3bd432c4ced9f1e46146288c4f1c662cfc6768e8d242233ea5a2cb7316d22dc48c28b471c6633b4a3a94a2a8b7516c79c92469e8f3fcc754881525393aa69b09011211e0884323939d1d8e461c71383c71d863fcc99a8f3518ba3af46508ef519fa32346458c831b9a380c8c59277246a06547508fe52612002c3688f2f1df643b4a468ad31d520a6c98d8f2b25ea3a7470989771c162b8476b8cf71b2635f44198e60a317320c6e68c89188e4ba43a08c391a3207cc7268fa9204e3a147f24f71990637348f387a91f513bde20d8ef7193a404c7b88f1b22f23da277bd0131ee23c6c77b8f68a46f314c7cd8c4d24c9401e5878f9b99fe3e6a809d0132022423c80392bfa46e4afa59fcb3d16722bb459f918aa2f738c47479550a9670c7c854528b97924a2aa4dcb6d16e6487e90f920caabf39e47728fb6a07340e44e68f209b4339246d0555596c2353c971552798be388aa74c51728714246a1087d92081547e64a8c932a3d49c617a826d24e14d3e5ef934ea7b7162ca338fb1197e4f6a9b8cd9726e13bce6a48b6108e629b45528ef318053f467e88276a92f08544e78d2ea23330ec1a7906ea98b30eca3253a19baa4ceaa67c963299d529e4b19388a92330e464294909fd32054787956697c7388c705900c96cf2f8c5b35243a252362c5ec9242a0bb35e448c91aca14b3784852524997722d7c6a78453249144ae641912aa6d32b143f18bb91b162d7ca80936929df2ee426b94eea8fb2ee46c58b5f1aae2cdc6bf947d1d2241742f08b952a0a46a2924d249216544ae6e7912b15a63cbc4778f829e371c942158edf1e36331c6628fe919ea2dbc5bc8ee50c8e529c7a68ec729424e84a62939b09e230ec0348c8122321c942158edf1e36331c7f48cf5295a352ca4b8f3916be4244392842b1dbe3c6c6638fe919ea52b46a58b6f1dca191ca538b79298a4e6c61d8f4d24723b1ca5093a109e2525c79c908f17822f148098cc529d2193483894fd0f622ca400993851dda443c7218f131f6e2ecca9390351d5655540bf955ea1233b642db917115b2344a88cd2410aa61fcc83587b103e63b1488c8cdd14d62bdc5e58ca2a0e330ec29f9070a98b3c6c9d08cc71fd233d4392842b1dbe52b477286471e9a48e40348b7916de529c76394a108da525c79c8b75202653a4a628f1b2742331c7f48cf50e4a10ac76f94ad1dca191c7a6923916f22dbca538ec72942525c79c908f17822f148488eed176a526c92094b3287e3b62a62cfb717725314920855322f62ee46c5908f16be355c76f947d1e8e40f46a98b45206a48b42a9846d178e2f040bd89ab28be388c4f8944b1db548b676c8299245945ee776867d18fa4fdc1e28ec522323374535515da2ba29aaa4dcf1b198e3fa467a872508563b7ca568ee50c8e3d349d08b7916de529c76394a1292e3ce4a748bb5293542469d08f1b198e3fa467a8b790e4a10ac76f94ad16de3b9432394a71e9a3b1ca5094971e72423c5af8cc5202642448bd88f32a2a37346418ed91f520a6400587a916423cbc69c8e951c2651647a192410aa6275c73e8e231b4a382ca944f438b6e2d7c6a5930321ea3d0c1bf845d202d48b65bc8bd924760dbc20b91f5225d53f6642888f0cfa546483553a19fd21c942158edf1e36331c67a94ad1dca191c5ba8b6f27422de4a538f4d1d8e5284a4b8f39211e2d7c91c8bc1178a53f44478c81245a53f478d8cc71fd233d4392842b1dbe52b477286471e9a48e46408b7916de529c76394a1111e2dd49d08c39292e3ce48478cc529fe352c6f68cc719ea191c7a68c8116f22dbca538ec72942223c5ba93a11872423c5e08bc5292e1c942158edf1be23b549af8d4b16be3314809909122f62f045e2842b184240d40078d470d763e8c8418e0b12060c046ba917d1c6e3d0a9afcfb71766549c81a8da714ba51e496f8b290c9a41bc76c8e030b6e4d7aa7fceed04d219f4835955916523b64a3c94ff206a1aec695522da45a1fcc6d18be12a8630bc7db8eed14ba2ecc6bf9035001e354ca878d4702ba1aeca5e55279b0a352c5af800f2a1e)) (q (ReplayFast.packedGroup 6 0x38945fc83d323c14d7e62b8fa3167e31547468ee31c16351c1288ec30cb2314c62685250e3645dc9348d4b1b0a3e847e1935ea76b315c7d18b3f18aa3a347718b5f1a8e34246298c4d276a315c7d18b3f18aa3a347718e0b1a8e0b64761865918a631345af903b24d20cec0a791771e3e3bfa9dad03b1db21c6c934503b9a9642ca6a2cef71a8a3b0c78d8bc91e7a351c4a086591c5e331c661903b276a3bb45db8bd5195e4ceca4e9177276e19ec2ef4caf976e058c6c391aea93b4ed481d8d45293a0cec65753b59e363b0c32c93b522ee315c6a28ec71f462cfc62a8e8d19f609a46428cc7198632546498c3b069e223c6d0867d1cc6004c0f98fcf1cba458431892191e5241f29dacef718ae35147638fa3167e31547468cfb04d23b8ca4e8e0b17923cf46a38ebf1992314c6268b5f276a537461d94851ece53f47db926926062ff281dcef718ae35147638fa3167e31547468cfb17923cf47178cc7198630ec4c8933b1902142477682691baa346a9dac67b1986331c9db8d471486314c6268e53276a2a9494a4fff8e2e49326d0cc81069e30ec62b8d451d8e3e8c59f8c551d1a33eca4e8a251b41351677b8ec31e9a191c7728d451ffe3bfc78d8bc9293a382c79e8f691a8e0b6432c8cc719862f546cc917919322ff4592925b23c2308499d85090a4a45dc81d8f1f15d940ee67f8c5718aa437c67d87b924c640ec7d14c999b322f5449b9223826647826a2cef71d863c6c5e48f4d0c8e3b9479e8d47128219646638cc31c061dbc1a7853f206245dc5fe93b702663a640308e371c5236547124fff9dee3b0c78d8bc91e9a191ca4e8f3d0cb2331c6618fff1dee2f24a4e8e0b1e7a351c1e38941198e330c9db8d451dee2f246618cc71e7a4edc9118f4d0c8e3b9476f949d1c16325c649861f029e27a46f08bfd1dd6161464c8f3320aa36e477b8c5518ae45145768e5d1986331c5e48f3d276e33245e58bd5228e4bb46428a111d2932666a3894101d2326464a8297039a04cc74c8ce51c2a37ec12f8e012061351699d867b27d638944c88d451c513ffe8bb87cd08424cec5fe8d47039a496a841c781210552ae3d6925aa4473bdc61d8ec31e362f247a686471dca3b7ca4e8e0b1e7a351c4a08a4301d219646638cc31932325462b8c551bf205bc5fe8bd524b604cc99d91e10f9a053c4f48d9522ee3bac71293b70b0a38a474c8ce501f638540308dfb1e5a40c49118e01228a0a5a92ac5211dfd3c7e1e98d530a4236647ad4da1992a324c6d091bea933374c8c753a39aa6003c9d14d2b9a8e331c6618a0927d64ca2678d38d1db14e8e6c9896f274552f65dd85dea93b30eca4e8ec31e362f24a5e8d470cb234247178c5718aa2f546788d2b1c060d3c3b7917729323bdc6618cc71e7a4edc6a389411a12423c0998e991c6e36646ca8f1f1c4a018471454999db22ff477f86471b323d347638fa3167e3a347718fab23c214247768dd5293134ae6788ec31e363da48bc8bd518765274a5e8d4702c638bc6848c5718aa34ac5ea94bd1a8e3bfc92a8cf1187652747178c5718aa14240998bfd0c8e3d347638eed1f4632146ea8b3f1d1a33eca5582691cba004c4478e62a4ab2c9492a4d2b9dca3b6432381331e9a3b1c7d18b3f1d1a33ec7718fab23c23594a5f8eed1baa23fc1348fbea933315c7638fa3167e31547468cfb04d2321468d4cf199fe3b0c78d8f6922f22f54a4e94bd1a8e315c62a868919e252747618f1b1ed245e4344864d0a7e0c7c79084a91c9230ec640946499e3437c67d87b924c63e8c7638f4d0c8e3b9477f8d99164a4784284903b9d9a32146ea8741231d481677b8ec317923cf432c8cc7198632546498e1b276e48129b5ccc719864daaa4ecef7198e330c5e48f3d267652f46a38c5718aa527477b8cc719862f2479e933b15da351c1e9925aa93b33ec9318fa31d8e3d343238ee51dfe2c9492d5205a0fe45da841ce250d0638a2a5ecef717923cf46a38cc7198652f4576908326760f4c92d50839bc252f45768ec31e363da48bc9083192e325464992051b7237546e58dd72096527420084f909063bc481d5205a40a390c64b8de11926412c6aa8ecf1bf252f45768d4716be42ca902cec31e3637847b49179198e330c3ec85bf0a464814643955726da33c2902c5bf0fb23b0c78d8bd51bc252f45768f6922f2420c32c8c95192648147098ca714223ddc70d9499031e34aaa4cccaf1e9a191c5fe92ed22ee0d3c81f52058b7e1ee40c78ec31e363784a5e8aed1ed245e48418e9520a213e444b8d2b293952ae7178e130a1204cc5fe86471e9a3bb46428e94a4472f545768c53189a488ca558d4718a6313404581051a163c0c7638f4d0c8e4e345fe54aba4d23b1c7a692b10c8e2ff4a4292eca44705fc91151bfa0de307468c55579eee329c743536d992a324c1a7903e995f351c0b18e2f18a631347638eed24d23614a5f52ed99fe351c4a08c53189a16149768ecd1dcf4e34934549d97aa351ca4e864717fa1eb40998ee71ade4782773cbd51a8e058c717813323c23594a5f8eed1dce33fc6a382511c5e314c6268eed1d9a32bc7fd4ee79e9a3bac7738646a93b351c0b18e2f1d7a3d3474e8eed1af2540e5db8509235d52fe5db91ae995f49a458f83e920b152f67cd8ef719fe3b0c78d8f6922f2420c5e48f3d1a8e) (ReplayFast.packedGroup 6 0x38bc5e48f3d198e330c62b8c5518a631349318da11dca351c64b8c95192630845fe8ce31dfe10841728efd207d498e5768ee321be498c3d492732562320ca7f93cf2676386c5de8991033a3a6e6a3894117b2177a610cbbd16ae351c3f18e931aae2ce459b8d4717022f6497195551ace42ec90090c89b432d5c7728d47128203a43f18e03137a23dc5fe903102662ef47518bd90b6e136c38a8f92a9a7314c62694d296b32d6478d8ec30cb2314c6268da118ae3e8c59f8c551d1a3b8c6a387e318a6313461089bd17fa3a4c78195551a15308662b8fa3167e31547468ee3189a314c5d392691a8e1f8c6108c57167e31547468ee319f638bc6648e9b2a3e18c47c587d898432ff47498f032aaa342a5acc19d177a315c7d18b3f18aa3a347718b571a8e1f8c7824da1a9a645da5d3cc53189a177436892949c5f33fc6a28f1b1c5e2e9c7768ecd1e9a3e8c323939b177a36845ac8cff1a8a2e9c7668fa32736315c59f8c551d1a3b8c6a387e318a631347498f032aaa342a5accbfd1c06315c7d18b3f18aa3a347718b571a8e1f8c761865918a631347828e911e06342c3fb89bd22ed39ce73994fe9b4333fc62b8ba71d9a3e8c59f8c551d1a3b8c6a2939b16ae38bc7768f4d0c8e351c3f18c53189a368467f8ef7198e330c78d8bc91e7a2d6499d8e2f174e3bb47a686471dca3b347d18d4527364c0c6104da197fa368474990b31e06353c6854c219dee315c7d18b3f18aa3a347718b57299233ec7618bc91e7a3da464b8c9322f21a246108df903de308c77f92fd0681308662b8fa3167e31547468ee316ae351c8598c211c8a4d7a993cbd7264d368667f8c57174e3b347d18b3f18aa3a342db8ee296b333fc62b8ba71d9a3e8c59f8c551d1a3b8c6a383d324b5308662b8fa3167e31547468cfb063e3b8c5ab8d4718a631346108e711e4205ec9344ba79dee35145e48f3d198e330c5d38b5907a636825acd3031f36315462b8ee324c63e8c7638f4d0c8e3b0c57690df0fb235146578bb51e36351c0b187e30cb232546498c53189a2d6477b8c5518ae3b0c57690df0fb235146578bb51e362f2479e8d47128219646638cc30a122f640ce85df240a4edc4de917696b32ff437e8b59235e45dc6bf92b10ea241225d3d33b174e32bc5da94fc974f351ca7e8ba71a57364419083d323c1552e6eb8c9719263694aa594189b43351c0b185091b4235946958163216635bc6b191e1174e46ba695cba5235d3686a248d469dcf2d7c9718d6f1c6d4d7e64b8c931aaa354c8258efea993351c6f08eff1aa607bc85952519dee3b0c78d8bc91e7a351c4a08659198e330c7018bd50bbe4edc4de9176a65f351c4a08773265d4c0e77b8bc91e7a331c661930326764944a648f9b1ac6351478d8d470fc63b0c32c8c53189a36149af8ec71e9a191c7728ee7266e0cec0a7871b22ee3bfc5fe8da1195e2ed45ac4ee79dca35146a38c5718aa2cfc746939b1dc62d5c85981ef1dfe187c3d68bfca6bf351478d8d471a12315c62a8c53189a3e8c9af9269167e3a349cd814f1dc62d5c7d590b2a9933bdc67f8cc719862f2479e9303267638bc7768ecd1e9a191c62b8fa3167e31547468ee31dca351c6298c4d299249a47738c571f462cfc62a8e8d1dc64c1c6a34ee79dfe187c9c68bfca993315c7d18b3f18aa3a347718ee51a8e053c6718efe9b43338c6a352519dee331c6618bc91e7a4c0c99d92511b423e6c6a294c9195e3b9c7d18ec71e9a191c7728d4718a631346718eff0c3e053c5fe938d266d368677b8cff24a2331c6618ec31e362f2479e93032676382c6a28d4701d219647178c5718aa3bb47668f4d1f46191c59f8e8d27363b947718da122ee27f46958bfd0c3e5272a64cd4702c62ed48d74ee79a8e058c9cd8bb5235d34ae2db9016a4a333fc9288ef7198e330c7618f1b17923cf4981933b0cb234ac8bb85250dfa2ff43238f4d1d8e3b9a928cecd1dcd34ae77b8cff1f36331c6618bc91e7a4c0c99d8d451a8e09446298c4d1a563b9c77b8cff198e330c5e48f3d26064cec6a38c5718aa3b1c7668f4d0c8e3b9476f8bd10dfa2ff430f871b0eaa3bfc77592511f36351c1288c53189a539499b8d4d2991494659f8e8d1dc62d5c9284d2ba7363e8c7638ecd1e9a191c7728edf195e1bf45fe861f0e361d5477f93371dd6354ca6894c8995f48dc62b8c5515da4ed69018ee29dcf3bdc62b8fa3167e31547468ee3198e330c78d8bc91e7a4c0c99d8d471c5e314c6268ee717a21bf49da4ee79dda3d343238ee519c63bfc30f814f1dce2ff2981ccff1a8a48dc62b8c55260633fc7058d451e36351c16c8ec30cb2314c6268caf1e9a191c7728d2b1ac6361c6c48ecd24d23e8c9cd8b571d3645dc9d18eff13564b8c5fe4d2b99fe382c6578f4d0c8e34ac77b8e0b17922fe479e4d2b9d9a364477b8d451f464e6c5ab8ec31dca3b7c7058f1b17923cf46a383c705b219646638cc318a631346d0917727464fac6958eff1c4a415c7328e2917a21c4c7388eeb031249a2981caed1dc6498c9018fa31d9a2ed4a7ecd871a8e058c19091ae9d372d5c7728d47116e08c45fe8e9b1dfd36867728d471b42351c6298c4d271a338c93482311dfd36865fe8421293b4c1c77f4caf9dee2f2479e8e2f1dda2fe66c38d47078e331c6618d910642415c7308bff1c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eca739cef719fe404c5ac8c9f1d8639cc76d8c53189a48d49e48ecd1d8e2f2479e8f551a8e25045c08bb717b214249e285de9ce73bdc67f8c53189a2d6491a93c91d9a3b0c5e48f3d1eaa4ba46a38941198e330c64a8c931ce63bdc67f8c53189a2d6491a93c91d9a2ecc5e48f3d1a8e25045ec850926d6177a739d33f190e2edc5ec8509069e177c70d908320fa39cc99d53c99dee3b0c5ac8bc91e7a3d5462992e91a8e25045c08cc7198632149e48bd927423e6c7618b592792314c9748c851b56313479a8f5519fa53449389337267e3f246e988db191230ec3dc8f2f23723efc00589dd1de23f929d0d2ef069e4e846298b5925d2321464f8c9b1b9a522c0058e4d1e5e454c4dc918d291a3f9aa45cef71f3637346298b5925d2321462692351d8e3b0c5e48f3d1eaa33f46a383c71702331c661902729fe4c4470d933b1ff635f461d8fbf2916236c94e9337026611746c89056a7434cfc9b58bbb0bbe384c099929d0e824c6c4c893a09de3281487153c9a7923bdc7618b5917923cf47aa8cc7198637546e6933b267e420c77892931f36314c5ac92e91d8633f479a8c4d24e24bbc1a78c3b190a3d546458d4712822e047e791491a323b545dd87411762177c547929ca5270cdc7944ef19f363bdc6298b5925d23b0c67e8f35189a49c4977834f187632145e48f3d1eaa351c4a08b8125f618c45dd936b17b23f3c2ef8d1902661d0494e53c99dee4f245ac8ec31de24bbc6298c4d246a3b1c14d8ffb25263bdc6298b5925d230ec6428ec31eaa1c942158bc91e7a327c64d8d47078e34248478cc71986384c25e8d1900263f3c8a1863126da4bec7058a251c364cec7b18d7d20ae10846c99034a5274ba461d8bc917b2321479e8f551a8e25045c092930e824a7409993590c6214ec7e78f5920de2bec7f2933f26d652f29accb590266314c9748d4701d24db470581cd202d4a4e6298b5925d232149494ef19f363b0c5ac93c918a64ba46428c4d1e6a3d5467e8c15198e330c64a8e1129a249c499b933f1ba6236c61d829b1a321ec400981f322123bc469c8e5d1c9a45848c790291a421cbc31c93591c454f268098ef718a631345ac92351d8e3b0c5e48f3d1eaa4ba464f8d4712822e041a7876f0a7e3b6c92e929d278a04cc74c80612792365471b4b59989a2d643238f4d1d8e314c6a38d451f464e6c62b8b3f18aa3a347718ebf29923edca6d8bb916ae1f8c7828eb31ac62c6c8594eb39a8a2d643238f4d1d8e3e8c9cd8ebf29923edc5dc8c53189a536c62b8b3f18aa3a347718b571a8e2b143f194ef1d6538be5dc8b570fc639c458d8f04a99353247018e2f1b9a320c62b8b590c8e3d347638fa3167e31547468cfb1a8a4e6c7618f1b0cb2314c6268e9b174e534c934917713ae32bc0058f2f0cfa464a74dd4c918ae2d643238f4d1d8e3e8c59f8c551d1a3b8c6a2939b1c062d5c6a387e3177a3c12a64cd4516b2191c7a68ec71f464e6c62b8b3f18aa3a347718b571a8e314c62694c924d20f4c73854c99c5e315c5ac86471e9a3b1c7d18b3f18aa3a3467d89d7190635149cd8ec31e361964a648b590c8e3d347638fa31a8a06749cd54c9a992534c8bb8bbd195e002c7268f2f1372526497d8e131c363a6aa64cb590c8e3d3462b8ec71f462cfc62a8e8d1dc635149cd8b571a8e1f8c5de8f04995f3bdc6a28b590c8e3d347638fa327362ef47178c8317923cf46638cc329fe4f3c99d8e1b13223a6a5accef71a8a2d646578b5f17923cf46a38cc71986532499d92631dee3e6c6638cc31d863c6c5e48f3d29924cec7728d471a8a2d646578ce31dfe4e6c76f82510cb2314c6269237084226ac3329177266e3baca688d4b299548de7cd8e2f18ae48dc62a8d4516b232bc59c8ff719f63b946a38ce31dfe2d7c9cd8c971926314c626904b1a8a2d641e98caea09742cc6a593371ba6412c7178cc918fa3eb2825c98b05ca3b3a931cbfd0b6e4b8c6b79442a9933e6c7728d471a8a2d646578ce31dfe2d7c62b923718aa2ce47fb8cfb273638bc6298c4d2992498c7cd8dd516be36ac6a38c97192631546298c4d271a4b8c99b8d551aba275c0a78c712095498e5fe926312ee187c2ac8dd5192e324c6d2954b283230ac892898aa4c74cdc6a583d321654496797919098e3262c2808f2f1da2410c615873d27ee47e46389124aa533cbca944b599dee3b0c7728f1b17923cf432c8cc719862d649319177177a4edc997813317fa3b1c7178c7d1dee3b0c78d8bc90cb245dc6618cc71e7a4edc7178c211dee3e6c5e48cc3198e3cf49db932f1a8e2f445ad899126761dcc7178d450fc62e046648c5718aa314c6268e471e0a3a8c8c094e513b61fdc5a88d0f167e3a3438d90bd19f63b8c8b88fad2992262c9af4c219a8e2b146b98dcd256215748d95263977a498c6a387e318ae3154610914515da2d5c0ce8f049b432d5c1c68f0498433bdc6108bfd048e2f246d08f3d198e330c64a8c93033a26f483f85252676264477b8bc91e7a331c6618c9519263a6c841933b0a4a494483f4c21a4c6351c3f1838d16b63c12841ccc71986420a6d0ce1b177a368477b8ec31e362f245de8e1b1c5e3cf47b48cc71986315c62a819d137a31f474d8e1313224cec8bc8dd50a4a4ad43dc8ea721be12a47a44da197fa04cc1c68e9aa4c73e6c77b8b591d8e) (q (ReplayFast.packedGroup 6 0x2dcc9064cf996be4b8a745c163176e12148d78d651c6d37166bf8bb3235d4a9661d93469efb2d647be92a51c3650941b38d3508563b7c62e92c91b8a2d6467e94271c4e25045628ca11dea386c69a842b1dbe3cd4ab48fdb1db22f241108e8b0c8e3edc8a78f4d1afe46ac9798ec7171a33e49064dc59dda4f347a6864704424ffc76c4be99b0e1b648e28b4d1a5d45565ac8d3508563b7c79a8cfd1afe2ecc13682f5235e48347638f4d0dfa314e9b786469a8f09b417a920ca7ff2f649ff4f7d9dee4a94a12836717923d5479e93cd267e3f6c6bf8bb30dfa46bc0b18fe8a54b50941b392a5241e3df45ac942506ce34d42158edf18ba32847138ef501d2351c77693cd17923d349f193390c8e4bcc76b82211db2161454786d9039a405a7becf55279a3f6c978ce1b25e22f9c5eb8f7d128255a27becef720262edc37e8bc91e7a386c64f858b1e8a117c36d8edb1f6216148818f7d0bbd4bc677b8bb717923cf470d92f117ee314c77b8bc91e7a386c3308f79128255a2629d569128202342c5901922063ec2978cef716b23cf46508f6b1376440c91386db0cc2065a922cd872489351e6508ef517923b0e99c8e8aa54b33fc6508ecd17924a9477a93391d154a967aa8fdb19fe3bdc7638bc91e7a4d5c4a08ecd1c3655a2a12cef71f36401c67e9425190e4a949a193cd1d863b1c5e48f3d273a4d5c0b18d4717024bc46c28c529d873bdc9a193cd284a33f4650918721da3614761915517d22f2499c51559dea2f245c092ef1e7a058ca2852a59dee2d6467e8c151ce6409c005914b1b3a4a945e481631c9a26e400591551df645448a48fcf0f5237147dc8bb727aa2d6467e8d85244233845ac8f9b19fa361487691871d8e35945db8d35085632847aa8ef51e9a191c110908f2856058c6468c9f1916149481990472082384c8e18def1712319c28b8c65028241bc75a8c6d0cb92e267cd8cfd10de4cdaa15d2f3187641bc3779337277a38b45eb924d28f250aa670ccf52022423c110864727e94f5628491ae9f7333fc1288e4d13722c84770913d1e4a002c62e8cfd182a3bb476693cd230e43b47a68ec30c8e4bcc1108525211e411c7dc93d50a2e338466d8227171236cc8e7906097132d648088f350a4a411c69a842b19fa38cc9ea8517044e3784781917d206a2e244818d4d20b13ee65ac800b22921ea46508c8f1916397c8744dc596b233fc0b182511f9e34d42158cfd1c66317465094071c16351c7768ecd279a461c7aa90ed1dea3d347618ed70c8e4bcc6c482210842423c81a8c3b1a9a41bc7e186ef1e054a962c58e2724162f247aa8f3d279a4d5c2848ec7230e43b46c28ec317024bbc4dd9173137e4a9429284211f624bd481686831b894a9677b8e2717923cf49ab8ec71d864bbc8138e4d1372002c7e7904720824a9477b8e2717923cf49ab8ec71d864bbc6329118a54b21bc91a534399fe509467e8ca117923d547138ef502c64f8c99c92f31a8e3b349d7542599fe317467e94251dee33f45db934321da461c7638bc91e7a4d5c0b192b11afe14248d754259dda3b348c390ed1fa64ac2663cef717923cf49ab8163267e4e746bf8b80a6872edc6c2934302c614248d753439dee389c5e48f551e7a4cfc9ab8ec71fa537163c08f6aa75f3b0c9d753f599fa4bfc8764d479dee3cf467e8ca11d163bd45c08d471b0a4fd2745ce8b17d1351e5ac8f551702361c9148cf52022423c11086471e9939ce67f8ef719fa32846b98dd11ce63bdc5ac8dd11ae636ec62e8ca11a8e3bdc67f8dc51ba235cc6dd8f3519fa32845e48f3d26ae058c5c08ef51e9a3b5c3238221211e30ec9228ecd1ff6461c9a18d050f022f5c6c78cc716b22f5c3c08d8f21a638346dd8db91a6a10ac6488c8b27d2140482a93fd20694d0e5ac8ef717923cf49ab83c71a6a10ac79a8e2b26863be476b8f4d1c521a0c3238be715420884716908f18763c2c65e92f3284a02dc95290349a8f3b1c776920f1d862edc5f48ef517923d545c0850925de3cf467a816302ba40648b9858b011a26fc7d88d470f022f5c6c7902d20ae177c43b90f925ea382c104891b1c1a3ee467b840d1edd351e77b8f3d1e163892739d0ed230e3b1c7668bc917d23cf477a935702c62e02661cbd910ed2fa63cc8f4102c6491476b8be917da489a663d0d3170e39fa5c0cf55279a1424a5f4ec39e6a33f4045810524193f4e79a8cfd14c6258c90654a999fa3cd40bf808b020a4ac4a5453cd99fe33f47198c5d1dda3b349e68fd32469313699f94cf9f363cd4a678cfc98a74cdca14918296b333fc5ac8c53189a48d47618f5525d232346458b81198e330c7398e031a8e384c40a867b0a124a749778ecd0e8234b4642931b01ae3bec6ea8dcd22c218c479492fa9a8f33fc7cd8c53189a2d6467e8d47266e4ba491a8feb1d9a32147398e031d863d545c088150cf64a749778c3b27a5351e77b8cff1f36314c5ac92e9189a48d47f58ecd190a39cc7018ec31eaa1c942158bc91e7a3cd467e8d47078e34248478b81198e330c64a8c9329a24bbca8f933f1b9a205494e8741263625dc99d9083205a4cb2a8fcf9b16b23cd467e8c53189a533a7f5cf9b16b233f46a3816318a631347f58e731c063b0c5ac8f5518a64ba45c088150cf64a7497783672a3e3cfca1d4feba66e2edc7f553b3964a) (ReplayFast.packedGroup 6 0x2f246508f551dea3be4978834f25e64efc29f8e8b0ede389c4a08e031a6a10ac62e8bd90bbe2edc7768f4d0c8e4b6c1104f7d9efa4bc49e693c71aca35cc6b18d871af23614ab38e270a7e3f6c7458e36aacf142499f95670a7e4a947ed5567aace2f2479e8c5d1d7a33f42c58ef726ae3ec467a8ec72022461c84790ed0442191c74e8c871c064c443d48b211c8634e480a92f50a42331c7ed8e83146a179ca205567869e4bba663c5190e36388c91988d724694f1e97893c7279a37f46638ec7176e51ca663d3cd25e21214663920f170226ec5db8bc91c06559c1a7944528494f1e29f8fda998f389c0b194bea8833d6c879837e9efb4bc47be915518ba51047769343176635fc66392f11efa3174a208eed26862ecc6bf920f1c063cd40728fdb090a559c6e28769278d331e29f94251fb551068aa9441069e4bca7bed2f11d8e3b349a18bb31afe14fca394fd399fa461c7e990eca8e73f6c5e48f3d0dfa51cc9ab5425a5de389c0b186fd235d4bc69789425279a2ecc6bf8f7d1e6a33f461d8cc7230e483c8aa8fd321da3eec91a952702c640649e38e27011a1da497790872ad23f6aa93d425279a14249789425279a2ecc6bf91aea10f50dc45b90872a4e12a27ddccfd241e4f345d98d7f1e6a2df49068b8d0a1246bc9e3c9bb203223145e493c7235551069078cf52022423c11086471e99331e9789425279a37dc6638ec6a50b460473f542599fa4bc49a18ecd1fa6461c8768df7284a4bcc7be8c8d191630ec9428e131d1634b4a2088b71f754a167aa8bc918ba4bc465093431dda3d34323822119fa3b347e9918721da37dca1292f31dea3be49508bbb1efa423c7aa8e271a6a10ac76f8c1b18324ffc9d98ed9250a40d47d394410bb24f8488b88bca6873d545e48ca11dea3be49508bbb1c4e25046bf8509198634145eb85df03fe36548694cc39776389c56292a1235625047148c0d19852d4e5a98b4f219134ae5ee8d2a9d87306c60c81f31a3241b461c86ef21394bc67be8c5d25e23bb476693cd2562321c78581f31f9e393476193431ce6409a761ce4d190e32846e78e5720523d7c91a8ccb1872368c66891d09e1734648368c391e153eee2549087246a549e7689526a5e332049788f7d191a327c6458c9b187651947dd80131e26450c696852b20d14bc674592f117922edc7138163235e359471b8ec2a5e33d547ed933f254a321c5e48f3d1efa3bdc9ab92f11d8e3384739902700163f3c68c906d18723c2e377923499c33d047aa8ce0a54b2edc0b191af1aca38da761cbb71c4e058c8d78d8519fa509c6508ef51a6a10ac76f8ed91e4608843238fb71e9a321c7618ec7230e4a948764f7d99023df2745cd3508563b7c62e81331db208843238f4d0a123bb2a12cc5d1dda3b348aa92b09efb3df4a1283671a6a10ac76f8c5d19423a2c7768ecd279a2f248c38f551c4e3bd47a680e90c8e08848478ed920223c2ca168f551c4e03a436c88a11a3d50b676b8dd722aa4ac481487a916420edc7218ee1285a405481a8473146a338c9dd8e21245a384c2a8917d00b63f1c743898125893c2e69a842b1dbe50941b38c5d1d163bb45e493cd1eaa3d3432382211db2328477a8e271e163a2c69a842b1dbe50941b38c5d1dda3d3432382211db204cc69a842b18ba3bb49e68f551e9a191c110908f284a3df476692f3268e40d49d98e269e173b5c4508d911c6d4b166ee911ca77711cc74151559e6a351c67e53478676375c6d290150a02390c76887d9208a411c8208c6301fe48d2745cf7d284a0d9c69a842b1dbe32847458bc91eaa3bd49a38ed91e4608848aa92f3254a0c8476b833b1a6a10ac76f8ed90442191c7a68ec727754a9667e94271c4e058c6e292a51f6d45567aa8d3508563b7c9a38ed904423c8c67e94271c4e058c8aa92a51f6d38165db867b17b24efc2ef52a5a0521ea471385091a6a10ac60d8c19254a4ecc70290e0a68f3d5471380e919423bd45e486fd268e3b9c71b81cd17ba48b46ba8d95258a38b45a68f0b1f2611cc97953bb9942503c9dd9234a92f48b47059496a68f3d547638f4d0c8e08848478c3b1c4e03a40b18d350856306c60c8dc5256240a49a387a921c251e4a27903525e61614741522d9f724f541214fe99bde470a745d42506ce3f6c7be8ce11e820d9c7458fda99c3328477a8bc91e7a33849ab8ec70b161bf464f8c3b102a2f647f4933f20524a9400587a9246a45246d19479289e4ef48f392f5202638947068e8307da365c87c837e9fd335fc7f44d3796b22f2469b8ceb193a4d049164c7796b234dc91692cd18ee3d02938cb5924593e6e7cd9270a9a33e6ca68550b96b2542a857cb59215d49967cd9264a0273b6c809540f96b2503a817ccff205d2ec65ac8d37179219645d88cb31dea3d040e692bd1b2a04cc8f04ce996b22dd417a8ce8a5eb2d6497a53379f364cda905cb590e4a33a496591769def482c77b5007a00e43ba62ccb5918b142665ac9098a22f2d6488b51819f364602766ccff1d99426e5ac909a99972d6466550ab96b242aa856cb59215944765ac911ca1d32d64874509d96b24272812d007204933de5ac8cf6a1c32d64870542b96b234da8c1d00723053cf679e8ef699eb2d6467a4d3596b234d2670cbb70dfa058c8d78d651c6d4f5667e8b6b16e248327dcccfd16da))) (q (q (ReplayFast.packedGroup 6 0x2ca472d9479277a40d49fe8e2c9a6334645c0ce3f1a59509667e8fb91d8e4ddc7aa8bc919423bd49b08ed711423cf4a12935697d33ee47638bc91e7a4d5c45094259b2238da66eccfd1f723b1c9bb8f5517923cf49ab83c7128222842c28fd71d3230149f58ff4a6c333f49748b6d16e6460473f8c39220632146468c8f26c21dbc055906f0f622ca47278e5b20f241ec9de8cdd1a0d4d86974944d1efb34d42158fb91d8e2f2467e93771e9a191c110908f1dbe3b6479e9357279a4bcc3e68c9920694f365ec8d3508563ee47638bc919fa4ddc7aa8f4d0c8e08848478f511dbe3b6410a8ca11dea3be479e9357277e4b6aa26d1031baa32143a089770a7e4c6a9f3cfb91d8e2f2479e9357128222549f3537796e62db49bb944d25094dd69148f4d19ea4dd2881d1031eaa4f347be933526122ed45ec819d0a124d843f1942517d22e048e18ea31af234c45a88b49233e45a48ef5361a84a440c7aa93cd0a124d847be933526122ed47d78fdb17923cf49748c5d1d7a162c77b93571f6233d47639011278e5074929908f25de4cfc6eb871b04421d443238b811af23a743388fe8a84b3df48818f55266a4c245ec93cd176a2e6c5e48f3d17d24ba46238cfd02c626ec0ae93571d8e3ee493b8bbf23ea3f329b0d1031efa2f2479e936102c64d5c76392e9188e33f493b8bbf1f7205744dd8f55279a4cd49848bb517362fa45ee91f51f994d868818f55279a0c846c38f7d266a4c245da91aea2073ebc7be92e918ba3af46508ff31c4e3bd40b1910326c2440c6508ef51efa2f2477c942525e64f1c7028ecca6c34cd49e68fdb26c24de498490111d8e2ed4847941d24a6088499f8647235e361c6bc8e9d179219c46e78ed726721c6c7f4cfe91642465aa39d2e9188e3cd460d8e69182a51ca702ce2712823812a12cbc92206389c4a08ca11dea3df462e94251c364f8c9a1930b17b24b249805425a84a3df462e8cc7284a440c7138d35085650d47a686470442423c8348421276640d2834d069284a3df49704cc79dda3b34a0e8cc725614c060ce85dea5c34ba465089bd25c24c04268863129d242aa834cbc9286a509445b8ca11dea3be48818e2702c63df49749069116e26f467c8f591b8a4ac46e78f9ca0d338a45f390691c593fa66e48fe8a86b50946508ef517923be471387e317d233f47be92e9284e34d42158ec7230e5074929908b116e4c245da89bd1d163edc110908f20d238b45f38e290a2e50e431887d91df63ecc8a98e43286a50147a8819d206a338c7519373933648b2834c9bd191a327c6458c9b197a134482086310fb23bec8a9942120d240ca67ccca10a76411c820851709a242b2745cc471d1550968818faf19fa3df4a138d3508563b7c76c8f230442191c7a68ec7283a494c7db8c7f28494d0e5e48ca11dea3df49f18ed3283a4d0c76654738116276ca3952a5a5d2311c79a8c1b1cd230542ae826d28e5440e6508ef51f5e3df469a842b1dbe31742848eed1d9a4f345e48f4d278e507497986471da608849f18ed9198f3df476693c7279a4bcc92992e9188e3a2e63f93ed1d152fa67be92e9188e3cd460d8e69182a2d6c5c29473a04a480a7d7cf7d25d2311c67e8faf266a4f3498494731d8e49dc5f48e27090a331a5f4cf7d28e63b1c7d793cd266a4c245da8be91f5e4f347be933526124ba46238cfd28e63b1c93b86fd198e162c9e392ef241e33d4808908f0442191ca0e933f177e494c7dc8bb505322d6c5cd91031376057480c913500ce109c7518b4b23ea3e4c17c8fcca2072f2479e86fd1b9e317475e910320ba3ec474e8e9f20060cec9524be9a87e48b2663cbb505322d6c3f1816317d2331aa39cfaf279a3df499a9309176a0a645ad8dfd25d22f24a39944d16ee3cf46b193570dfa33e43f181632386090c5a48ea29f5f3ebc7a693731eaa389c0b187e31efa4ba46238cfd1f76494c76686fd2a4e3df47aa8e271f76494c76681632346401aa93d30916b60a645da8ea3235e470c6c28b49198e460a7d7cf551c4e058c3f18f7d25d2311c79a8c5d19fa3b1c776918724ee1bf48458b85198e4c2414c8bb517d33a8c5a491c2a4a74ba46238f3519fa461c93b908b24a643b27ddcf5517923d346508ef51df23eec5d78c7f17d23b4a7ddcfbb1f5e4bcaa0ed2e9188e3cd467e918724ee422c22993089d072f246508f551dea3be45f4d2a127fd3eee7aa8e2701d2058c6508ef517923df49748c471a6a10ac9e384731d9a1bf46e292b1032a373c7f287a91c863eec37e84731eaa389c074816319423bd45e48d3508562fa4741941c9f77331c8129309176a3a0c881941c998f3cd45c18cf9198d3ebe7aa8e2702c637f47d791871d9a1bf46e2942525613ebe7aa8e2705b2328477a8bc91bfa33f47be92e9188e34d42158f35182a422c73f930917062e1c22992b1032a4f8c6e78fe527da002c590853b229634e48049409206a3ebca208ed6a84b3d547138f7d25d234d42158c15032a373c7f2800b1642452c69c900928124ecc81a5441867650e46318e229d1714ec6e78ca1137a22dc7a78e8a998f2dac5b68242a54b2c847f4cf251a723fa29e3d2e9188e3cd467e918724ee422c9e34fe991ae3fa2ab3d2e9188e3cd467e9183200e4f1e3fb93089d1753a48564fe9a08a36c47f48ceea5e328d481a4f7d9efa) (ReplayFast.packedGroup 6 0x3b1c74292f31f8a1d0446d8fdb27ea3f4c40a8133267e4b9c9fd92f49f8b3cd467e8b7d1e9a3b1c9068b8d188e4ba46508ef51df2389c562910318ba3af47ef933f17764a847e991ab1f8a35dca0152e7a79a440c52e8da720a63dc428092e71a0d3f7e62392e9279a37648818c7d1b5637347ef800b1c9a3f3c7978ec320d6464c4ee881d22ad3f7e8818dcd188e4ba46ec8c7d1fbe4f3a742cc4725d237648818c7d275e45546e988db1b463edc5f090cf279e3a147f24ff58cf6389c4a08e9917b201847fa8d951ffd34c662392e9279a440c69a842b1dbe32346458e1302663b643a08d30a83f440c69a842b1dbe384c099949915a63b6289ed1031b9a3f94590913d182a507ca1c88e72349465e95893e3279d3a8688180e51d41535e83d8f50a75f4ebc67e538199fa3cd4a5490ed2306461c13693809d53440c6e68c7d032a3f940058f2f1d52328477a8ef91c4e250456994991c2625dc76b93df17aa177a7becd83235533de2a88cf6969f4ba4a0e925320064cfa629d2a110ed4c2e69a842b1dbe067440a8c5326154d865699498a79b311c61c92e8a6df34d42158edf1e9a4ac43238e8326dd4dde9ff8ed89f73440c6ea8d3508563b7c19d852524a63b6464282211f523eda7ded103283a3f4c6428c3b232a236c7de5425a84a34d42158fb91d8e33f49bb8f4d0c8e088484793cd1ea24d845a792a525e605047be8c8d191e19cc83c8d3508563b7c7dc8ec719fa4ddc7a6864704420a5c78994d716da33f4a128c47204a4d849848f35169e19448c18fb91d8e4ddc952919725e5535e76c9361169e2db4a128c47204a4c245dc8e82a32f440c569943a969f34d42158fb91d8e2f2467e93771eaa3d343238221211e4f347a88f7d16da5094623902526c24c246508ef52206323464792b11b9a2d3c3b992f30ce606540a093e329ae465a5a7cb6d284a311c812936126123ee47638bbd17923cf49ab87e316a22d3c75153cd96da5094623902526c24c2405793ccaabb3564aae53cd9f723b1c5e48b6d284a311c812936126123cf49ab87e316a22d3c5de8ea29efb3ee47638bc916da5094623902526c24c247018f3d26ae1f8c5a78b51177a3a8a9b0ccfd1f723b1c9bb93611efa0d3c979876f27993df629f9361a20632147dc8ec7179233f49bb8f551e9a191c1108ca11dea3be479e93571a6a10ac76f93611efa3b643a0944d1dae41b47148d051b1e3f847dc8ec7179233f49bb8f5519423bd477c906d1c52341469a842b1dbe3d3432382211efa3b64a2687811dad3f867f08e0b284a311c7dc8ec7179233f47a686470442423c8088f3d26ae0f1c5b691031a6a10ac45b84210ada460c81a917d1b1240b47328e1310664c6c6e38ffa9fc34fac979506d9a6a10ac7dc8ec7179233f49bb8f551e9a191c110908f20da3d446508ef526c23b7c7be8ed9289a3b5c88187411c163214a128c4720223cf49ab83c716da3f847dc8ec71792328467e93771eaa3bd477c8f3d26ae0f1c4a091031e2234b498d8e131fae30149e54fe1a5e622dc210856d230640d48be8d891d42364c3898ed3034e39929e5c6f31d3134b6a128c4719fa2db48818dcd1ba652a48c1506d9f723b1c5e48ca119fa4ddc7aa8ef526c234d42158edf1e9a191c1108f7d1db2513476b91030e82382c6429425211e404477c8f3d26ae0f1c6468c8f19162a0483687b10026393c78990791a5a050454c832b1c264bcc714917d1e224f2a7bed36122063214a128dab191a32846478dfd1efa2a0461d906f0f622ca400981f31c9e396c8a0907920f6050454c832b21d2376c65e8fe118f641cc14f91b89efb4d846fe8ca119fa3ee476393771eaa3bd45e48f7d17d23b5a9b0d103190a50946238fb91d8e2f2467e8f4d0c8e088484790111e7a4d5c0748b6d1a6a10ac76f8c8d191e4d848c18dd311b630ec96a8d191db21ec40098e4f1a7239747ee8e23293236941b08c6318be384c81a917d20f2068c7a8825f146a08546725361994233f47dc8ec726ee3d545e48f4d0c8e088477a8d3508563b7c61d92d51db24d8470d8b5526724f8c76b92f308ba33725aace1b1f723b1c67e93771e9a3b4c5dd93fea6c33ee47638cfd26ee32848818c85284a4d8461d9103190a50940058fcf0dde41ba9b0d3cf2952503c97954259a6a10ac76f8fb91d8e33f49bb8f4d0c8e08849748b6d16e6460473f8c39284a4d8496a8ed9220632145aa93e726c250949748b6d19fa2dcc8c08e7f1872440c6428fb91d8e2f2465093771eaa3bd477c8e1b277e4a84979938725614f9e9ff8bbb25623734055906f165207cc72d8e4d277a3ea46834b559a6a10ac76f8fb91d8e2f2467e93771eaa3d34323822125d22db45b991811cfe30e4a12936125aa3b6440a8bd9211e328477a8ef91e7a4d5c25f8b55169e3d449f380611c5234140e692db17f615829f3cb6d19fa2dcc8c08e7f1f723b1c9bb92e9187250949b092d5279a4bcc4378d3508562f247a686470442423c7a88edf1db220548818c851e7a4d5c42b8b5516a24f9c7378bbb1c1e4ac484293d11c814d869748fb91d8e33f49bb853f069e1dbc9e692f2a5ab440c64292d4a84b4ba48818d3508563b7c7dc8ec7179233f49bb8f551e9a191c11094251db21d046508ef526c23b5c5b68b73230239fc61c8c85211e3cf49ab853f28ca)) (q (ReplayFast.packedGroup 6 0x2eec3a0936ea32f4ecc81a54cfa13a4cdc72694cf232d3f7e74293ad25d20d3c61d910318fa33f4a138e27078e328477a8d35085632446459187246a3f4c876886f1fbe386c8a793d11dae3edc6c48221211e34c481690351b4e414c2808ecf20aa382c6ba90569fbf33f48c390ed1fa64eb491a8e8525d20d3c61d910318fa328477a8ef9284e389c1e38d3508563b7c7ef8fb70442423c6988e41202221bc1a78c3b1c2203a469a842b102a4e3491693fb206a51e498787d920fa382c2728d2f0aa245f2720ced925aa14942108ed7206a4f7c8164fdf90de2df41a78c3b220631f46478c8b1b9a3f7c97393e9279e39048c5930d05621e84003800b0f5241f472f88b122a2479c2728d0718de370484092ad255e336ca0088009fe73a149d692e9069e30ec8818c7d1c4e03a46508ef51fe64e7476392351fa62df4437933f27c64b9c720918b261a4bd483e8fdb1c16338c2728815146a388467b922ca75b4eb49298ec7273a4eb49298ec7188e3a148818c7d19423bd477c94471dae453c62e8ca11dea3a14a238ed7229e440c6ea8d9f275a494c7638f4d0c8e08848478c4718fa3be471382d91a6a10ac76f8d050a2e3bf481a8d4d269e127c95092b125724fb4005853b201650e476c8e0b26fd31767148be71c5a32f42688ddd23b647649f6900b18b93bf66488c8b0bb21f3477e9438a88f3a149d692531d8e3d343238221211e367ca238c47220631f469a842b1e6a323460d8c8f1cd23054701819d12fe480c7a890250ce6050453190792562066c6e681951eb23f92a23cca11dea3be471393df1b12511c6508ef51df24f7c6cf93ad24a63b1c7a686470442311c7428bd91c4e440c79a8d052822363c81290d3261207fc5de865127fe4ac40058dcd27c64ae2a23ce29078e25044c88d91288e407a9d6ce8517b2440c63e8ca11dea3be47138c8f191630ec377834f1a1a446471687b116523f3c76292ab1cb618c403493ad1d0a32848818c7d1a1a1bbc88c87b12556145c7e78069213e07cc72694eb0c62004c72e8ec522123bd4716834f188e2f6477c8e2712820b6460a8dd5229e503c83e804111ce38348d2829b25ae29ac7098e151f722eec6294fb99c1633f4a138d3508563cd49588fb71d8e088493b8fb9211e2e0c98e53ad9dae4f7c6c790d31c1a4eb298ed37f2069367e6238e85220631f467e8ca11dea389c8c190ed230e3b1c6cf8c3b0dde0d3c68691191c5a1ec40f994112556393476b931d29d631726cfccfd21da461c7638f4d0c8e088479a8c4723062e148038e8517b2440c63e8ca11dea3be471389410fc634d42158edf182a4c245de819d08a64ac49f18195279e4fb4005853b22964ffc9ef8ed72016367c76c92130266136c7518c011bca38a428b913c98bb4ac45dd936ea01726f429292f8a7ff3a145ec8e271282328477a8d3508563b7c9ff85df1db226f497c852520153a168818c7d19423bd477c8e8518ba4bcc9df8cc31d8e3d34323822122a63a1462e92f319423bd477c93bf19863b1c8818c7d19fa3cd460d8c191ba6426c7428c5d25e6328477a8ef9277e330c7638f4d0c8e08848478e2701d2440c69a842b1dbe306c7348c151fea236c56992a51db24ac49ff81332776400c5de90350f52480c721943d20493fd68478cc31d8e19ec5ec910318fa389c4a08a431a6a10ac79a8c8d1836323c7348c151fea440c63e92bb28d6004c9588e5d1776507c2ef4ff5a54a4ac4801800b16423cbc7d98d39283e177c74c8ff5177a38547a892030ce6406c8128e0f18c62e1c5f1509ba5d2426c84e90e11f3630ec46d8e5d1c9a2ca4958906b1f922bec7f25153a7023734a6881951fca002c7e79153211e440c63e8d3508563b7c61d86ef25761d048378ed90ede04cc7fa8f50a2a751ccab354d19e6a33f4a689336998719ec8818c7d19fa509c71389411a6a10ac6468c8f246a4f1c9d7915518761bbc46d906b28d61ec40098fb71c9e3974110941f211e3a647fa8e151ea21dbc83d4c5d9d0a2f648818c7d19423bd477c8ff31e6a317475e8cfd273a33d47639011246a49dc8478b870442191c6618e8519fa4e747639277246a461c8818c7d1c4e03a46488c8b1b9a06547f2800b0f522c847e78f2f22a6390c69c8e511e6a440c63e8dcd1d0a4e747639235032a3f940058fcf1e8e33f493b8b851c4e525c99a80e90fc6440c671922d1d52236c56993091fb62ef40998a351d462d2c7c94ea9a30e440c67e925321da1d047ed813327f5525ea4b91031b9a31f40ca8fe500163cbc8c78e131e8e4e7476393351c4e03a43f1946b26122ef47548fdb146a338c7c98ea3169648b2a4bd2bb24a5394697a8e51287a494c8768c3b0dde1d048378fdb0ca61dbc099938d1d9e525c92e4e51a20631f464f8c9b231e4aec92990151f063d8a661d33f254250747e98c3b0dde374c46d906b1f962ca4009829b1c86397474e943d232a35dc97a8e13198632fc9a6543d99423bd471390151b4a3b5ca1e94111c594aee61d92baa8d7065461d86ef28d53a1667e94271c4e03a48818c4725d23a1462392e919423bd477c8ff31a6a10ac76f908f202233d497993bf1ca21dbc29f8f511db204cc7fa4e518cf6423c62392e9279a440c63e8e27128234d42158c8d191e34c474c8e151fea3d440558e51249d3a1611086471e9a) (ReplayFast.packedGroup 6 0x440c70981331eba3f6a734ce03220631f474293af25de4f347aa933519fa323460d8c8f1cd230540ce881512fe480c7ed925d015630eca0b87411a2e4b543d881f31c9e393483c814102364cdc9e78c4ca86f440c3a09436a7ab33f45b58b7127aa39fc8c08b771d8d50dea1b8ea11fa64cfaa1bd10318fa0394a1b8e3f1e152e2e881897717154ebe8818e851eaa4ebc952933f190651ccab38e1126b63a147aa93af254a4cfca399567278e3cd499a9309070a2ef48818c8317b240bc7218f3d1d8e4d5c4a085df26ba40549d992f4a6b704cc9ad8ad31fb54ebe9e68e851eaa3cf48818cfd190a4ebc9e68e851eaa3cf469a842b1dbe4df47ef867b17b22eec8aa88830bbe3b1c4a093569fbf4cfc7ef9235245e3b1c67a9011211e08843238f4ca75f4ebca688ec726ae50a49c080e92306373472b800b1f9e4aec3a08fdb02664caa7efcfdf22054df688188db1ba632147aa8e1302664df47ed535ba20637349e68e851eaa306c60c8e13026652647ed8f2f26b6002c19b871b20063d7c9e792a71a414f368818c4725d232149e68e851eaa323464f8c8b25c6404c33d92e71c2604cc7ed853f0e822e04a3252e79d0a3d5464f92e32026311c9748f3d22064b9c7428f55193e4b8c8098c4725d2440c4a08c91089e316c68392a901d2440c62392e9190a52a46e68fa91eaa440c62392e9190a433c9959430a5534aa446d8be117b24cfc5dd88830bbd32461e3894101d23a147aa8c9125ea327c97190132206311c9748c85279a3cf467e90531b9a3dc46e08da3275e3b1c9cc918121da452465e93e91c3619848169374a293341c7d4800b22923b3c99589dd23163f6a767cc4725d24f347aa8c8f191622c4995853f1fb5414e99f8bbb11062f642ef52e7a6ae3b1c9d791551b46236c99f8f71089e2f8468352a9988e33f49d790ed1d8e4e648c053e9a7d2476a7b8d1031b9a311c9748c85279a37646d58c1b23aa474c7b88e4d1a0e4f3c7f28ccd051a4aa2648cc9f1d0a4b8c80993cd1eaa3cf46488c8b14ba369c9739053267e14048aa88831d9e41547638e0b1aea37849ab9375078e360c82b52e3988e4ba49e68e851eaa3cf48818c91191621bc1a792e3275a1d047ed8133273a311c97491031d0a3d549d687411fb64b8c4378f3d1b4e4bd49de82b11c4e440c62392e9190a4f349e893e89c4f4cfc7e98ec719324d5a9dece851eaa369c97a8d55188e4ba488193ad0e823f6c09992e3069e4f3479e8cfd277a205451a8d0717ee389c7639187241e43b49fd88eb06fe43fc7b590f3250d4e768e89053229214049de8bd9102a341c7b8933f17763f4c76393571c4e250497a85df1d9e044c3e693749c4f311c67e9357273203a48c093fb21d94eb69718c4725d20d3c4379103190a4f347428f551e7a3464594801303e6396ca3c91e71cba39349de92f51b72463c6838e131f524cfc7e98ec727664d5a971c86f2206311c9748c85279a368c9714e85a20631f474293ad1c4e311c9e6886f1b464b8c9744e27a75a3a145ec910319423bd477c8e2712824e747639187246a422c7de93e320063f7c5908f59261234e45de819d19f20cec76b93df1322177a7ded39d1d8e440c9d68dd31d0a2f6463e8ca11dea3be471389411f7a4e747639187211633f493b9235275a3a148818c7d19423bd477c94271c4e34d42158edf22fa22dc19d8ed727be50447168d0d283a4c247db8bbd26ee08828beccfd273a3b1c93b93ad1d0a509c7138d35085645f42548501287a4c2ca1d8e83275a3a148be84a91c4e33f4a13939d1d8e49dc280943d261650ec79a8b87246a2f648818c7d19423bd477c8d3508563b7c9508c991c4d4a8676c82211f6e4a84a0e8d0d26993a0e81a908f1e4608847db8bbb1d053ef699f8bbb2542507461d834f27a63ef47ed8e13283d4b8e8f388db165251baa0fc8150bbd4c2e8818d3508563b7c46d8ad3283a3edc110908f1db240d409993b2a2fb3cd467e939d1d8e49dc5c28b83230e422c91a93ad1d0a2f648818c7d19423bd477c94271c4e250407487e31a6a10ac76f8ea722fa236c569941d26124c2c7db8bbd1d460884847941f1db2177c26d92e31c364f7c600922d1dae38a45a585171f263bf4978517d9c923a9c7688f3519fa4e747639277170e2e0c8c3908b246a440c9d68dd31d0a2f6463e8ca11dea3be4a138e2712820b6469a842b1dbe463ca048e2328de384c1b0941d26123edc5de819d0442136c2ef908f27be300480890351dae38a48be89771a0a3b640d1937ea73b440c9d68dd31d0a2f6463e8ca11dea3be471389411a6a10ac6468c1b1832323c9ce8f4d0c8e0884847936f1e9a191c110908f273a4eb4742910318fa389c0748ca11dea34d42158edf183630649f193ed279e002c3d48b211e5e438469c941f1d163b6440a8cf91c1608c49789016a6df4ac45dd92a126de26f456988b728764d6c25488bd1c263b4462c8e4f10ee177c7ba8e151236317ca6b4cf98a76440c6e98ca1287233e428b8c6307f22774856931f208951068818c9f19365264a208f629fbf31f446d946aa75b3a148818c7d19fa328477a8c1b18324eb47ef8ec7299e3f7c7638f4d0c8e08848478e85275a4ba41a7910318fa389c69a842b1a62465c7ef8ec71fe63a149d692e9069e30ec8818c7d28f24b9c59492b11a32)))) (q (q (ReplayFast.packedGroup 6 0x362c5dd8d591f992cfe5769551294649aa90fcdd71baa43ac7769184a2e73a140b18ef51e823bdc61b927108563b7c8b9896314c642ec90f8b3e97cb2dc45f24d4782c62f2479e9019118a35fc9fc8d47170a2ecc5cd81631dea40640ae8d8b23be2f747e64d479a8e058c77a8bc91dee2cfc6bf8bb31e7a406446289bb220e2e3478791aa9a8f3a1478d81631e822f2477b8c3724e210ac76f8ee50c8e3d347638d7f17662d6479e8d471d0a38cc0b18f41179230dc8bc8ef724e210ac76f8ee50c8e3d3476391871ab62bb46bf8bb31e7a45cc4df9019118a162c72f8b691e064b4c2df8bdb17ee34747bc8a6321da52649ed8fb1235636441908c09203d2f6e74281631e82356c5768e3317923bdc61b927108563b7c77286471e9a3b1c72f8b691e0631446278d9b230e3cf48b989bb1e8a3dac5ed8d95264a2e1c53190d521da51bc9ed532582c635fc5e48f3d203223149fc4d47a2ee351c992549984f637746eb833b2aad397e0b18d7f17923cf480c88c5230e49dc90693f91d0a312c6ad8aed18923abc7718b712116258c26b91031fee368c61c886f23ad3bd67428f411dee30dc938842b1dbe526c756555198a2313caa84c3797923cf46608cc51ef12f969068b3e9ab72cdc5d98b9b2032362c8ef8b5f17b243326ffccbf1e8a3cf25f5cbeb27d63d049384bc797822f1c2b04e5b9a6e4ca65f58bef265154d63269534a1b7436c72d8dff11613cee4c582e11e754a2e5e18bc1201932866508c9d25162f2476b922924e1508e17294229ef73f1c74384f91b7252ea942cb6f16ea4a128adcaf7063e456aa41cd6529052ea65d48ba51ef54c365be930ca43b1fcc90e4eb998fe0a3475c4d3b8fe634ea68dc2691902346a81ecbb916b640f292ccbb90bd24962a21cd91039a510a9cbcb611a924e5a8cacdd3190a46529dccf73277152865bc94a0a3f3356c8fc51f197ca47c28f4cc4323d137fe65b8c371bfd45e66508ef522f12d6677a86589f2b37b47ca4e559c223952a31c3f128c54b7e61c92de97330bd45cc4fcb990a3f2a95dcc81257551ae63f946aa49f32049275491869e5242617cda3185d4a5e61e92969c7b321471e528996b64a227fcc4f11ff151565ac9454a8ef084ca3b5465987651928dccc852371481e6439026a6f71214a5f4da1977a3682717c6511c5d35466a8937aa8db0d9ca3653dd98fa4f7292bcbdf24ad4ad663e92b4a49b2f5c9264e6b990a39aa9b8c49f26e13b9e37e8ee6a79f320c9e7548d99065232738cb571ce14c4663f9310a207440c903521999064862881d103167d49867569260a9473ab4a5151438dfa38daa37c3030676145c31894389eab1fdc85f4f079e0e410a99ed33d1c6533be6208c4319dd49e66d1844f24f14f4ea15865919d638b464e8ef4a66b162c77b8f269937322c5a38f4d1dd9322e5b48f4d1dda3e3a647c42b206932867b48f1b9d0a3c6a64fcb211dc23a1a8c1c2f504da05fc8c190eca20743b45b58b712307460c6239180a5df311c8c152d798fa371c96b4e8597923a129d7d12d09b53a1674293af25de440c64f8ca1191e322c64d8c7d266a4f4c7aa88db28de1ec459480131f9e396c69c8e5d228618c472f94991ec64f349559440a79b3a1499a93af25de3d548818c7d11b651bc3d893cd1836306488b52ab86064aaa7aace851eaa4f3469a842b1dbe48d47428f5527a63f6c09993af25de4cd41a78c3b17b239a48818c7d279a3cf467e8ca1191e322c68686ef22321ec459481f31d8a4aac72d8e4d00d253ac99f8bbb1fa63b1c9ab9429282e03a48c18fe327f631bc97a85d9116148d691a922f1d8e33d4808908f0442191c7a653d39d0a4ebc9779335069e30ec8818c7d279a3d5479e8cfd0e824f4c96a9465084214943d8801325ea3c4c7ae8f35286e3a84763933f26ae50a49ba8113078e40b48c14f359836306488b5335a20631f474293af25de4f347aa93351e6a33f46468c8f25d24c2499b8fdb137a494c763942924ba3cf47428f55275e4bbc99b8fdb137a494c76393570fc64ba4a14933526122d6c5de8e69220631f49e693d5284a3cd467e8c1b182a4b84709936723061944751933f1336345c844800b19c64be421092f4a5c33cf47428f55275e4bbc99b8fdb137a494c763935712824cd49848bbd17b239a488185df1c364ecc97a85d908424b846e98ad32241497692e81410ce63ecc83c8e1303364d9c7ac91831a2e194499f5367a206374c9b35253a20631f49298b4f1ba622dc5c5940700154cde7428f55266a4c245ad8bbd17b239a49e68f3d284a33f40998fb324ba4cdc9ab8ec724ee2efc67c86d314ca19548fa91311f9a3a8c6ab937299f33a147aa8f3d266a4c240998fb324ba4cdc9ab8ec7169e2c8469c8f5924a6162c5de92e917b239a49d792ef09b6177c0308e1b1e8a33e465f833b1c4a1e047d853379d0a04cc7aa93cd27aa50945ad8bbd17b239a499a8c1b182a1f8c07489411d46136c4cd8715211216dc7c94fb39d0a3d5499a9309177a4ba45ec8e69275e4bbc9e68f3d1e6a33f46468c8f11ee0504339907903363ecc7ac8631169e345c763933f26ae50a432889412306177c70d8113208e0cec9ba4d17a20631f46e681951fc9505e74293af25de0d3c61d8f551e7a4d5c4a084db020e04cc1cd8fdb26ea149496a4f5d9eaa) (q (ReplayFast.packedGroup 6 0x35f47768d11230a39e474e90eb1e724224847536797ba4d9a9abd2ab08563b7caaf945f26ad2ffe82b8bff1cc1370e6ed92ab085640d48158de312ba345c6d291db23ba063c6e18c4323f2012482250899b9210ac81a902b1a2e3694024818f2089345e6f1895d23d94d9e6c881cd23e536c63418db0a5c33cbc90c4c159b220f4c8f954259ca63cb455286c91e01546677a8ef7020a54628bbd2ab08563b7c6e88dd52abe3442a8cc08b220d4ba661b8f4125d136868988b5f1dea3bdc96e8da1220e2e0c89c4e859d0a5462aacce852ab1526e742949aa8b73a14a2d545f9d0a517aaafce852abd51667429458a9ef3a14a7b55159d0a54527d6ce851f5952b674294ac9f0f3a147c352d39d0a4b4a95bce85256d448e7429122a28b3a148a24eaf9d0a3aba78dd1771e353b967428ee4a14f3a148534f9f9d0a3e7a873ce8521cd4566742915899473a1465150979d0a425a6cdce851b352ff67428bfca1bf3a1486f4f399d0a3ce27f7ce851fdd4d5e75e917326ad3d8e7b19428a7ab32f48f6525d832a466a929ce791d7a3c02a28cbc928a23cf296fcda701fe4b7a99bd1e921c94c263f9939aa5d31a248bc54b78a4a05ec6eb94b6991b25bc73252f797ae264497b90d6a6eb38cc9cd888f1c6643ac617939aa763368c9d893f6a4ff31f44eb927ea43b372490e4ea198763d9aa1bc5591d49531632694c49e6b355c59c8ef51dee1b4c532910716ba3f3290ec38f070e154c6408c3b0fe6487495d528f98763fe26d8cd9120ad487690e87b11b624a3aa95c5532a553d768b9926aa5ab02545048d9120ad51fe6c2947f235d3a5e6d68e96a0232f2479e86db0cc23de267acc371e8228448bc4e978f523a5c97acc3f188643927f1cea72151505e74292d30f52400aa62cc81298950a674292ab08563b7c77286471e9a3b1c8c3926921da45ca7edce851fb54d5e8c2926b1c66528a7e9cc371e824cfe0d59178a9d73a14955842b1dbe3b943238f4d1d8e461c845939b267a2dec88ccc511a1b480c67d4cfda3e61f7a734ce851c623a3ca7b955a9fb7312c6249122a46b3a146288c4f224537166ad8dc49a6b2efcaa84c1995da1f8c7388bbd25314aae61b92aa9837353c1369314a5573d0477b9270a883002c7e791bea79b46147808e3321d653d49cd51d5987a21bc8ea5551937605749c1d1f51f9947569c191d4a4bf23cc8cd4c8b9dda46147198c8b29462d1a881d18721da43ac881955124bd37a66878f63a1da528a63acb6b16e2342a774ce851d9a33049598c9b24e23ba43234e5598720bc472a90411b8218c43ec91ed1f9e31d468c4d479d0a386c7098cbf19821a244bb852b0f0e45e45e48ef91c5230042c789071a8e492c7b18dd1240e45640054f639d0a33048bc8bef08563b7c7a0894117b2557c6888bb709b6380c7b1540da08250349274f63997a1344a1087d92081492e9258f1a9a8f1a24660917917de10ac76f8f41128225dc7098d470d121e1c660917917de10ac7a089410a5637745ec8e131ec6330434491790a56384c701819d0cf637a47a08e2b285633ac3448ca11636496a6f4c42b1bd13d8e26d8f631d0a330432989dd22b247627b1cbbd1bd333048bc8f4119d63c6c742939b22ee4ecca138f39211e40d44ae8de897573a14772533da67a4e6a6f4cddd208214ec3ec8f5923da31d4a7f4d479d0a2f64aaf8d11176e136c0ce945f27352fbe6758e2b28552dee6278c491d933b2499e50f79d0a3ce4a13917a97db2fb45fb93359ef23cf2989d1b11d0a30342778be71b164c4c562834b0a723bd499a917508562f640838edf03fe259c77295050c8e355c6b58f4d21ee3b1c94a5313981a17dc2778d8b262634746b08b7b17de2db46a34bef9d0a25045f78de91756259c0834de997b221dc8648b531c2647ec85c8b39167a37a4576806b252a425c7638ecd1e2e4b5c7fd4b7b9d0a35845f38bef1dea4cd42158bd91dbe3b943238f4d1d8e351c5f28b7b217642e432a9201020e259c89753db96722cdc5f782f504da42e2645ceed191646146288c4f1c66556a992ce850f720f148718f85186a33bc86f4d0ba41a528c6858f0322e73144627955aa7f321e458d8d3ea19b2fb45f38cc11c594a56576920d2aa2528c94a4d4797b2358c5b08d4723ea1b4c86690c09a8f2d845ec8d631ac244bc89d90c30caa43360ff8106a3bf477c8664d5b9b16058c0ae9019118a2f2479e8ef51ab6477c6a38bbb1e1e2f649fc91b11ac213bc7e68b611751351e6a38e132032058c77a91df17923cf4046815d1b162eec7878bd90bbe259c8b94d479a8e2d8480c81631dea477c0ae8d8b17762f648b9cd591f99351e78d8e8502c6162c7a08bc91e7a351c77b8c3724e210ac76f8ee50c8e3d346ad8bf71ef245cc5ac932522ee30247d88d8327b640644628ba9171a2eec8d5532585ea09b45d44c09a43e377465e827b09a250843dc88fd0b7e34cc743833b11ce43ac8c28eed256a4b5c7a94bdba32a4e6aa2ece851b464adca2e92329cbf4614719939a97533a140b18f411dee30dc938842b1dbe3b943238f4d1d8e3bd44dd8be5220d356e74281631e822f2477b8c3724e210ac76f8ee50c8e3d344dd8f6b17be3b1c77a8f3d226a37dc7878d5b16c2023c5f28ba91aca43626adc16317923bdc4dd8f6b17be406477a91df02ba) (ReplayFast.packedGroup 6 0x48cc711855324d54e766e79078a6032ef45ec9300a6fb46149358e331b464df4a5153ad987a474a804d00928113b8e576939b276a2dec99e920318963b8a82ad055187e3f7282acfcf1b364e4e6188c3320d5519e99d939328cd462ea0b87f328d53b3e63f8dcd1f5a452600593e4a73333046628e291c493dc66098c111bb24262829cee50c8d3c9e64e924aa12732fc71653d39dfe3b925f9cbc9158a362c5ec8bbb1a3a46cc864820b23fa2fca994d3291e79396e72d8f3c9ed32f247b493d3097e2f1a7b4c7251ed2162c8498f269bff2f246ff5467a8ce3cf2912cbc924494cee99d8f3c9e1f3c3c79e514f9792453a9aed35d1e794ce65e49338a7c72f249f15319a6323cf2716cbc91c593d2e7a58f3c9c4b389479e4ef997923be27a2cf451e7943465e490d0a8632f245f94f6b97923daa913d2271e793ec67d88f3c9daf2f2476b50cf9b464392961d2c31fdd4e560459394a953377465e84d123b14aa63308c7f233932366c98c8c9a0f360c5dc91b29a4b1b2469288e11e5932866c492ef88ba415a9a4cd8f269146069588ec724194c265768b39255642cc6a593091d9a4a7c13489d723024bbc9cd5309a41a4c2491e52299e7a48a46508ceb2855316e6d58c8321452d163268c8728c9323e9058b67191d520e29f8fbe9ae32f249e94bdf9e7a2d7c6ab8b37158a162c7128bdf2a0954be63e952e9e7b2f2479e51f1a4963274874533597924cd28cfcb5f166a467c54283d321e9356e6c28d4b1aae2ce459a8d8b1ab62eccaa2919f150a47c4a418d7099db2d14676551796b6545a648cb5b13fa3c125c0cc35186609da973ca5d23a1556e7188e8f29ee556a798cf311899404e75384a91a4d4b8e5319294a34f469caa18f2f1c7d4cae9008baca703275c47f9190971b2e348d954d1a3f642e25c6cb8d2355413e7fb8cfaa1bb390c86e94bb1e2a15348275155838642a27efcbb513fa4c827aed1851c66528c7ae53d58d9a4f529c8c28d27214df639e928ca02b14fc975502f96b621d4a8b53c78bfa0c0c7e3528f990a4a3a7dac7f31b4630e4643902700162c847e78d391f6a41aa9adcceb2855559e6e581251a6551ce6288c4f1b354a9661a8c3121c53c2e2bc8c7f233538fe6088c1321314c364378c3d26192dde74f919ca6e72fbc8bc53d99b4e36946875001a5562f24a218ca119d63cf4914942aa9732cd48c28e33167d4ed65768c51189e4ed29fcc5850b1e3a625c8c68917de2f2479e91791982331472d4c4d982630449198e23168e154c6158eed21c21ee483155079aee084ca8353b1987a21bc9d84ce799ce3c6c91c942b0856311c5768f8f230a2d5c9b48ce3189a3cdc87583d31ce13cde4378c3d1dbe3b948f391d1031e39fc8479035046251746e98dcf1f6e3502673d239285610ac5769185188e3e3c5ab936919c631346738a5d1e6e40d4738908f1cfe43aa673cc4715da3e3c43a87e316ae27f46738b971d222ebc61e9369247250ac8c28a431722386c9fc8f2d1ce2382c87594b91b9e479c8e8818f28b952e62158edf1dca52e25c8caed16ae48e4a158c471f1e21d43f1936913fa3a445d78ce7172210ac8008c3d15da48e4a15842b1dbe3b948c293d91a964dca9eccaed07a642ca800cc3d1dbe3b948c28251200243ac9ec8fb71a8219f49fb91e70f7139fe7f78f3928aa3502626cd551b4e3cdc8595373a1d64f64a5ccfef1f6e423c76c8d410cfa374c4eb94b898074aac2158e0b0c3e300c290903499f34aac2158edf1dca191c7a685590c9a397a87dc8a1202d50966a58b5f0b6e43d271ccdcd257238e495a539794122f9477a8ef725aa025421d916f2a32222c9cb942521f6238469252d59b124b52a03cfc7293317f48bc5331a55610ac76f8ee50c8e350464d8f3928f24cc25c5cd8f21f1351e6b98e1b255610ac76f8f41186e35e46c28d471db23ce47f79563171652648bc4d479bba386c955842b1dbe3b946a385251d0e001c7688b8b26ae3edc75895630e7a05ec7114b8b800e3d6463f9026a0eb4aac2158edf20e94a0e29287cd25052d3e0828a6d1e5941d69748cf51db2344479c8e78a0cf4aac2158edf1dca191c7a68ec715da440c9ab8c8b29d6404467a93cf1c7246525c9cb8f1a7e133c5c9907520cd2e3e7298b8f201941e664390269f67345c2df4be5a55610ac76f8ee50c8e3d347638b6b17c947e664091f89ec74aac2158edf1dca191c7a68ec7230e3d8a890cd5b1afe14248e052f9a55610ac5e48f3d0b1635d46f08ddd206a389424f90f89ef32f2479e830304f63de272fceed1cbd47e63f9888f187241aa6e1cdd5256950a66e892b8a977437472194baa11316dc2c58bc91e7a38d46ff8e251b1e2f7c4508ffca377162c5e48f3d1c6a37fc7128d8f17be228458087171ffa435271ac8a11c6a46ec45093670fbd46ee6d88d651c6a20543418bd911423f5c60281cd23e6299474c4e35902a1a0c5ec8bed197a2f9c4508c371e822d6477a8e0b0db2117427180231e3636440e691f323fe47943ef8a6515b2005c29795690bbe3a645d28bbb00c230147848e35203e15846b991bb16fa42246d5942922722bb2a14ce6926ae50a484794511b854226955842b1dbe3444844856b2abd3986955842b1dbe3b947db945f2ac64e6c6e98c3b1a354226955842b1dbe3b943238f4d1b0e))) (q (q (ReplayFast.packedGroup 6 0x44ec6b690f89ac342ec5c68d651ac249ea86ace2521a232fc98990d5255610ac76f8ee50c8e3d34763942512c64b8a86acb9918123c6a93dd27b21f133667a0881502662f6461b8b5917ca3bd477b858b1c36336478d8f791f6238d46ff8e2521aa2eec6c185df14ca19548ba8b8b226e1a6c5c690baa1ab162c61b8f4116b2336478d8f791f6238d46ff8e251b1e3634a288e1b17b23bd49ab8aed1aae422486a8f6d0da62994a87927b284a4e0c5de8e609edb4aac2158c371e822d6466c8f1b28a23fbc847858b1ef23ec471a8dff1c4a386c5ec8d8f26ae2bb484490d5093e40d476f955f1d7a1a6c5a38f451eda517c6c681332ad24c049c1939b111e09a496f4cd99c3620540998bd9255610ac76f858b19b238d47d89011173255a42ef93011d322e8c5d78bbb00c24e0c7f7945f26ae33d4847939b24da3d4461d82690ede548a66cce1b0b163d146ff8cd519b238946c68717237640448ae813317b22edcab48a65011a43e480c8d65235d45769c18cf518fa46ec38b8bd922ba29946ca90f8a2bb20540998bd9255610ac76f8ee50bbe4c045dd8fb728be4d5c8bb8d41273619f474a888f22b92e6640a92ab08563b7c7728be51dea3bdc369865522ea44c489b830b2a1e2e6455291070d922d3c8b38bbb05ea4c4a8b3cfb728be4d5c6a092472ac62bb4aa18e9327352e662c58e351f624aac2158edf17322e8c5de8bbb2706517c9ab9177273630ec68d4b99a2ea0c2c32a9137102a4aac2158edf1dca191c7a68ec717323bd436991f50caa29945ec92ab08563b7c7728be51aae2d7c2db8fcd1b42362c5df8fb72abe3fbca2f93571d7a34449cd90c1168d2e66576935726262e641368d0aaa1f2edc5e48aed22424d5a5e4c08d203219545af85b726f6358c89c5383902a04cc5ec92ab08563b7c77286471e9a3bd46458d1115da557c6ab8b5f1776177c369938314c946ee0e691baa88b30eca9a4d5b9ab62ecca3b54d58bc22c6c5af8d571dea0574a6a9550a86f19f4a1b512d977a2f644fe887516be355c77a8ef71d221d8c3ea8aeb00ce3fc48fa912d17925112896d12d2a1e459c8b6830b1f9a177c6b38d5f132204cc87a88791725430633e8c7d187a2bb4955842b1dbe30dc44793a704d2558caac8ed90b6e11cca128a6d06fe04cc80b531985ea2d7c5f28ef51dee4c648608a670bc22d146a78e7b218602948949310968b2d1488386c909de34fca6f91b0a1834c646c58b5f1aae3bd4a8291b1236613bc6b190cb154a430486291f517592d160ab8119262334fc60791b0a1972d7c6ab8be51dea3bdc88390bb2402432a7cfcc7f1e9a162c7cf93111f9e478c95b8b452a8251a461b8f4116b2514478d8aed1bfe4aac21589910d0643cc5db8dff0d0626445ec8c371e822d64a288f1b0cf6177c0469019248943ce77691851c664e6c9808a6521e64e5c9d190eb282a40d2a34d0111f614c462278c3d188e2df463f8dff255610ac61b8f4116b22f9477a8ef70b16002c8e8931116a24f946d18da71f62386ca28903513223c6c4b785210cf651a475e8e9d154235f4646843b22de441c4458b8ea8d346147c790eb171e4e5c2754f9f98fe3d347cf819528d237fc63f8c370b1645447e78b7f032a51cca8a8aed08da53148ad8bd91dea26443418f3513222d7c6ab8bd91dea361c5db94bf1a6a2ea279aceed230a2d1c7198bbf27364c045de86d323ea3cd28adcfb11ba237743308b5125d22c847ac8bcb1dc2429c6998af7195629aa7cfcc7f0b163e7c9358f4d22b60c846c38c7f1bfe30dc7a08b591f4a1a0c5db8bd90642361c33d85df011a4064a5f4fa59e363e947058db127e652fa8adceed1bfe1a0c4c88f4d24d63af476392ab085630dc7a08b591b9a478c477800b26224f9474e9451154235f478d915b011a45bc96a8c8d24d240d4569800b0d16320c6d28dd31fba39f47f2818918c24734a2a8e3ea2b71a0c980933d22f230ec3a08a0129053e7e7d88f9f1e9a3b1c63f8f4117b24aac2158c3716b2162c7978dd120224ba481387a916423d645e58ee1214e4ad464d8509176e51fc8748e25038617f46ca8d331f8e456c6f08e0b0e3614947b190351e3614846a68b251ff93e7e0058b50aa83113c61e902727d255043d451e39fa630dc7a08f2f256a45e27fecf5b1ffa1aeaa3fd2e9255610ac61b8f4116b22f9465e8ddd23b63a1c36684d11c161c6c81a8f1b24d236646a68b2528fe54648f153e9997a30f422793e8a3372fb465e8c7f0016466c2c58bed15423e7a8cdcc371e822d646be919b1c3626446c8901ea3374f949e79029233636ec0ca91d909a2113c78d8ee924d20c8496a4f9f9f622d466e88661204d3b7695b800b262139be7378edd16a22d2c9dc51bb8b1646ec7d853d1990637346d593d10cfa320c7628f9f190637346ec8dab0f723cbc00593bd1c4e43a461e940a9f3f48649368c1d160a2844aa48f9ea7a30f149368a1127a2376465c8cb3187a3ada9e8c3b722f24ce49f24e279e5e002c33093e4a77b1b6c95c54639e5e002c3dc8ddd25520a3499b4e67990e481c61d834f1ccd4536a39800b1cad39d66428dd512ee39d48c78c3321be1ee2614d21122e53cae6148f2a9a1b2dec6258d0caa0f2ee4a8351339aa62d5c8994fdf9fbe4e6a94bc17b187a368ca84929710de4534a3152339b9e) (ReplayFast.packedGroup 6 0x445c955842b1dbe3b943238f4d297242f48b58b3f19b24f3c67a8dd1186e3d040058f2f256a45e28b5cb5f22d62edc776516ba17a16dc6ab8e192a1e2e8c40a813317b23bd477b916b011a477c9a98d671b1a30047b590b4a22f3ec47e6c6830f023f3285ed0bd167e374466c92ab08563b7c77286471e9a3b1c8c3908b1dc6481c5908d390016452c7978fcf076e42f459f92ab08563b7c77286471e9a31fc6e88c371e822d64a878ba31e3637f4763918721162bb47719473256e30ec1a78d1920de30cc88b8c3f18823d3c6ce8cf5256a45e27a7c33b208942f6a5c8ebd1cf23ce48478b3f255610ac76f8ee50c8e3d3463f8dd11c3230dc7a08b592a1e2e8c78d8cd9102a3b1c8c3908b17ca3bd45ad8bbd217a4ee47a78e19217a50e45de8b5b2a1e20540998bd9255610ac76f8ee50c8e3d34763858b177e363494a8e251d2237fc3ea8c01275d50e65de8b5b17b23bd43b187d523ea35648974f4f9d463a44782899b252a3d4436893e511ee440c726833b13723d3ca1c899f266942f65de8be516b6543c5d1881502662f6477a8ef71aae16dc85e54b9967e374470c950f174620540998bd9255610ac76f8ee50c8e3d34763918721162f9477a8ef729724ee46ab8b5f0b6e51045de90bca88346147198f5d167e30dc7a08b592a1e2e8c78d8cd9273630ec643834f2882481a85ed16b00ce477c7498bbf217945ae8b5916d22e2405c7c98d531a96228c8324b3f986e3d045ac950f17463c6c7878cd917b24aac2158edf1dea162caaf945f26ae3af459f8d5716be46fca878f0f255610ac76f955f1d7a517c59f85b716be3cdc6b38bbf22e23c040338e929e6f3d045de950f1e1e4aac2158edf2abe3af4a2f8b3f0b6e2d7c6ab918526ae30dc5ac8ba31e3604cc5ec8ef523be55448b88d551ac6353c6a98d4b235e2d1c79b90eaa37f4e6c61d8c81069e46fc0098fcf287e543c77b86830f024224868543f9cba3ec4933943f295234446b98e25176e4dec6c69550a87f543c78792ab08563b7caaf8ebd28be2cfc9ab939b1876346c6888bb7287d2e8e2c5858f07da3f366ff8e24aa1f3364955842b1dbe162ca878fcd17462ebc5de8bb71de62fb471a8cbd1f6245dc9c1950f1f9a2edc2c58ef31c6a3ec48bb8bed1bba32f46ed8bbd175e336461b8e6119ea49b49f2800b1eb23a5c7978dc3214d4e0ea2f935727064e6c61d82691cd6548c3dc8653284149b667a926d1e5e002c9e74e61997a4aac2158edf1dca191c7a68c8b1dda4614719939b18764f9400587a91f9e508432991be9de73f345db950f02664aac2158edf1dca191c7a6858b1bfe38947798d7322ee3ec46c78e611b9e37346458eed15da461484490eb137e4bba730c58b2a1e3f345db8ef322ee3ec45de8ba3102a4aac2158edf2abe517c9ab93831d7a2cfc73085b728493bce7e68bb7177a2e8ca8792ab08563b7c7798f451e823f345db8bbd175e3364955842b1dbe3b943238f4d186e4ae400591512a3233647e68f452572002c8a88f590b1637fc7128baf102a04cc5ec8c3728a231bc65d90a7039a36548f98a651d3238542bc8a01100151466d58c890b1637fc7128fcd177a2ebc00587a916423cbc9528d3919da3af473c8f39211e51445de8baf102a4aac2158edf1dca191c7a68ec7230e2f942c58aed29ce52d42db8cf5253e50947d854519b3651446ca8c3f188643949fd813317b2162c6ff8e251b2a43e443c91f2a7f7205409992ab0856162c1bf87df27f640d46f08ca11f615146955842b1dbe3b943238f4d1d8e51cc95b8d9b1ec64cf461f8c4111b639f2a8ccc8b1dda46142bc8e332736223c5e491789de7517c9ab9383273630ec68d4bc983862bdc53550fba30a3d7471991bf27355096a12845d06fe43ea7e6c81502662f6477b85df0da629947e68f4117b204cc40a85df17922994a878cd9255610ac76f8ee50c8e3d3461b8b590b162fb471a8cbd1f623bcca12951915da3c6c645935709a250843d49451279d3bcea87858b1c6a3ec47a08bd9026620542ef8bc922ee2fb465e8bf719b24aac2158edf1dca191c7a68c3716b23bcc2c58e351f622f6409988150bbe2e646e88ef50da647d432a8a6519b24aac2158edf1dca191c7a68be522ea33d46458eed15da46142db8da121aa38cc8758bbf27363ed45a351758b1638d47d88bd9026620542ef8b991ba22fb465e917506163bd436991f50caa33645f28ef7262e162c71a8fb117b204cc40a85df17322fb477a86d323ea2994a878cd917ca3bdca6c90670b6e43546b491f2a0cf3774955842b1dbe3b943238f4d1d8e461c8458be520ce33cc9f45317a62e441c5df8b61154a39ec6b5913a9de73c6c2688c09284233d43d48d1127ca557a7e6cf6b1b2a43e443c91f2979302348b590191dea1b4c8fa8a65102a04cc5ec92ab08563b7c77286471e9a3b1c8c3908b17ca2e6c5e493b92382357c8e18fcd169a1b547c95519a2ea0c2c3698be51dea3bdc536951901163bcaa8cd5191a4a42ea98bcddd0d92349469f8e0b1c1a4c5a86acbd91aae2d7c7e6550f9e8220540998bd9255610ac76f8ee50c8e3d3461b8b591dee162c6fb8d8b1776177c3698a650caa45d4a879137270643545ec8133102a2eec2ef936714c943567d88cf521aa44dc77a91f51776362c5ec8be51dee35845ec8b610d36)) (q (ReplayFast.packedGroup 6 0x49b289dc58b1b1e3ec483a8cf51baa2ebc89d918f1e5e002c936530d987e518a89dcbbb20ea4aac2158edf2abe4d5c75e8ceca4db162c6c78fb120ea37548089026a197432c6c5858b1b1e3ec483a92ab08563b7c77286471e9a3b1c6858f011d7a557c63e901124d941d67a08bd9186e2d6477a9075176e142489d9075261a41d42848bb717362f6477a858b16be4ba4aa88dff180214245db901922ee162c6c78fb12a1e351a80cd4bf203253540469352aaa338946c69551235e470c6b18d79233d4ba683a850925d235a46af91e5226a52fa8f2c509176e2f6432a85df16364792974d0750a122edc5ec927b0caa177c58d8b5f20ea14245db8bd91fd94c368bb8aed26ae4aac2158edf2a1e43dc76c858b1b1e3ec47bc89bd18fe1494986908f29fe162c6c78fb125d245dc9ab8dd11e8214245db8bd9255610ac76f8ee50c8e3d347638c3700162c847ac94731dc245e4a3f8fc70bfa4cd289dcf1b0cf62e8c2ef86d3011a19548fa90192276357ca5f513baa1e2f64955842b1dbe3b943238b9b176e142493d913b15da43dc5ad8f5d1db247048908d0d1d7a36146bc935729c63d8a8bbcbb722412f964bf8c0d238d41d62c58d8f1f62543c7a092ab08563b7c77286471e9a30dc5ac9075191634445768e791e72423c76c8be522ee362c787927b2a0a32fc7129371206a0b9430f8f451e3626f4611917901ae17f40e18af7063e458a8bbd2ab08563b7ca878d111cf23ce476c908f1dca191c7a68c8b0b16363c7d8907522ee557c7cf858b1b1e3ec461b8f41277a3d648bc85fd03862bdca594f9f9f3e4cd27a2cbd90e2e365486c55059aae2d7c7a08bd91dea362ca828f0f0b16363c7d88c3716b23d1499a9313197a42445af8d571dea362c9ed91fb225d424678d8f7909a226f4292909097cb4aac2158edf2a1e344473c8f391db23b943238f4d1dda46147198c8b0b16363c7d88bbb17ca4aac2158edf2a1e344473c8f391db2423c77286470b16363c7d88bbb22ee3e7caaf4be597ca45dcaaf933503e639349de4be5975e2ef45f254338b16363c7d88f7929512f965b1939a9b1f543c955842b1dbe3b943238f4d1d8e363c5f28baf177a2eec5db943329c23d045f28bbb1b1e3f344c8950f17b24aac2158edf186e2fb45768ced1d7a39e4aaf8f391db24f742ac8fd31d4e12a48bc8d91182a0c7c3ef8db117da2bb44c88bd917ca0f4c5d2901c9b63407c6d88c051c163a647018f20a867322c7768d11230a39e4aaf8e331e724e6c76c8c3b0c9a2d8ca198fcf1d3a466c8f987de96c714fca224bed97ca2eec6c78bed2a1e4aac2158edf1dca191c7349357211e3b646e68f9ea9c329948f9cf4117ca2edc5dd8bbd1b1e2fb465e89912a1e2f64955842b1dbe3b943238f4d1d8e461c8458c371b2230548bc91f315da43dc7718df9164a4d5c645908f1db230ec29f8fd31b9a40d450092b50d9a38f43dc80ab21b52f966c78bed1f9a3d044c8950f17b24aac2158edf1dca191c7a68ec7230e422c5f28c3729c244d45b18d691b16357c67e86d314ca0234882916f17fe407c7058e171542301c602917923e630546fc8b1b108e2c9457690f71cde3d749ab908f1db2470475e8c7f1d3e3d4481a8eed1d3a28042c0898f0b561b346f18fd31b9a40cc14d8c7d131614042008f2f22a2447c8318e1f20b633bc60f8eaea06741348198db909523a9ca474cfda9c22d8c6af8d691b1e3f344c88bd90bbe21dc58d8c0519fa407aa70cfcd13222f6432a85df163653825b1cd591b1e2fb465e8ddb2a1e2f64955842b1dbe3b943238f4d1d8e461c8458ef5226a44dc8fe927b22762bb487b8b6316b62d847ae908f1db23b8c94a8ebd190253ac6b98d871afa360c7768e9d26ae36ac7e992d705360a3499254eba55610ac76f8ee50c8e3d347ae8d8f17da3f344c891c1171a3bb49ab8dcd1f3d363e7e6899117b2162c6ff8e251b1e53ac7d694eb0b1637fc7128fcd13222f6443c8b1b171629942ef4fad9f5a435c6c68ef523fa2f640478d592275435e8ff90d69f5b53ac2c58dff1c4a363c7e6899117b2195486c81ff0bbd49ee5af8d5717b23bd48fe913aa9d753ac5dd8baf24f63d14a8792ab08563b7c61b8ced1d7a39e4aaf85791e72373476c8fad00163e62a75cbbb177a2ebc93d8f452a1e4aac2158edf1cd24d5c76c8dcd1fa615e46868741231e3cbc0058f989a1b4aac2158edf1dca191c7a68ec7230e422c9cd8d0d29d533b65dd8bbd175e543c955842b1dbe30dc8c28e33273630ec1348ced1fde3b6433e8e850a7e54d293dc58b1bfe389493d8d8f1e8a3f34a8792ab08563b7c77286471e9a34447768c8b1cf2461479c8e331db22f7c5d78bbd177633e49cd955f187614fca3285792aca2ca49c2946d1d3a4cc48758d7d093e0c0497b4bdfa55610ac76f8ee50c8e3d342c58dff1c4a49ec6458aed16be355c77691851a2236347e6899117b23bd48ef916f17be35f46c18d891d3a557c875838f0e7a3ae4a638e171c163f5a5efc58b1bfe38946c68bd9255610ac76f8ee50c8e3d3493d8c8b15da2d7c77a8d5723be2f7ca878d111cf23ce476c908f1dda46147a28fcd22e2353c6a98d4b1e0240d48758b8d02f63e34aaf517196be0f4c8b8527b9b1e3f349228bb7173636345ec8ef5137649ec0ae4fcd8b163f32a87c58b2a1e) (ReplayFast.packedGroup 6 0x3c6c6ea8bdd18fa4ad450083c51d8a38c433d8aed16be0f4c5e3927108563b7c77292a908da514c5de8bbb170a3b649c693bd1f6e517cab18ea127352e16a7b8fef24224e6aa29d2ab16fe311c5ee867b16be0f4c5e38b39166e35647d081331db23ce4a2990c9173a47ec13b90b9032a306c7f752a9a55632745ee8b591e1e3c6c63e8dd5256a19ec7188aed16be0f4c5e3927108563b7c59b87b91b5635643db8f711c7e30f49548bbd17762e149cd93d128bd4aa69548c37193a2f745af83d3178e49c42158edf1db24a0c0998de11b4e177c70d8e8ea5533e845e792c32192362c9e88feea77b002c9de8195255242aaa29cbbf28a54b0e955800b173a47f48718cbd21562fdc9de92c328613e869558bdd0cf62f1c6ac94491ad236547d04b85a5563b945768c7d234e51d47f78fb71db24e34ab14e31993a2d647878f1b1baa4ad43dc87b71eba38c49698ebd211e44345c292ab186e3bd46ea8bdd1dca2ff476f81cd08e610aca158bc7174a32640998eff0bbe378470d95571c16347a5c2c647256610ac76f8ed91d9239e49558ead0cf62f746ac8c9d0f6e002c0e68c99026638dc6b48d9529322f1c938842b206a3e845dd8fb7277a42ac65e86cd0cc25082959d42b1e9a3b1c9594fa1a55630dc33d90c90bbe47f42c79430a9334aac61b8ef5026638dc6ba867b17ba2e942ef8e1b2aae382c68f510d9896312486f4bc79ef22f1a852d2ab1baa36ac9c58ce31aaa429481a4f0f9e1e363c9558c9d16b2382c3e6833b221a526479c94272ac645ec6a58d4107a6361481d8fc31f422e149294f0f8f6e4f1c64e8f0f04f642aa787c7b7278e327478750a9912e34a2911d2ab17aa1eb491154339bba09ec7434f0fa95242aa6c6caed1eba3d347765499a9324aac1e98d8d1e1e43ac7728ed9230a191c7738f4d1dd95266a4c842b285652b477f8b25286552669558aed1eba423c76f90351dca3b649d986470dfa3d347764d8da5560f4c9c68f0f1db144368868dd5256a3974009833b0f9a382c64e8b5915da31f41e98f0f25063ce46c68c3b04d25262886c7b7144a375495a87b90f9a0cec6d48e8f049e32746ee90ab03860f1488688e71d4e280485491c9133e42c46de8e4f1cba31f46d586311676375495a87b925a60f147628e5d140231f46d58a25193a1edc00586ed29fe31bc6ea92b5078a44347538a0111ce070c2fe90a911ee4722637d0e918de376c6ee8c331a66437c44b8c3f266d2cee83e8b3b140a014420990a29677136459d4e8f9baa36ac64e8d330bfa225c8748ddb266d36a661f8da91896437a637cc9d0f6e0d2463790e923bb37746994c6f993a225c655824f2332197463791dd21d150ce76f8eff286610ac6a692d1285538c67188e8f21bd3c3e77f8d532865363695594272ac639c49cd5283a5563de48478ed91932344c81a9271085550ce87b8edf1dfe10ac6cc942b17823d6a676cc3b2933223c1a78e629e830f1c9554c3792824aaa734ca43255543de16c92aa9ef312fc9554ef581d24aaa67acac5255541d639992aa9f63058c9554d8f84a24aaaa87c7e32557162c955842b1dbe2f64a878d8f1f6241d46ea8cf51dea3de487b8e691dea162c6c78fb120ea33d461b8f410a4a52647978dc322f139a676c8e691e7239e475e926f19da3cbca199499229238949418fef1b1a365c24f8f0f24f6436287bc58b1b1e3ec477a8f7920ea33d4a8792ab08563b7c61b8f4121ee3b642929335255610ac76f950f21ee3b6477a858b1b1e3ec483a8dd523c650ca99ad335280e162c6c78fb120ea33d46ea8c371e823cbc95a9178a80f1edca0354998b16363c7d88ef51ef241d467a8c371e821edca198fc729324cd277ac58b1b1e3ec483a8dd52a1e3d045ec92ab08563b7c77286471e9a3b1c8c3908b186e2d6477a8ef71e3619ec5d1913b1ec644ec61b8f4116b23c6c5ec8d0d177a44b47a290cb177e49ea7a2cb5f227630dc7a08b591e362e8c33d858b1b1e3ec483a8cf51baa2f6477a8ef70f8619543918f452862041c71280611e1245e41e98561154a432c8969137256a1ee483a92ab08563b7c7728f5d18fa3af473c950f1cd23b642c58d8f1f6237546d58ddb197e32f4a8292a51f6e4c3486f4d0da0ea543c955842b1dbe44dc7348d0d0e823b627b1caed21ee423c76c874115a63b8c7b18b5b177a276c78287630faa2bac7f8913123ea4be41858f452862300c79e8bbb2485300e601935723c640448bc87b72aad44de83a950f255610ac76f855904d23b64a7b939aa27730dc7a08b591e362e8c33d907517b24aac2158edf1dca3bd42c5913b226e2d7c9d48e251bfe4c6461b8f4116b23c6c89b8b5f227649ec6b383d322714c663e186550e46041c0308f0907a6158455290cb225a4c6493693571f6e3fbca2f924721824e6a9d4d13722762e8c6c6927b1e8944de89d858b1b1e3ec483a8cf51baa36ac5768c7d231e1ee4797800b226e41d4955842b1dbe2bb461b8f412a1e43dc76c858b1b1e3ec467a8dd518fa463c3dc917914023cbc3db88ef078a3b1438d8c4121be30d4619845b04ee337c65593351bba414289bcf63226e376c65e8ddd254a4bd486f51379746162c6c78fb120ea375499a8e25277a3d149ab913702fe4ea2620cc3f1882410a936c58b1b1e3ec483a8cf51baa320c8c78f2f0016))))) (q (q (q (ReplayFast.packedGroup 6 0x275c0c787b91cfa30ac90c4e7f9cfe30ec6ad8cf51cfe551c6fa8fef2ab63ce494891a91be645ec79c955b1fde39fca2d82691a822ecc7449476a8b733d473f8c3b2a8e37d47f7955b1e724a444478df7190241ac3d8910b28b62dfc7e88cf518ce01a461d8c81111e41ac7e786311bea4a447b38ff91a822ecc8d592171b8e386c1a7833b20fa1344a334dc79e36371c5fa890725513f469518e791d79516ea2d919917ee3f44ab18f67185e35044378bb32356485c78d820b255146a65dd91a89b8f47c459455479fde45ec6ab8e7f2ab63ce49489547173a2d7c93ad2ab1b162eec93a4d5b9f6245ec73f8fef2ab63ce46ad8eb1111e320483580131cba371caad921d1cfd371eab18d4b1b8e35048cf95449b8f371c735521da1fa4874a2d4fd192c6298c7808e791d794a466bb92911d61551eaa38e7f2ab6223c79c8fd11e3646b41a792bea35b3ec47f7955b1e7237bc33e8d41176646b295fcc811bce09dc61d8ec50f623a2487d4fd19fa239fc8bd955b1e723fbc95f94f6a5534e6495454f7a9ee2bdc67554f7a5562eec4478d57166e320413b8b5f18763b143d88e7917e63af4a3b906aa5534aa45ac54778fe6558c9518d4b28ed3f4673f917b2ab6223c79c8fef19023ac41c7827718763b143d8906b1ab73ec413487f31a82558caa28d4b233d43f63f991f91b4643f400955479e72556c7f78e7f2a8e36046bf95631d423502aa3d2ab1cfe3fbc8bd8c1b1e72556caa38dd9168e39e475e5547a556306c4478c812a8e35045d992171cf23af47808b471ab6084cab18eb123f20e3c7e85291990236046bf95631a824a448d3521799ea485a6adcd4b2a8e356c6a04fefa9ee3fba888d11128963f5475a54f79cfe45ecaad8f3929ee4aec9558b5f03e63934801956307a640ea95dd2bb0fe6558c9558b5f07a640eaa7bd2ab1cfe45ec5af8f3928b653dcab183d320754fa600593e51e1636ec9f490aaa9ef2f8473c8ebc9cff39fc8bd94f727363e1c7038f3928fa4aac7c3917b29ee4e6c5ab8d57166e4afc5f9950f22f63ce4a7b939b16ae3e1c7038bb929f6509ca88819d1ddd509ea878cf5255643dc6c18d631aca45ecaad94271c123cbc6ab8f3929ee4e6c5ab8f871c0e2ee4ab587b91a7a382ca7d8f711b5631f4a2d8c3d281619f49d88dd31b162cdc6f692bf2362357c38d814f1e4639e475e8f012a024b0ca8790f71cd217845338eef191e2e5c81b52c3a1922e7496190e31e36323c65e8b5917f638b2a3ecd4128fa494a73fce7f1fdd53ee6238b471cf23af269ed17b2ab6509c7048f2f11de275c6e994f727362ee47c38e071e7234f46238b471cf23af269eccf51e72556ca2d8da320861cf47588d771a7a46a26afccf5235246c46c190b11e360e5c2f492269f0f53dc9cd8f391cfe3fbc22984d71e0239e475e4e7f9e72556ca138df71cfe45eca7b939b16ae3ce4aad94271cf23e1c75e8195170a3e3a7c3d50f2556373c63f8fe5001645449cd8bb516ae355c7c38d5f1ac635e48598eb116360be41c78ea321923794a7d4f879f624e6c5da8b57235a37bc9558dcf18fe3f945908d39001645441e990b31ace3554aae8b9d1f8209dc60e8e7c9cff350473f8f8728b5381e9558b571a9e42fc43c90b2a84f45eca7b8f3927362d5c73c8ebd284e4aac8bd8f391cf23af45bf93cca84f2e147c7517ba2f63ce4a1350b19dae42c476b8bf51c0e4cea858cf4b19822d62a2ccb6f16ea483285ccf011d7a39e43238fb71e9a499e7808b3b1d8e3bb4906867d273630ec44782692ab24aac57683d317ba2f2c6c58b5f1aae2ce459b8b3b1776496c864922923f6499c85c87b91e5e38ac87394591c6146067808b3b25624604776939b190a4d948584b3b9982331472d5221a5562eec5768b5f25064ac49108d4f21660f4c5765221a4422edc5d78b3b0cf6334472f8e691c364d945c78e0b1e61397e7768e5f168e223c617528387a64a0a798c9d71ba63cc4a5a53659d8e48349b252219cd22eec5db8baf167619ec65f8cc11c36488457694851cd22eec5db8baf167619ec6608e1b0cc24ac4763918729a24aac7639187272a487c87690eb2736461461d8d1aa9a342c43648d3f020a487c87690eb1a1e4e6c8c28c3d1a35521691483d3239148867148ef924e22f0c5b78b75251634fc85880b7244248f49cd8ecd18765212858d2ab25623b1c5768f01247a483475e8eed271a4e6c73c867d111e09a461d8fb72ab22ff268dcd1b1dd94d96750939a96772ef459d4f69a5562f7470d8e5b0606482c33d8f691b2a4d9259dcb3b255642c45768f5513fa2d5c59c8b372166359c5ee955d178e534259dc3d315d93e567ca8efea163543c4fe8aed16ae3a428e4d25b25554a0e955866124b648a27aad2ab16ae2a946a78f54a77b33d42ae8d069f033cbc7044be19eba1fcc5f08dcf1f6a379c8c28da31bda31fc8fc888f26ea1ec40098fcf19a23b1469c90ab1cfa30acaa44e07998a2d6278acc3725ce4adc2158edf1dca191c75e8c3d1b4e29748e9913f1b9e51e40c7945d03123c5479987a91c0e3d3473c8f3928aa4f947c08eed1c3655a25c2d50f177a067474852e7987a369c9734cf199e24aaa75dcd531d75514eaaa92aaa4bf31fc92f4c6994d631a436b52a99df2424e8498e289cbf2ef45db8e5e9c634aac64e8b591e1e) (q (ReplayFast.packedGroup 6 0x482c87b8efe9d133a246e89000a29345247664e899d1252ac40a942b0b6e3c7c5d88f4117ee34dc8e4922927f24f927a0ce89026650ac8c592a8a7f3377409987a9164247b47708e0d09a2482c2c793f918163d04675533da67a3144627904ea67b4cf46258c49209d52aea55918721163a24a158d2502662f548d186471dc62ef41c68c0123164aa28d1cc991dca468c77f54ab9d8e3d343238ee519323bfc8d1ce8902662ec478f8e3723164f946ba8d710f521b348f64e899d12373c6e691a31ba252ac91451a3a4124b448d18ecc9d133a246488d1315d92d2e90491c11d99324699493e5001651cc95b922f16764f945908ee119324dcc77f8f6720014ca62b5845f265138765ad8f049d13482c5e18bc11d12161469281331a2638746488d1315da3f446e8928500164f92648d39b16b630dc5de8c911d4624445a58d2ea50b4adca3992849d133a249144e3b9c76493a692cd25247651dc7e8923b295a321c6e892072416409c40a8bd916762c847709373039a52645e34f679bc21f34aab4c679dda191c7a64e6b87da4aa2744c5851d1130a66098c111b9a30a4a3a8e6b1e2e42727e8c6db0cc24ca2a3bd44324513a2636c935d2019481e6e881331676481c5908f591dc23a243d48cbd1a2e4cca744d0ad16764dcc71b93b30bfa35d477f87cd1eed4cce9d98efea4772ec478f923b1ba24ccc099918aa66735c46ee9333247635c46ee942b2552374478f8bb1102a321c099858f27f2302c67590270f522c84a108ee11d114cce90584d12666481a744ce0d1e83555c705900ca477510c9144f1f967649c499c90009a4b4e2c6b79222a317365471b4e979bbe3a5a7dacc131822373c9149339273a3ed43d4918b21c14c067ae8aed1d26514c78050fba30a38cc9cd8c3b21f53f7e5fe86469eff354c7bf4f718c8e3d347634f7f893e3dfa867cc13182243847b890cea8673cbc3db8ea7167650cc85693c726e52d469588ec6993f198464f8b50a49b1c5c926511d9f522d4488e4cf587a65122970cb3b03564dca8a4c67d1b9a4f8c9709148a23f3474954529f8ab22bb45fe86471e9a3b1c4eb918716722d7c8598d4b1a9e4a7c5c2923ca6a72bb48c389d7167242cc6b18d4b1a9e4a7ca77923ca33f376c6d58dd51bba4cda6bcc559289542660d58a0118fa36e461f8da7256a1ee41e28ec5186a426486f846d0ab2512c6308c68986b30d4619845aaa533784a94548d97ba2cec9b98ec71e5e52347638f4d0c8e3b9428493b31dfe2edc5ee8b3b26e6371477a94bf23864ac49148d651ae6358c6bc8def18fe37845c8861f23c23fec8cf8b1b051a225c576935320a2385488f548d9d9a31f450081ab291a4b0495892291776496c4c881131b372c6c8bd4f7395da01ac7b98d9aa38b440c99e8bbd16b606745c28f050da24a525a6c20b120e4aa273fcd9113221e0482b4cf199e239fa7d8cfb1169a4712a83ccf52a0d44ce89992aaaa1f543c7ef4c37986e4c02922cfb124894d4e61b93529cd339a46924b8f9cd22e3a683ccf51a0d2fce5f992aa971b33d45c64f7d99ea3df2a8bd50f2a2d4d269a492aaa72b4e5495553f9986e4fe2a5fcfb1297d3246a878c90a79b4f34955502ba056423a8a1d14325554c9e99392aaaa073ec4a81531399ea4c4a945ce692515306e60d92aa98333064955555daaba4aaa5a9cb5325554d3e9a792aaa07740ec95550f7a1ee3c7a9d1d0f727453b9e77392aaa893512495553b3a7664aaaa55d4ab2555510ea2192aaa4b7496c9554c9999324aaa77acfb124895556aaa92aaa0bb3ec482e537b9f624dea71bce37255553be67a950f29dd38be71792aaa6d34da49555569986e55a26a8cd512555548673495209af7363c6bd503daa1e40f2944d50f25114b76a8792dc9ce339c495554f5a9ea4aaa982ccf526094e7e9cf92aaa8f7363ca3d51a39f62468a9c5d38b25554e369c692aaa533543c94c52cf9b1e4b3a5b3d0f716cd4c86a879320a7d74fac9555315a62a4aaa9d2d3a525554e266c79388a60f4c1c9555351a6a24aaa859d0b32555338e67192aaa3c347849555259a4b24aaa926d24d255542fe85f92aa9f573eac73f5035a06a423a68eccf51a39347e77a8d1e9ea33d448474ed99db239fa7bccf79247540b67a0902ca503363c9404fc39b1e3f0a869d0d32555432686492aa9d23543c7485005986e4012807cfb1201d344e7bc8d129eff43dc7bf50759f6247128e1cfb1238547067d891c09cdb33d473651b599ea46d28d9ccf5236546c667a91b0a35f3ec48d750599b1e416282bcf4120ad46ae67a91aa9faf3d047eb501f9e82407a765d0751d953d6e87b8f5a9e5b39a4796500d9cd24032680d0f71a0139967a08e649a5f3bd469750179dea405a710cef51c41516e61b8106a2f730dc2ef4e539cd2394a69fce691a7d3c16a878f049f273bd47c94e99986e3a626f9cc3710ed3a8ea878ea29d27543c74951a98bfa3f8c9605291a8b25282a94ca111b8637543e695289e7323bc3db8fdd1b82555aaadc3d316be2f1a891d2ab0e36053c5fe8c991dfd447e3db800722a2447c70f8cef22454a6e9558e7f1e36482c858842b28864a6a7b2c5d91ec9300661b85df1802136a7f7d0f71aca358c7ad55479f6e3502924d2492555356e3448787194540bea87902ea11f423c73f52199ba6) (ReplayFast.packedGroup 6 0x3a842a9939b251a44cc6d290349f573d74576918527624e348754c27a9f23d7433e8c7d230a38cc951939b184e2df49d88f01183243aa613d4f9230a3d7493593cd21d622dc9e153cda4d62dfc7ae94f925462bb46f693cca51f53e48c28f5d251e309c7ae8aed1f563d745768ded230a38cc5af921b29f23d742ac928f137a379c64290fb290623fc675548398763214a418db51d09486e9cd8b8527993eae9c68ed8984f43ac6e989d7184e22dca8493c324d5309e7ae8aed230a38cc613939b16ae275c6e98c7d0cfa38249d88f2f168e23bc6a794091f5642ca613cea11eb93e3e7ae938d15d94a8e44792a2a51f4a3ca7c8f5d15da46148d3926b1f1e550c44792a321d64e3476c4f8fa9f23d748d38f8f15da2d7c8c28e33170a4e6a615c8751772496481792a9172a0e5c8d84ca3a816328a9d3cc8504d230f46e98da3274e30ac613921aa34f3d7457691851c66311c5a38f55272a4e6c75090eaa54719f461d8e3d1b6a2d8e134867d18fa3a145b1528fa9f23b949478fb7230a38cc95191a71f023b649cd8f8f1eba2bb463e867d27ee4a8c935920b08563d7457687b9260e51e481a53f7a7ee54bc8758eb11a961774a3d537da4d6368c6e98c7d187a37647c78b691be236ac7ae8aed26fa505479891e7266e40d47058e0d1aea354ca224f81a34e49ac905842b1eba2bb48c28e33273644cc81a938d21d63e0497351a7a4d63d745769185234e43ac6af867d187232141348dd91d0a2d8a6afd38d1db13a166d58b2928163a12951cf5d15da311c5a38d4f16ba42cc7ae83d315d94a3ea7c928f25464a3c5bf91851c663d745768d5f1c164b747508f5c9abf4e6c9e68d5f1efd4a8e92492a2a51f46147198f5d251e382c72c8e0b25ba357c7bf4e59a736469c96e528fa54631f47ae8ee50c8e3d346f88f8f16d23cc28d3cc85234d49266238b47230a38cc7ae8aed24924a3c9cd52a3a30a3d745768d57166e48e487592a31b022d7c5f94d5f88a6135c7804f7f9c163d74576920b08564a6c81a800f1efe461471993a51e022d1caa1939b177244cc76c92a90e3613bc6af52a3a30a43ac4b192a2a5bb46148758d811eba2bb46a58fc325464a02a7ccf5d15da53e46238b471a9e2d741e990b2a53726ac0a7929a98ef19ec9ae937597b245eaa7cd4f91eba3e3c8c28e3326ea4e6c63b92dd1db205ec72c926b1dca191c94b8d67230a38cc9ba939b18ee3e3c77294ab1ace1424a7c8f8f230a38cc9ba939b1eba31dc96e8ed90e36375c0bd8e5924d6368c77286471a22557c26b950725123a7439e838f168152ae85894ab1a0e3edc1908d40a52f4a5c688955f09ae541c9448e9d1b921cf41c7950929814a5e7ae8aed230a38cc9cd8b572a1e3a4478d8e03252d359ea7c8f5d1f1e4614719937527362bb463b92dd1db205ec94c8e5924d6368c77286471ace3444aaf84d72a0e4a2474e8dc90e7a0e3ca848e7d230a38cc9ba939b18ee3e3c7728e19194a553478d4e7da98242c438d8b41a08623bc1c18efb16822f2c81c8f51063e10ac59d8ca2a98353e47ae8f8f230a38cc9ba939b18ee4b7476c817b24d6368c91c942b1e3610acaa68f510e362d04a604e59a30a38cc9ba939b18ee3e3c72c94f9230a38cc7c79375273631dc7098f5d15da4a646b38d111dca191caaf95071d3a3724935817b1cfa46147199375273653e49358f8f1eba1a24a5b924b2a1e21d4688955f1772220c8fb902e9cfb5424aa68f1b194a42c272cd2dd1db1359e7ae8aed230a38cc9cd8b5717ba3fb263bcbb9176a31da652d4ab230a38cc9cd8ca51a0f135c6838d1d00524aa2aa6d1851c664dd49cd8f8f2a1e21d4688955f1772357c5ca902ea3ef2e548d84c7b8e7a1c6c8214ca59f6e46bc6a051eb994a47aa6d6cdad197631ea724d229264e35c287ecb3b24e13cae29f87f31fba23bc7e78efb1e5641c29bad4f924d63d743f98de71b4637b460991851902223c8fc937521fa1ec459480131f9e392422791f71d8a442c69c954d21d2359c72c8dd71cfa30b46158fc118d6433c1a98ddf049e45548734fc198563f0466f845a9cb33d74a7c8ee51cb232049358ded1bce46149ba886f14ba01448fc801322822ca46b38d391db21fcc61c8da31bb231cc5498e7d1b6e35cc8718b9d1ad1359ea7c926b1eba47e45948ded1902379c8c29375002634e40288ee51cb23b643f98c391b4637647ee8db71ae6438c5ce8d699eba2bb45af8d5724ea4dec63bd55f1a2139669358f5d0fe6379c6f69185190247e49ba8e5900260dac7058d391c4630b484a4e599eba49aca0a87f31872379c6f68dd918264614640888f23f24dd487e87b1165207cc7e78e0d089e01441b591f71d8a442caa690e91cb243a47ae8aed16be355c91c8dad21c62e745ec92751f6e35045db8c77219210ac6b48d67288a40d272cd0e715ee0c7ca2581c3212a116c38d85ed18d63964867539f91062d3478d5445801e3d6aa7ccf8f230a3d745768d57166e48e487594f91a22557c6c0896316be2fcaaa6ccc523325532a7ccee529f23d74576918521d6352c7c78d851f863d74576938d1db23d74326853f15da2d7c7058d851a963204a2280131e262edc9cf54f9a30a43ac7c78e331eba2bb49cd94f926d2551a84acc810c9a14fc84a8b629e3f352c6c29058a957361c6c19546a1ef))) (q (q (ReplayFast.packedGroup 6 0x50548f390351c1a365c8695279a432515c5a3927929f210ac76f8f5d15da46147198cf127362d1c5be8f011d263b640bd8c271b9e542293ccf1b25522fdc93c91f09f0743ac94c8e70a4332d1c5be8f01230a38cc678939b177a3d745768b570ee63a42a2bcc271eba53e42158edf15da46147198cf127362d1c5be8f011d263b640bd8da328ae373c0c787a90a4648649198f831d424f947af8e0b15c222dc81a8e1b1a4240ac5fa930129f210ac76f8ee50c8e49146c98d111cca3a72980cb5d0ee621d42678f2c9ccb35f44198e64968f2d1c8c28e3319e24e6ca7c842b1dbe3d74576930129ea3b64875926b184e400c5908d39076e46147198cf127363d745768b471eaa154c236817b2a56512c6758f1a96bb42c47a5856b1e3541ae78d925b216133c67ae8cf10c9a2bb48358b4716ba309c9358195230a2f84875888f190e53e42158c89187641c43d88b29002607cc7e7910f1e2639347ec8e571b6e36e46dd8dd128163ed47218aed16ba352c75582e51e76383466890bf21d2022c8e84fb5a06a393c7da808b1aa13ed60f78fb49c9f15ac22f90e8a3a32fdc9c04cf19eba2bb48c28be121d653e42158edf19e141ae7ae918517c243aca7c842b1dbe41ac3268ed91eba4e34576506b96fa3c0461c918517c243ac6138c8729f210ac6448f5d15da41ac3d88b2903e63f3c72691d11eba30e483581f31c9a1ec47278b2916fa3c048c28be121d6223c6138c8729f210ac6448e0d24723d7461c906b03e63f3c4478c27190e51ac7ae8c3920d61ec4727888f29f210ac64e93e9196e32d47018edf0b0a1bcc76c8f51026241ea9f4c86f249551aea3593e91c0638343d88e4f03e653e42158edf184e3d746688ccb17ee335c66a86db27021bcc7a890770b0a04c476c5239a47232d465b8cc1198a502c6db90791c3636fc76f8105171e34fc5368e0f05de3b64a968f509b7f21bc8f852399c1a3f3c0f98b7d1e0246145f090eb29f210ac613946b2472386c6688ccb17ee1b6c9c08b8f021e4b9c81a51d1a3a236e46df8da720f23ea4a0590351c3643a488e856b001e3ed40828521021e19ec7294fb59e36496c85852399f9e309c64393e8a7033c6c8589327255151ae72682f11996117c7854be1984e2f847ae87f3184e51ac93554f99eba2bb41e991851c6653e49cd8f5d15da2d7c9c08b851e0153e68c294f921d648e459d9271184e3d745768fb513224a3aa7ccf5d15da352c5af83d32165309e8c28f5d15da309c8758d4b16be53e48594e6b8b1e39aaa7ccf5d07a62bb2613cc271eba2bb4a7c8edf08560f4c6f6920b16be2cdc8d38fa1184e30ec7ae87f329f23b7c2158ded241634ec7fc8bfd167648e49388aed1a8241ac7db8b29183648945a393a324f235c28d3cf5d234e4e9c9354fa18a122edc7d04c27a9f23b7c2159239285633ac6f6920b1a763fe45fe8f5d15da4614719939b184e3c04615950f1f6e35048858e1314224a3c858510b9c120f148858ec518fa23fc43a8b7f15da0f4c92d8bbd216240bc9448de5206202e42d591a924fe31a439e9198a0d7223c640906a9bdb48e4a7c8edf085650ac7ae8aed1bda3ce46eb928f21613ce66f694f91dbe10ac59d923924e250ac8c28e331e724e6ca988f5d15da33ac1e99449276636446ca8eff216235c47b38cbd1f654e066a790b29bdb384ca7c8edf085648e4a158509132242c46758dd7067653e476f842b286646147198f3927362cec91c9271285654c469d8ff917fa191c7a68f5d1bda4e046a08b4d1f6d37b66eb8ded1dbe10ac91c8c0917ea4d3c69b8eff0bfa36942ec8de10f9a3ddc2df915f1c8652ec4dc904d044e4b1a604d239285635c49668c08aa63386c8a790b1132230da79cd4f91dbe10ac7ae87f315da48e4a158b3b24e22fbc1e9925b2162375c19d914f1e723f3c1a78f5d190254c27fcd4f9230a38cc980939b1eba1fcc91c8edf085650ac5ee90011bae205464c81331dfe462c0a78c3b255230045d78ff929e649aa69dd4f9230a38cc69d93cd27354eb643793aca79b3d7476f842b16764dcc18f923928562bb48c283d31ce243ac0bd93cd21621a2438d8c19230a3d745768edf08560f4c73890eb247250ac59d9373279a42c4938914f1df530666138b47207212a47688ea09df71c6c6eb86891eba05ec18f90391df63ce29e6cf5d15da0f4c92d53a397ba365438b90d2a3f32cec5f58095255228247344d3b9eba2bb4a7c8edf08562cec9b983d3230a34ec8758b5f207543de76f842b1c16149430f90f69a7734ec7ae864d24723b7c215942b15da0f4c8fc80131a723a8492d90b09a773d74935855309e21934640944b1a7627c49d14f8f9a9e4c52750cda31bae1c6c7ee4ebba1620c0475d53a39eba46147198edf08562d1c613939b0c9a482c935923928562bb49ca90eb0aa6388c4d5871b1dfe4e8c8584c27a4163d54576528f9b2233d2a7cd4f9251e46146138ea121d63e3c8c294f9251e309c75090eb1c663d7495193cd27362df460c8f009f1f3e3c76c4ea19e3648e4a15842b1be246147198ee50c8e3d347ae8aed1d424e6c7aa8b4719ce3b647ae8aed230a38cc750939b1eaa38243dc8f0116fe4df2673cf5d1bfa339c9554c27a9f23d7433e8c7d24724a3ca15842b230a38cc5768c271db23eac935928d184e3e3c76c528da1d6) (ReplayFast.packedGroup 6 0x4f664c88e1b17b245ec58d925aa48338cc4c88e1b17b24b248bd8b1b24b5425684a939a978b2f045b78bc32452264470d9223178a3bfc61b867b1a0233ac8068ba5176e382c04a8f7926ca37e47a692b10c8e2ff492092231782386c5e1867b201a02544c88d01176e30dc5d793651e9a191c5fe8edf0ef63bac70592e11c562cec8bc928f0a0e3c6496852419d9a461c948945924824f649cd8dcf1e5534065ec867b22f54d967198b7516de3b1c776929126ca49026c9c77322f52f165e08bc51b2625bc6808d6320ad47e68fc93951a15303e67892291cf2191c7db8f4d1b064ef493391b509de303c69f8aa52172342a933c2f504da499c68552239c66488ca5f8e89256204cc5ec8815259230048bd820b255250ac6898b4b241235fc76654bfa4463d343238ee516764dcc7448bdd256204cc40a8c9917763bfc8bd8e1b1106044c9059529245133ae5ec8bbb022645ea911d2231d8e4824a158ceb1c6652fc67881cd17ba3b1c9119209176250ac5768b731d1236ac6ea8a1118ea04cc64c91e1231635d46b892a91bb63c045d78bbb256a1ee479792a5221a1edc828955f1dfe4b4c95384f9187e4372a5fceed0dfa450c6b294be98eb33c40e692231d8e461c8458aed18ea2db49dc8b731d12382c9c58fef19e24e2c70581cd1d8e488c90490fd15da3a242398d5119e22dcc9118ec71c164e24881805b08e64e2c6ea920921fa3a246fe952119e239e417a955f22463edaa90d5212abe30b49128e0d171d35466858b61154a35441368b831b3135466788d511ca63bfc912955e9fdf482c19d88e722063fbc6788d4921524a049d291ec9fdf4a547f78d8f294d3fbe0e3955f1dbe3bfc77592cf0aa23fbc0ff8e20a3db3bfcaaf50a999e235245318b871b33557c6cc8efeaa433b7c77f8eeb0a4254829c4d18721162bb463a8b6d27124ee29c5ce0b24463b1c8c3908b15da31d45b693b916e61f340a7920b22064e269ca9295020a4e22911d2231ade4e2a5b9d44324512da68c38de921da43ac5b491731e052db65b68b732529372e3bb95671b961d946d990a89eb71f34a194c2d99e23b9476c86471d12557c6168e331e9a2cec9b98cbd1bba3d6c8f691db23b21ee42df91931c2628447768bbb1afe47028c9ccf11e9a34cc44b91931d3a3f6ca398ec924c23b9c95a8c8aa4c3498495a8c8b17664172616cc2d244636546898d70985b3b943238f4d1d8e48246b881332315464e7198aed1dce49bc7764f5b9c3609ec9058bbb17aa04cc2c2917a9b3336647ad4ca9a31e32a48c953c78a4a4f1a821d08b208610ac76f946ea0a7414c8c35043a08630b45be926521162dbc59d9271230e3b1c9588f4d0c8e3b9476f8f9d2452497469b88f30a2e497c00583b71c9a51cc576846d1f22527c85090071dd637ac60f82091e3e452292fcb6f24ba34dc59d927116fa499461690432116461c76392b127c6497a92ed08b230e410c76392b116de2df49328c2d1e9a191c59d927118fe32f49f1925d1b76327c845918720863b1c9588b6f185a2cec9388c7f27c6409c5908d390f5232f45b78b7d24ca30b4821908b230e3b1c9588f4d0c8e3e747728b3b24e24f8ca1592d31a2e2bb477f883b001e54ac75d9006993f3a245fe4dbb9b7613448f6525d8f5249727cecb3b24e24f8c6e88e8917fa2e442928f9d1a6e377463f8c9e9f3b37447ce8b211eb23b8474393c71bbe429a821d08b20863b7c21591871d8e3d343238b3b16de49c46168b7d24ca309c7168d370d36145c9a890072ad22ff44de88b717ce54ac768853b208e453c7244be7a0863b7c2158b3b16de49c46138e2d26a2401c616908b230e3b1c7a686472ad22ff445b89bd16fa499469b85170d3651cc3189047264e453c914535194c64d42ab4d0431dbe10ac59d8b6f24e2309c716869b185a2df4932908b041655a45f393272785309e61390431dbe10ac59d8b6f24e23be465f8e29185a134484591871d8e3d343238b7d24ca2e845cf8d6b200e40fc8218edf08562cec5b792711df232fc7148b9f1ad6401c6168ba12116461c7638f4d0c8e2df49328f8316fa499461690431dbe10ac59d8b6f24e23be465f8e29173e35ac803908b230e3b1c7a686472aaa2ff4a95948d11dd3e0ea39898b0c623e0c26889bd116e41046668e77168d40fe576947311de18c47808bfd137a22dc81f904118c6453c711922915a63bd47664c279ab22d8493a4f8397fa3c06099881518012d1e6718efe9ad736045318d1ca087422ca37cee50c8e3d347639186a7872cec9389229230e3be419d8ecd1c524f0ca39946e985b30b4821842b24162dbc1368b6d16c24c546b58d6317e5410e84591871d8e3d343238edf1dc9400e63f8dcd1402523a616cb7d24ca422c61692b11e9a191c77291871dbe10ac9059395200e400c005948d1d122ff2616d08b1d8e461a829d0531d8d4f06764939a986330cc61893c0a13b310484b909d185a368c8214f1995a64d8478c9038a027404c8c75463a8164562857cc8928c642ba678cebd1c65414e8298f4c9ebb3bfc76c51f9820a47e2719d1851c663d745768cf127362ef45a38b7d1e023e0c6138c7f29f210ac76f8f5d15da46147198cf127362d1c5be8f011d263b640bd9457243249e45f38bd71c362fec8148b211a7248cc75088b727012f5e5eb8da3187a)) (q (ReplayFast.packedGroup 6 0x191c5fe9361207a2cec6e19372a07b48a481e939b230635dc2738bbb2365496667892d718fa482c6d98e792446496463e920b286e4c9c94890fd285647e49148dc317dd49665fe86471f6e3a746bb925915da19f45af8ea507a64d4a92cd18721162dc499e92911772157492c911f285546d610991b49c4f31f459d87411d4a28049b954299ef22d7c9044d7d97fa48a433d8ceb1f6d493696987a9204d36566ca924ca42f2dc48c3908b242d52b688694ac9b6736cc6028dcd167635f48e48b3b0f723cbc00594291c4e43a26becdc326e552b695292f521c1301659d8a1126e536ce91489911b664a3c5764db3a45226449478db3197a2fd459d9373245236446e68c83239232246d5925b180a4b8480193910f724a9486f92f51bc652b45928efea95b33c44c88ee5295a191ca158e9d255235f45508683203d3016914925b13222cec9b98a011b6632f45fa8d91190647246fb922316723b645fe86471e9a3b1c8c39291211650ac9548683186e4ecc58d933d1dfe3a643668de3180a476c80f8ea71eb23f243238d731afa36248759563230a3edc5bb8ebc9b6736cc72d8b3b26e6373464191c9191236ac50092b90af2070c00587a91e5e454497a8ca91c3e437c60e8bc89b6733c472d8b3b26e648a46c88dcd190647246f892231b66370450092b90af2070c71c87a916420edc7098ca725c247ac7928f971a523b645fe8bd51dbe191c7a68e9d1afa4d9492d8df9239217648ea8517044e4acc7a192cd1c1639fa9b2d20b12ea407c82b8833012a3bac45690310de645ec5de93651e91446e2d5898f223550ce2929432a42f4cf40ce8b5b1e0a3a4490b4f3b8872398a668cb3b26e63f1c74385fd1bba396a993d361286e2da27b4ca631a153e3e9ca8f8f22052ebe77f8d71269f082c9a752178da2342a7a4d3eb1ae12f0e71991c91786482c7a48b3b26e62f145088dd5256a386c5ec867b242e45ec5dd8baf27462f143dc8f2f1ed233c459d8e1b17b219ec90b917b17763a6470a93b327464dcc5e28e7924464c9c67a90fd1ae235d499c8cd12abe3edc77f8bfd05ca426479d4f6995da4b4c8868f691ae24b2c7e88ed325653d269648e1b242e34025e1cbc504f60c0c72d51c9978a4ce47e890fc9ed32f146ea8dab1bb632f466692a525ea437a90bccf11c662cec9b98bc51cf2488c7098bd1242e2e945d78bbb1ed2376c3308cbd199a557c7db92c917fa36ac6ea92b50f723a9c95284a925ea437c576831f0ab2472290bccf117a22cec2848e131c364e8c33d937317b22f1473c922328b6385490b8bc319e238cc90b8e1b167619ec5ec945b1c2a2f442848e1327464dcc5e28e7924462d7c9938f6928561984954955f1f6e4ac4030903117fa3bb44c7858121ee375495a8a0118fa1ee41e28f2f1d4e446c78c84a9112e3d24a11919f221a46225e1caed178643f4a158d7126724aa46ed8cbd2abe3edc769806120622ff46c6898f1b56375495a8a0118fa1ee41e2911b254a225c86f8c3f233d485e70d8bd917a2142470993a31ab2362c5a9921716be4c9c93a942b25524c4c8fd93daa42f386c59d867b17b2516c70a9373178a488c5e1942b255230340309313242e39b41368d731aee4a547638ecd1e9a3fec95a8a010c8e225c1e2911b1dca2ff44c7903097872bb459d867b26e62f1470d922317862f04904928b1ef234fc7638ecd1c1602dc5ad8f4d1baa4b443238bfd15a63f749118ec71e9a191c5fe8ad3178a37546d58b3b26e6376c65e948d256a31f447787b91e2e310495290969fbb396c2fe8fdd1e5e4a145ed4fdd91de1edc7ee8dc120a13dce73c8cf09fbf3f7c59d842b1dbe3b927efc6471e992ce65b58edf0856488c7ef8b3896d72ce4772864696732dc47a68ec696e32dc459c8b6b25292cf659e8b391ee5409682190249d5b3ab4323949b1dbe10ac9118bfca043408459b8aed1686437a756cb6d1e9a3b1aa4dd49b1d592db659b8b6ca64f2d7c5e283d31ef23da433d827b24153c4e5c880131e26472687b9038978b48a44c88bc523924a3ca5651c999e250ac5e28ee50c8e3d3476391872116488c76c92291322386c5ec8c371efa557c8e48c7f1bf221e458d93271d3245ec94792a9176e36347718c051b9a4b8429f87411fae382c8094bc5a452264470d9223178a2f649948bfd17d6488c9948bfd17b250ac87e8edf1322386c8e493e326b621e458d920b264e3a648bd8d9127664a3c9548e1500c2302c5d78bb71dfe2bb46029031201a407c4c780950ef635cc6be8eeb22563fec23a8eb90b124b847f1948e9d733b343bb8eb900922da2895ce331d8e3bb45b48a0122552fae5f58e3316764b24aac8a0126e5556671992c9175e386c4c8942b1efa4ac47638ed324b6461c8458b3b1322386c61b942b10f22c6c9938e99251e4aa40308ee3206230ec05587412ab12fae8bd8b1b24b54ca66788e1b132250ac7be90fd1cf24ca46788e330c8e3d34763918721162cec4c88e1b186e50ac73c8d0117d619ec5dd8bb71ae24aa474c91c926b63edc7768061180a21e49418a0120623f5c9108ee3012a2da461d91b8a6533edc9f1920a9efb2f645dd8f7d19d637cc0ff8c0d264e4aa28dcc0ab23712f169148bc52652482a920cb1b24b54ca64c88e1b186e4ca45ba8b6f248237c49ec8bbb2562305c8c08ec72941) (ReplayFast.packedGroup 6 0x482a8e4d22323922ff43238f4d1cf2482c735ce331b663bb45db85091d8e19ec5ec8d011cd650acaad9208a393472430f8db316da3b1c7668f4d0a12191c9d993d296db38cc73c920b1b2a1c6c7058db316da4e545768b5f07a643dc7d08ee518cd4e565b49291272a50ac6858e6b251547266e891c9172233440038f5923924f9273cce331bee36cc73c8eed256231fc7198df71b6639e477692b11ba247247ae92231e9a191c5fe8b9119a2001c7ac90269cf339e41e98bb70a122f545af8fec9cf333c45768f5d1bee39e4911914f15da488c87e91c91eba37445c88cd1000e3d6463f94fea1fb3b645fe86471e9a43f428493b2a1fb3b1c77f920921fa488c5fe86471e9a3b1c6e891c91b662fbca818f671b0a1edc0038b6922963b447ac939d2011453e7db92b12abe2ff47638b91241243f48a78ead19a216fc72185092a0636145b48f6526653ab66b995029ebb38cc6d992231c160cec47385251eba3ab459c8ed917fa3b7c3238eeb1e9a3b1c77691872116440c9118ce31eb9440e88193b91b0a35343d390589ebb1f342928f5ca867135ca194df79c6636cc9118df71c262e445fe86471e9a37147764df79c662f646fb8db32592362c5a68df31c6650a46d985091d9a2d346fb92c91ab22f448fa8b611c662d3428494291ab22f448fa90fd17de488c92c864717fa36cc7668ce90a4a50ac7768ee517b22f0c6fb92c91ae635dc6c08cd11ff6440c2df81d90eee225c721911b1eca40c477f897f269e516c03092a896c32e3494a8b61169a1424a148d5917a247d45768bcf244649643238bfd1b663b3467489bd1c22461c8458b7116da3b9470c93131706114c5318b87267a440c5b38dd706ce3e52989ce33285637dc6d992c926262fcc92b92a89be737cc8bd8967163625fc6ac955d28922d4c8f78d6501b246ac60691c6a3eb38cc6d98ecd16e22db46fb92c916be49d48fa92011a9e2d7c5c68d632169353e85d8d4f216933a6719942b16e22db45ec8df71b664b246c5920b1ab23654954931319d209b494a90bb16be4caaa14cdb30a123b3491192590c8e2ff477294291b663b349048b5f28b24a445ba8b6f16764dcc18f83d31ef20674984939b1e2632046765429a41619ec5e89428969b36cc5a6942b169614241ef8ecd17a250a25a5cb4d285636cc5a58d651afe3b3467a9208969738cc91192590c8e2ff4441920b0a4a2d34a158b4b29363b7c2158b7928552d2e7728bd91bee36cc9648d8b16762d2c6ab8b5f23be45a48078db316962cd46e291a0a01f403c766929128b24dcc18f93b307a63bfc7bc82e5033a425292cce331b663d3477685091b892f965ec8df322f62f948d54db399e239e49118db324b22cf476c8bfd0c8e3edc7a68ec717864a7c63e929121fa54a46788db31cf2488c59e8bfd1f6e191c7a68ec7253e4a44a158b4d1c2630147be9228aa532fbc500952919e236cc73c9223167a2ff47db86471e9a3b1c94f929128562d344c88f7caa5348a496095291e5e2eba94fccf115da2cec6d98e7924462cf45fe8fb71db249645e183d326e6496c94f88ff2452375460291911e5e3d6ca548f0f1dfe4d3c7164bafa9522eba675cf052867114c6854b3d967a50cc914899119d62c6c92d4b3d99e236cc63e955f167a50cc9149259137a4b8459d937314023a9475384a91322496c9d98df91dfe10846934b3da86648a46d9855915a61d0459e87b9221a4b4c4c8925b251e2c6c8e28ceb16a12cf659d9373167a262c678943324524b8492c8db31322496c9d98df9163633acaaf8eff256a10842ec8db92a492cf63a08ad30ab22cf495b948d204a2da499e8bbd242d50cea198d7ca77b17746854d7da5c22cec6e19372a8674b8492c8dd5286538764ed87731c394966678920b1b6639e491192591c264b846028d7ca4b32f0c9058db324b23cbc3db93bd20423b946f392b11d8e42649ae8e6b1baa3344a1590f7241142666d98de725623b1c8108ee516762f0c92c93bd241631f433d8f2f0f6e0f1476287b91c864e8c9b98a0121322cec9b98ee5178626445e89229285237546688d71224643dc30f8ddd15da36a474750999d324ecc70a8eff186a0b9484c8c451baa187c6684c45a4524a3c576920921be35c462286cd25c94a2e95481051cd1379e8108ee516762f0c92c93bd241619ec79787b70f72379c5dd8d01274626449b992291baa3344705912321ee187c9458aed1b5235c46ee8e8ea04333c492c920b0cf61ee48108db31cf2191c7db8f4d1bce2eec7638ee31a0235649d18b5b0aba2f4493a93132852480486853bd99e2482c6d98e7924462ff47db8de71dc61574678922317fa191c7a68ec71b6639e47db8ed92416496433d8f2f0f6e2f0c7718bb9277a545c8d891b324522e546b98d631b02334498a923d1c16053c92a8e529bcf220c9054ee399e23b8c67886471e9a3b1c6d98e791f6e482c63e867b1be2379c933888317763654680931317a24aa4a14942a9dc7191c7a68ec7230e422c6d98e791f6e482c63e92590cf61ee45e18df127363b8ca2c8c1b21fa50ac9d192771c5a4aa42278cbd2842303a92cccf118fa482c6d98df11cf2488c96b92591bce4c8c8ca8e2717fa191c7db8f4d1d3a3b1c9338d7725223e3c87e8d0b244a46d292cd2d718fa482c6d9922324b23b1c7a692b11ff6)))) (q (q (ReplayFast.packedGroup 6 0x2da46c295029aeb35d49ea8f4aa02b30ec80a4b6b97ba2dac5da8b5b238646bc6b291e119ea2c6c7924dd19bc6374470d85090ea24ce45db8d0116b137466f18df70a12374281dcb5f207537468128dd11ac63b9c5e58d63204a3b943238c7f20aa2da46c29075235e37bc9d98c3b174a40d430f903b277224646e88c7f249a322474f9151233a1a241db94631b5e5222773ced91dce4ee47268ee7277236148a18fb117a63e4c61d8e03042a4f9471d8f509c9b2da49ce87a91642393469c8ee11372450c9d981cd1aca35d481a8fb1029e36947c98f772aae41147018473249643743bf9046a0770f4c81d50559ba24e741b3871b00162c8469c90549ac7409477286471ba231fc9268ec927362ed48e191af1aca358c5ab93b916922d6ca248b1b1d452d5e5ab83d321653c969dc8b491d45454663f8dd11d3e3a748ce800b0f522c848a88f251dc233bc7e390df18663d829c4d38d14da4e2276fcedf20a551be76f946e96d72dac99e4e339c664aac6e792e728f2063ca2e814f256e2bb478a9229200234ac5fe86471e9a51547764bab9dbe2eaaa2fcedf28bd557e76f955f19e15226a448cf0a937526c90051fda93647f28f7d49b23dd40d691190349fef2dac7fb4ee59dbe3b9264dceed1c6548be76f922e9ea3488c7a84ed99dbe3b629dcd49b16d64ee274ece9d19e142eea4d8b6b21753a7e74f8cf097ab3b7c7198ee50c8e3d347764de39c663b7c6fb8c891dca191c63f8de31c262f547198edf1bc6384c63f8df7204a3b943238dd119363d3436d87510cc23b1c776923502663b6473a91c499373b7c6e88e1318fe3b94323924d193638e463f8dd1191230ec74b93ce9c733b7c5e88bcb1c2631fc6e890251dca191c9268ec9273638e476f922316d6526c63f8dd127223b94323924d19124d8471f8b69206a39c46a693b9277a3d347634e399db238e46e8924d1b56322463c93ce97ab3b5c7a68cc11dda36ac6e68bd51c362d747cc8ec922f22f340998a01256a3b643dc83c51cba004c65e8ec51c36385461a93a321be37747a54cbd997a4e6c3a08dab1862437c97a8ccd1b2a3d2a5eacdcd19823b5c7099179256a3cbc00593ce997b2ef43b9945a9bbb333497a4e399b56374463f924d191232746e18e390f7243a46ee8cbd29594ef676f8cf11dca191c74e8d7b0da24ef28e2cedf1dca191c764939b17a204cc76c936116d239c47a68ec72389378e7198edf1bee3b943238de31c363d347638eed1b5637345ea8edf244637346d590251c363b9432386db0ea24ce433092351d922d6461b939b1b2625dc5088ed922f2161474c93a3273201847a880ab0ede41ba6c9d2230ea24ce436d866116b237346d58e1b0cf64e8c74c8e251c5201847a880ab0ede41bc85691791d4e4ad25eaced719822f548bc8a011f323b245ae8d932736347c7cc8c7f19121ee499d8b5d197e36547a5533b999e4cea68fd0031f923b645b48a6d1a3d378e7198edf1bee3b943238de31dbe31fc6448ee50c8e37449268c9b1b5647244bb8a111db231e49e751c9a4462f2c63f8dd1249a32249d990351bc247249e74de39dae3d347768dab1b9a33046f1917903563b649e78c7f249a32243d48e37231635d47a58cbd2959333e6678ccd2959364e5de8d9296bb42c45ae8bf51e353e6663f92d3032a1ea47cc4bf597ea117c99d4b59a4963c6c64e8b58a46b48d48c38f27215941be61d8c7f1912502c594906ea30f2dac8c39173282e4534876933d177a38726f1ccc11b9a3b5c8bc8e39256a4cec3dc92232766378c81a4cc19982331499d4c79a4462f2c3d4946318f252b46f08c99206947266d5800b23921ea271fcdab1bc2187c74387b70b7e472679794ad1b864722a31c00b28c61ea25b4cedf1dca191c71f8b689ceb30ec6d58dd118fe1d048c78e75187e42ba74bcdab00161ea474b8f2f2816370c8ac4e9799763a5a9b0c9771b56374464493610e362b4c3dc8f2f1e2e3c64477800b213a53fc9528cb3197a38b465e8cbb19662b4c60883831426439c8748507035632b46589361078a3b1470f8765239a388a716c7b926c206ac4bb924b22f238b49f58ed69c7f3d347634df79bee142471f50cd9df233148668e289f8f3a1c7e38ddd1bbe43a42fe91589c7f37dc7098c7f1c7e38cc76f8c7f1bee384c7728647032a3d347768dcd1d2a3cbc0058fe49c7f3b7c77286471c7e326c79794e6a1932edc5ec90c89bef2bb45af83d319ea35bc85951c999664562908c00b279d30a676f8ee50c8e30a49088ec896d73b7c5b5549ba9363b7e76f9223885638cc91191c917fa191c7a68df7245236cc7768d8713222edc8e051c99bee48a46d991c9178a4a4477a8ecc978b38cc8e48df7245226445e28db328564aa461b92c924823bb47668f4d16e2461c8fc8647211630f495b8ee5267a14fc97592e716d240b477f51f9a39240946fb9229132250ac9548c3716e24cf429f8c3b178a36cc9758b6923f240b49058d8d1bee48a44c8928e9b1b363429f8c3b1bee2f1417284210bb25034820853b0fb23d6486d8f0b197a34da6c6ceff1dca191c77a8d8ca59338cc6fb922913224aa45ec8db3259245ec58d925aa4832f646fb922913222edc920917aa3932bb46fb922913224a3a954cdf724521e0434192a89bc7378c9ea4df79bee47249588e791cd6) (q (ReplayFast.packedGroup 6 0x4bfc7388bbd1a9642c46c48fc2a16342c478d8d9526ba04147349226977b43b49cd8bbd033a4a64835935d205e21d45cb8f2c9ce32df4906923d27360f4c73850e79796439a727d3dd0f72393c7674dad9dca191c7a68c9a990736446ec8c3d190636b462d8cb3214d311e6238d9096fb2df46c84c49989236426eccdd91b21312e6258d919b223bd46f14d919bc636440898de31b222f744c8925b1776366a849c029034e424a6c8cbd52abe378ca218ed91b222f2c9da8c2918763d4480a8e1b1bc6510c76c87410a7e37346418d911322496c4bf8e991bf221e4030934921264e6499f919520262da47058d8920ad405676c87410a7e30a46e68c831b56378c80a8e5d1cce2da4801918f2496362404a8e1312ea415a9dad3b51c3630da9dad3b51b9a320c908924d1d9248bc6f18bdd1b2235647728647132206745de8cf5200a30047a690d11d8e526c5d68bbf170a4a5261bcde31b22264467a8c3715da3b22908cc831bc62bb4908928f1e5e384ca734c3b815630ec6e68c83191236ac3a08e3d1e7628045948ca303e5424e8498ef8a32b37348ca4e5d9876322463f87b91e5e3a9c72e940b0016004c8ce92b91cc642b450294cc97372e6c5af90c89bc73b946f18f731f6e40942848bb31afe47028f7cbb31afe2e6c93a91ef01b214245f25025a04a378c6b78ceb17aa50cc7728f731f6e386c6608dd51dca3dcc7db92c11c362eec6424cc19dae330470a8d1ca8673b946f18ceb1ee63edc5ea8d6f1c363b249da8bb91dca191c7a68ec728663a448d991b11db235cc6bb8df51d3a31f414d948f0f723e141e2519591b63c5c8ca4e159c264cfc76c8bbb1c29321677286471e9a3b1c6428f6916d2236c78b4f699b023da48d952c1a5822eec70d94529f0b3e147628cef1702437a78bcf2f1cba3c5c4778013272533ae6b78ceb1bc63b7caaf8ed728de33045768b5f1aae304c6088e1b18fa19f468787b9078a4384762846d28b619f463e855919a9516ea2d8ed89c2b2f6440a917aa8b72eec5ec9275102a2e74a2d8e1508b5343e63e8aed1c12343c76c933f286d3b7e76f955ea8a72f64709897722f6205476c4edf9822304c6ea8aed1dbe514c3dc90e108da3cbc47783c51d8a3e1433e8c7d16be355c70d8ee50c8e3c1c4eb855320b63a746bb91aa9e0f30446098dd515da3b7ca2987b921c20f1433e8c7d1a1e3b642ac8cd4a3572eec93a91ab173a37d413b505b870e416c4e08f0699ab11b47628aed16be355c93a8b9d08b609dc66a8c612221514e33e8c7d15da3824a478d0f1db133ae77286471e9a326a6b7cde31dca35bc7b98bd51f6e33aca298ee51bc63dcc7db9389260a384c4bb8ed91df22eec5ec881522f630048bc5305a04a3b949c48de31ee63edc77286471e9a3b1c8668dd5190a2eec9828f2f1cba3c5c47780131b963a746bb922b1ed22da446d9392a8a73b5c66094531c264cfc859545397aa347677286471e9a3b1c6428d1d16d2374c46d91951e5e397478b88ef00264e4a68ecbbb1b023da468e945323654b0677286471e9a3b1c6ea8c85232a4b048c792d716d237bc3a08e9d1b023da476c938d27720ed46bd8d5d1a923efc7654dcb9e5e1edc1e28f850f7237546ef8dcaa4572eec77c8d1d22f246ca982cee50c8e3d347638c85232a463c96b8b690e823a7476c938d27723da49828d7b042648aa7b4c9631ed148ae6a48d0aa7274e4c9159096a2f3082c84953899dca378c7b98fb72712384c4bb8a111db245e440a8dd117764dd29c4cde327123b1c7ef8dc31c6245e26e1cfdf1b8645e29c4d3891e5e1edc1e291131d8a1ee49698c3b1baa32146d58ee51ee63edc5dd92cf197232d464e8cc51ba2502c6de8e871a6622047a9829b100237d49b191ab29ba36045ac833b16d14b3e9c48e3122f13efe1098d0a9c633cbc61d8dd51c6228043a0853f1f7d4e268128ee50c8e37546428f731f6e4b5c8ca918f1d3a2da43a08d771db24e349c493b916b20ed41a792cf206a37843e685d91d0e457c4dc9040a6c737548d8930511062da45ac88db232a3cbc47787b706764d8a675cd6f1d9206747728de31ee63edc76486471e9a3b1c9da8bb9170a33aa748cbb905323a4414c8bb927813a467488d0a9bbf31f46ea8dab25ae1ee479787b71bbd3b268128ee50c8e4e6c7648b7b22314f062298f04a76b4094772864716be2d6c9da93c09b97439c44b8dcb23b9377e9698ddf1976559ca568ddb21d137464838dd09adf3b943238d6f17a237dc6b74bd19e9a326c33e8c7d15da3b7c6f1955f1dae33048bc8ee50c8e3d347638bd11c26355c6098c111d4a304c6088e090f720f14870846d0aa635e40998ed89d4b2d7c68793531db23a9418f87b9078a4384762927508da2e749379114a5474a8c0998ed8a4df318413b4df79796384c6098c111bee49bc3dc90e108da49bc79787b7078a3b143dc867d1baa31f4576954921ce31a41c38c6100d247a46bc90e91db2376c91190a5211d31a6aa48c69179232ac8eed1dd21d137de77286471e9a326a859ced917b220545dd8c0122f6514e10592269a1f4e34a298d0e9adf2bb45af83d319ea35bc8594dd184164e626f1cde31ba237dc2848b5d176e31da6fbcde30a1237448128ee50c8e3d347638de31bee4ecc81a950316d64e743d490151db2450c8c58d74aa07) (ReplayFast.packedGroup 5 0x4e6a5eacce320692ece9b48bb32a9d35fe9b48d7f2a9d37c66f89369a6d22f549b48ee50c8e37646c88ee50c8e4da4aa18f4d193537666ec8f4d19352f565ea954f1ba62da46c08f7112c648ac6258c491b22553c64092b71d5e44345948dd316d23dc461c8ee50c8e3d347638b5911062eec7b44c39aa9e36446c08c39069e21bc9738d1923ae40d43a08d551f8621fc76c4f7196fa3dc26e9cd91221a1ee495b88ef0d16374c7e488db053648526eccdd91b222df4aa78aed1dca191c7a68ec7187252445b18ed9271a48f45dd8d9104d219f44478c391f96553c6b98dd51b062e32a48cd911bb2553c134867d18722d8ca488ed916b211cc4418bbb17b24a8c8bd5369a6d22f546258b7d2a9e3b943238c7d19f651bc5d58f4d1bd22ee47638d811a164c844b394ee98fb312c6248b7d2a9e364477286471ba631f488687b919f651bc7a6908b1d8e480c6858bb92a0e3a7414d948f1db20a649904f719dca3dc46854bab98922eac7fb864725fe422a6d1cd911b464eb29b4cd912a9e4da45768ee50c8e3d3464d8c7d0cfa38246e993b11e5e36acaa78bbb1b222df4aa78ee50c8e3d349b48c9b1c123cbc477867d18fa4ec44eb8ec71b464d4c9cd920d273e2e346bb8f891d3936ae76c8dab17762df4aa78e2b11de2bb45af8d571d4242eca4d92749b573644aa78dd91b5630f45af8d5716b219ec4419275173a47f4a8583d327462fdc7bc9430a6a7553c5be8c9b1c123cbc4778dd315da16dc5af8ec726a644cc81a8f0528124a6c6264ea19b22553c0bd8da31dca191c7504d83a1263b5a782d54f11f61574782539fa73e553a750cea11b0635dc76b8c7b1d393a86aa78d91171a424c7508ed6a6d32df4aa78aed1dca191c97f8f4d1d8e326c9b48b7d2a9e36445768ee50c8e3d347638ce3206a38bc9c68d4b27363b64906896328f63a74a9794790f714da6876923d26d24e6a6c5cd8b2a9f553ca37908aaa9f3644aa794a31dba37349dc8ee50c8e557c74e8bb720b937366c8954f256e338c9739034aa9f557c5768b5f17b22edc1e9954eaabf557c5ea94a31b222df46e6910d0f7231f484b9003256a3b648138e1314222054a2193b3039a2d7481a901728de38cc5368de8a12f31246258d91228a425c7ed8c8319722f2c85350279b224adc0059026a9473644a2f94a2aabf557c6c88c4715da3b943238dad28aa4f4476c938d21d63c0c6c88aed27a23b64a3a8ee50c8e4bfca2a938d21da3a4c9cd4f039e063d3476353d19b223764a2a8c3d28ea4f446d58c7f15da3b94323855927ba1ee4753940b0952393c87381ab063e40e47058e711e9a3b1a738cee50c8e))) (q (q (ReplayFast.packedGroup 3 0x2ca2624cb7d1892312c8a24cfb96fa312c67d510d96fa44346c852b796fa4adc6c84b7d9afe553c5be8d8b17664da4576937b1c5643345c690bb29362e6a866d54f26f6424c76b939f1c36433457693692a9e36444378c3d1b8a338c70990351b4e4b9ca3c87cd1bc2474c5e591590b7e44fc7998f7aa6f74da4aa78aed26f62d7c8f7537ba6d235fcaa78d9126f63b64772864d0a7e386c6e88883120e044c1058b59244e21bc2928bcb1caa41047128631048e26e471491591dc2356c9e34ee59afe36449b48aed26f63b6477286471e9a3b1c97f941517a94bfe5be8d7f2a9e2d7c772864725fe40ec91e90ed29de) (ReplayFast.packedGroup 2 0x2d64242936896b32d64483954e96b32d64089954e96b32d64105954e96b32d6476c9227069e4adc292904099f73dc467d8b5b2a9e35fca774f7196fa3dc267dcbab19f5368e6248da2a127424caa74bb3aa9e35fc5d98b8ca3834da45d98d7f238134668a28d18a56f21bc6c85041a0824adc3185145a21a)) (q (ReplayFast.packedGroup 1 0x3dc45d990931dae33ec6408e1b187a364270dce1b1b460d3c95b8d19208214945be8df11b3a443454d51c199f63dc45d98e1b23822d64441954e96b3) (ReplayFast.packedGroup 0 0x3dc45d9939f2382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080050000000000020460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080050000000000020460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,101,102,106,113,160,162,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b56,b80,b81,b87,b93,b102,b120,b121]) rfl
