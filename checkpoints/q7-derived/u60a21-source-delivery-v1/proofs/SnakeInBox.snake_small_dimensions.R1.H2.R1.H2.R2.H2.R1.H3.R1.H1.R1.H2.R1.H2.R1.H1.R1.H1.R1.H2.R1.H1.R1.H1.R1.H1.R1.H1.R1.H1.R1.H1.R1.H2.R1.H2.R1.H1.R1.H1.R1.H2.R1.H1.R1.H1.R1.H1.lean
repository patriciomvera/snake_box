import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 141304358969585)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4424109) (leaf 4440525)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1143928535577249675704961974350)) (leaf 4522491)) (.fork (leaf 693292364427837485998026178580) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 53331750363153)) (leaf 4210987)) (.fork (.fork (leaf 444985893593) (leaf 103916265447477)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 70927023808609)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4211023) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4211043)) (leaf 54303183)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1228113899115955198962762645616)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4292893) (leaf 4358445)) (leaf 58383297)) (.fork (leaf 110511187435657) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4473337)) (leaf 443509318355)) (.fork (leaf 58384725) (leaf 47245819920))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4505991)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70926889525345) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 455858856691)) (leaf 434515632827)) (.fork (.fork (leaf 107211712913411) (leaf 54843921)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 438945358537)) (leaf 39035280089091)) (.fork (leaf 464449839883) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 95118293082253)) (leaf 139103322218701)) (.fork (leaf 4473267) (leaf 55777923))) (.fork (.fork (.fork (leaf 43756789853) (leaf 990414902064898750246649167888)) (leaf 132506789159081)) (.fork (leaf 130) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 92919001391241)) (leaf 29140078370853)) (.fork (.fork (leaf 469013799703) (leaf 931005867666333557036501762104)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 55450203) (leaf 4292891)) (leaf 52231030431771)) (.fork (leaf 1188499817268455153417153937504) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 52642485)) (leaf 114912455172233)) (.fork (leaf 57105189) (leaf 4555183))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 46173003905)) (leaf 4522465)) (.fork (leaf 635) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1143923699357457876775989264462)) (leaf 134705007239381)) (.fork (.fork (leaf 17043571204103) (leaf 140203907735783)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 53286355050)) (leaf 629)) (.fork (leaf 53332555767837) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 119311441666247)) (leaf 95111849811981)) (.fork (.fork (leaf 132506789404841) (leaf 4407779)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 577)) (leaf 91819355463811)) (.fork (leaf 4424129) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1158785629216065251710269030484)) (leaf 54494462076)) (.fork (.fork (leaf 453979579121) (leaf 132507057823917)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53221707)) (leaf 101717107974313)) (.fork (leaf 4227417) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 124807791796355)) (leaf 693292364427837485998026178568)) (.fork (leaf 99516339658901) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4473303)) (leaf 67626341195803)) (.fork (leaf 473846227747) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 123709622395033)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 135805726941411)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 14844950634499)) (leaf 673482905652376172523805573128)) (.fork (leaf 58384693) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 51132727140421)) (leaf 66526426865737)) (.fork (leaf 99515801968661) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4587987)) (leaf 53331750412365)) (.fork (leaf 4506001) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 136904298930391)) (leaf 4587977)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 136904835899561)) (leaf 5021748))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4260159)) (leaf 990414901474535384244131266576)) (.fork (leaf 85214097530891) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 70926621089889)) (leaf 45631544647683)) (.fork (leaf 443643552467) (leaf 4571545))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 135804250415303)) (leaf 4268551)) (.fork (leaf 123709622493385) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 460154348287)) (leaf 141303956300021)) (.fork (.fork (leaf 53017886822) (leaf 4465183)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4489645)) (leaf 51944013910)) (.fork (leaf 31339638497305) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 131403384971407)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 58203051) (leaf 112705378295877)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 649)) (leaf 4571537)) (.fork (leaf 101716972740661) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 132506252353741)) (leaf 58186665)) (.fork (.fork (leaf 4276503) (leaf 141303419248833)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 4227393) (leaf 42334217674757)) (leaf 891386950410734484999266664488)) (.fork (leaf 1228113899115946189564484649072) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 139105067032699)) (leaf 58006419)) (.fork (leaf 4522451) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 57219891)) (leaf 53582199)) (.fork (leaf 101715094462601) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 119310501748873)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 120407060602907) (leaf 836910939368709853920291733522)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 107212249784323)) (leaf 4342043)) (.fork (leaf 129207986053219) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 39058595863)) (leaf 121509793849421)) (.fork (leaf 34636696870935) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1247920940039705221737177874552)) (leaf 871577492225609516479488393296)) (.fork (leaf 95111849844781) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1025081454921766890906921844766)) (leaf 99509627953173)) (.fork (.fork (leaf 141304224751841) (leaf 53332287348761)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 461630923525)) (leaf 56892171)) (.fork (leaf 58399683) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 57072417)) (leaf 136904298930377)) (.fork (leaf 4407767) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 58039191)) (leaf 58384669)) (.fork (leaf 68727329169461) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 846815668756404478836625522758)) (leaf 24740152582149)) (.fork (.fork (leaf 57465681) (leaf 4309347)) (leaf 4243739))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1084509830141125496230477217846)) (leaf 67627683438675)) (.fork (leaf 4432411) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 55974555)) (leaf 134705812644067)) (.fork (.fork (leaf 4587981) (leaf 841863304062557166928214392852)) (leaf 4235779))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4522395)) (leaf 4227333)) (.fork (leaf 935920755438411884356153589818) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 100615985504407)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 92918464454791) (leaf 1105924)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 469148033815)) (leaf 134705544077493)) (.fork (leaf 4260169) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 55237185)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53008689) (leaf 53401953))) (.fork (.fork (.fork (leaf 49796268086) (leaf 812149115899509319876720754696)) (leaf 87421577486363)) (.fork (leaf 807196751205662006868798095366) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 906244044492249402425136169006)) (leaf 139100905971885)) (.fork (.fork (leaf 54663675) (leaf 437468783299)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 470893077275) (leaf 123709085556937)) (leaf 445254361817)) (.fork (leaf 52212482138) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1109252612881106658073752371264)) (leaf 4260193)) (.fork (leaf 4292907) (leaf 4473289))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4440501)) (leaf 4440493)) (.fork (leaf 121506572230797) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 140200686117023)) (leaf 46732801122309)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 657)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 127005338443943)) (leaf 250)) (.fork (leaf 136901614297269) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 56154801)) (leaf 4588001)) (.fork (leaf 58022805) (leaf 133))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 643)) (leaf 24740957888517)) (.fork (leaf 132507057627309) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 85218258280459)) (leaf 54532587)) (.fork (.fork (leaf 4440533) (leaf 53332555702301)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 467537224469) (leaf 57990033)) (leaf 4358525)) (.fork (leaf 53823291506) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 127004935774343)) (leaf 137997233119347)) (.fork (.fork (leaf 44535388905489) (leaf 138003542139035)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 56367819) (leaf 136904835915945)) (leaf 4596271)) (.fork (leaf 99517816021045) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 127008962797667)) (leaf 53331750395977)) (.fork (.fork (leaf 134704738771141) (leaf 4571567)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 56679153) (leaf 4555237)) (leaf 70927023743073)) (.fork (leaf 121509793800269) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 26)) (leaf 70926621139049)) (.fork (leaf 140204578660475) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4342099) (leaf 35736342732825)) (leaf 123710025162911)) (.fork (leaf 4358505) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 42951385169)) (leaf 114912724033613)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506252353737)) (leaf 4506063))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 67626072694811)) (leaf 141304224555201)) (.fork (leaf 4243811) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 30239321546759)) (leaf 52822711)) (.fork (leaf 99509896388629) (leaf 43085619283))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4358443)) (leaf 56138415)) (.fork (leaf 841863304062539150880236142612) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 67627683438643)) (leaf 57645927)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 7129)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53332287299657)) (leaf 131407143362735)) (.fork (leaf 931005867408065628105368862776) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 112705378295821)) (leaf 4530727)) (.fork (leaf 66526426865689) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4260135)) (leaf 732911280207620468745741565960)) (.fork (leaf 970605443289509498214958530568) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 475188568873)) (leaf 4424165)) (.fork (.fork (leaf 53565813) (leaf 464584073995)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 54139323) (leaf 55630449)) (leaf 436126442177)) (.fork (leaf 99509359501333) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 16084238292916330507)) (leaf 124808194449539)) (.fork (.fork (leaf 4522423) (leaf 95115071037483)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4563499)) (leaf 112707257376845)) (.fork (leaf 46734143692805) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 48930482233367)) (leaf 4407703)) (.fork (.fork (leaf 623) (leaf 56515293)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 58384681) (leaf 130306155323469)) (leaf 111610833232003)) (.fork (leaf 76425118900227) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4588003)) (leaf 4407783)) (.fork (leaf 53332689936415) (leaf 4325687))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 86322064891931)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424149) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 16 7 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4342045)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 633)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53598585) (leaf 4538849)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 1158785629363652716749034520660) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 466060649233)) (leaf 70926620958785)) (.fork (leaf 127008828317795) (leaf 4440451))) (.fork (.fork (.fork (leaf 4538779) (leaf 125908377215173)) (leaf 473980461859)) (.fork (leaf 4276533) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4522393)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 106115288703129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4407727) (leaf 4538831)) (leaf 4456953)) (.fork (leaf 16079734143533146123) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 57730333745221)) (leaf 46843117578)) (.fork (leaf 44535523123217) (leaf 4227345))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 66528037642313)) (leaf 4506085)) (.fork (leaf 1129071441495703231432567619656) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 96216999387271)) (leaf 103915460059181)) (.fork (.fork (leaf 118208171532423) (leaf 4506057)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 4522453)) (leaf 87421443301511)) (.fork (leaf 4588017) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140204578824415)) (leaf 58384717)) (.fork (.fork (leaf 141304358985951) (leaf 47832447000599)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4587983) (leaf 827006209981051255601953849414)) (leaf 599)) (.fork (leaf 56908557) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 72019286777859)) (leaf 4227353)) (.fork (.fork (leaf 47834058006599) (leaf 119311441666201)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 54696447) (leaf 767577834835439091427274276902)) (leaf 55958169)) (.fork (leaf 57416523) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4358523)) (leaf 4587989)) (.fork (leaf 117111747322053) (leaf 4440517))) (.fork (.fork (.fork (leaf 4571561) (leaf 53332287234073)) (leaf 4456945)) (.fork (leaf 871577492225609516479488393248) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4555249)) (leaf 141304358772929)) (.fork (.fork (leaf 4374801) (leaf 141304224768237)) (leaf 4325657))) (.fork (.fork (.fork (leaf 455724622579) (leaf 16516702610843853027)) (leaf 138004616012003)) (.fork (leaf 123709085556881) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4473305)) (leaf 57088803)) (.fork (leaf 4440475) (leaf 53746059))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 58384737)) (leaf 69823350956087)) (.fork (leaf 4555201) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70926620958809)) (leaf 4497955)) (.fork (.fork (leaf 4227457) (leaf 70926889590881)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 140200686117047)) (leaf 1109271653573455062324326301760)) (.fork (leaf 140204578824383) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 66526963769429)) (leaf 4325661)) (.fork (leaf 4325729) (leaf 4276553))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4211031)) (leaf 4407803)) (.fork (leaf 57449295) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 693292364427837482149534138376)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4374849)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 475054334761) (leaf 140202833862863)) (leaf 122608365592731)) (.fork (leaf 4456905) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 101717107974297)) (leaf 55253571)) (.fork (.fork (leaf 136905641205941) (leaf 4473257)) (leaf 4211015))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1109271653573455062323789299776)) (leaf 70926889394241)) (.fork (leaf 4424105) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4260151)) (leaf 4505993)) (.fork (.fork (leaf 53330676293661) (leaf 54499815)) (leaf 172))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141304224686305)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 40266702889)) (leaf 35737953542169)) (.fork (leaf 112707257344069) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4538769) (leaf 106115557138605)) (leaf 46440415236)) (.fork (leaf 455456154355) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 29139004497941)) (leaf 787387293610801321311109234718)) (.fork (.fork (leaf 58384665) (leaf 66528305913909)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 72019286745091)) (leaf 931005867666333555936184696888)) (.fork (leaf 118208171548823) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 451026428647)) (leaf 69823350956063)) (.fork (leaf 1247920940039705221736103870584) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 34638307581975)) (leaf 807196751205625974773244248070)) (.fork (leaf 48934106505241) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1188499817268455151218130681952)) (leaf 129208120270947)) (.fork (.fork (leaf 70927023349823) (leaf 53975463)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 4325761) (leaf 105015105904783)) (leaf 139105067163771)) (.fork (leaf 112711552868493) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 123710025179345)) (leaf 114912724066449)) (.fork (leaf 53332690018391) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 140202699514015)) (leaf 767577834835439091427274276886)) (.fork (leaf 56531679) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 136905775325399)) (leaf 4424161)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 57629541)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4489629) (leaf 140204444672215)) (leaf 1158785629363639204299945443412)) (.fork (leaf 127007083520135) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4456951)) (leaf 132505178546321)) (.fork (.fork (leaf 70926621024345) (leaf 585)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4456857) (leaf 15971647750865510403)) (leaf 4325755)) (.fork (leaf 473577759523) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4292929)) (leaf 4407759)) (.fork (.fork (leaf 4292909) (leaf 57432909)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 43435608825863)) (leaf 66526426882133)) (.fork (leaf 437334549187) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1049828770395719859609753681960)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44) (leaf 4358465))) (.fork (.fork (.fork (leaf 4374827) (leaf 53025075)) (leaf 31339772813337)) (.fork (leaf 85214231748619) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1084492905179650891422031331382)) (leaf 35736342732817)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 737863646672391243276268879882)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4538837) (leaf 4489713)) (leaf 4456879)) (.fork (leaf 29138736029701) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 441898509007)) (leaf 965653078595662189055595044870)) (.fork (leaf 575) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 4407775) (leaf 55040553)) (leaf 119309428007063)) (.fork (leaf 4555177) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53385567)) (leaf 4506061)) (.fork (.fork (leaf 21441483431939) (leaf 127005338427527)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 16084304263614980227)) (leaf 112705109843981)) (.fork (leaf 132505178595533) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 35736342749209)) (leaf 439079592649)) (.fork (leaf 4374789) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 40132468775) (leaf 443777786579)) (leaf 54680061)) (.fork (leaf 35737953558581) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 136905775440055)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 31339772813353) (leaf 120406926254107)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 673) (leaf 118209782145159)) (leaf 110512261111943)) (.fork (leaf 4522497) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 891386950410734484999266664520)) (leaf 4440531)) (.fork (.fork (leaf 457201197817) (leaf 4456849)) (leaf 4210983))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 99509359386645)) (leaf 18144022437905)) (.fork (leaf 48856629288) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4391293)) (leaf 136905372803303)) (.fork (.fork (leaf 42334217707533) (leaf 87421711769627)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 53328528744465)) (leaf 653)) (.fork (leaf 141303956250817) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 50064736314)) (leaf 127008023060679)) (.fork (leaf 1079557465668652625655670014100) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 950815326183454880137059500096)) (leaf 136903762026697)) (.fork (leaf 1059748007188411278803332268172) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4407683)) (leaf 68726792233005)) (.fork (.fork (leaf 7194383321030331514884) (leaf 118207768879239)) (leaf 4522391))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 46574649350)) (leaf 140200686117039)) (.fork (leaf 4588027) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 140203773255855)) (leaf 123710025179351)) (.fork (leaf 48051224604) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 48934106112023)) (leaf 140204444672231)) (.fork (leaf 101716973494325) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 138004750229731)) (leaf 132507192058031)) (.fork (.fork (leaf 4473321) (leaf 4342031)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 57285435) (leaf 445120127705)) (leaf 55056939)) (.fork (leaf 70926621089897) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 16408554645524209763)) (leaf 4407743)) (.fork (leaf 1143928535577249675705230868558) (leaf 56498907))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 693292363247137775041065943048)) (leaf 4325655)) (.fork (leaf 80823433846787) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 679)) (leaf 72019286728707)) (.fork (.fork (leaf 135805190037703) (leaf 18144022454287)) (leaf 57269049))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1257824460501553204927940493436)) (leaf 131407277777123)) (.fork (leaf 128106594902153) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 48934106603545)) (leaf 128104447402121)) (.fork (.fork (leaf 131403384971431) (leaf 56924943)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 54352341) (leaf 85221748859011)) (leaf 452368769771)) (.fork (leaf 83022322917507) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 137997233135739)) (leaf 141304358985975)) (.fork (.fork (leaf 51407077454) (leaf 99517815234611)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4563499) (leaf 625)) (leaf 136905372803301)) (.fork (leaf 4407711) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 119311441764563)) (leaf 4440573)) (.fork (leaf 70926889607261) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 122) (leaf 1064700371882249584611597336622)) (leaf 4260129)) (.fork (leaf 101716973658265) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1138976170883411369896697168012)) (leaf 66526426767385)) (.fork (.fork (leaf 56548065) (leaf 58384705)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4243741)) (leaf 66527500640329)) (.fork (leaf 4358441) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 762606125262424593148619816980)) (leaf 4522397)) (.fork (leaf 140203907735727) (leaf 4424073))) (.fork (.fork (.fork (leaf 4571523) (leaf 1049843277800703140339202981928)) (leaf 671)) (.fork (leaf 47830836371463) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4489647)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 62125695672361) (leaf 1262776220732490710621275799678)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 435992208065) (leaf 673482905652448238364382052364)) (leaf 30238650343447)) (.fork (leaf 53332287348809) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4243717)) (leaf 955748349207967563039883952259)) (.fork (leaf 56187573) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 57056031) (leaf 4268551)) (leaf 72018749874179)) (.fork (leaf 1228113899115955198964373258352) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4465183)) (leaf 615)) (.fork (.fork (leaf 67626206978075) (leaf 47380054034)) (leaf 56351433))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 66524279136309)) (leaf 822024830477183337389646970892)) (.fork (leaf 4374813) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4260111)) (leaf 98416693764227)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4555257)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 56875785)) (leaf 53332287332425)) (.fork (leaf 4497955) (leaf 122609976631495))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 42280214599)) (leaf 645)) (.fork (.fork (leaf 53205321) (leaf 1188490447982663666200514658400)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4325757) (leaf 21442020302851)) (leaf 473443525411)) (.fork (leaf 138004481728715) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 53332690001999)) (leaf 639)) (.fork (leaf 53330676293663) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4506083) (leaf 1010224360840251973481320742936)) (leaf 14844816416771)) (.fork (leaf 100615985488007) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 56695539)) (leaf 5014110)) (.fork (.fork (leaf 136905775554777) (leaf 713101823203226734181224775704)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 141303956299993)) (leaf 114912858317001)) (.fork (leaf 128108608643271) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 990405230067978467210733617168)) (leaf 45501833335)) (.fork (leaf 137997233119323) (leaf 56711925))) (.fork (.fork (.fork (leaf 48453926946) (leaf 5021876)) (leaf 4473301)) (.fork (leaf 57039645) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4391267)) (.fork (.fork (leaf 106115691372719) (leaf 33538661785629)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 58219437)) (leaf 841863303177095435342177665044)) (.fork (leaf 655) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 45099130993)) (leaf 4276521)) (.fork (leaf 4235779) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 44964896879) (leaf 66524279119897)) (leaf 41877512257)) (.fork (leaf 86322065793051) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1208304440340565946931072008296)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 69827243728991) (leaf 99509896421429)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4276485) (leaf 76424849481731)) (leaf 121510330736837)) (.fork (leaf 641) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 478275953455)) (leaf 48934106603603)) (.fork (.fork (leaf 100617059377319) (leaf 109410601984131)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4571575)) (leaf 4555235)) (.fork (leaf 583) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 54712833)) (leaf 99517413531813)) (.fork (.fork (leaf 4243837) (leaf 4276569)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 454113813233)) (leaf 85214231765019)) (.fork (leaf 68727597867061) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 841863304062557166928214507588)) (leaf 136905775440087)) (.fork (leaf 95115071037453) (leaf 58384695))) (.fork (.fork (.fork (leaf 4424185) (leaf 112707257475149)) (leaf 970605442699177659059233914888)) (.fork (leaf 136905372803273) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66524816023605)) (leaf 468879565591)) (.fork (.fork (leaf 130307497500845) (leaf 137997098901595)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 119311307448473)) (leaf 123709622509769)) (.fork (leaf 4325697) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 57809787)) (leaf 35736342749201)) (.fork (leaf 4530727) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 53926305) (leaf 137996964618331)) (leaf 136901614280857)) (.fork (leaf 140204713140347) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53332555735117)) (leaf 68725718556749)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 11545744547843)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4424089)) (leaf 4571547)) (.fork (leaf 100617059360903) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4440477)) (leaf 53332555767885)) (.fork (leaf 141304358969569) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 123710025113807)) (leaf 4301323)) (.fork (leaf 437603017411) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4571565)) (leaf 55401045)) (.fork (.fork (leaf 4424177) (leaf 29139004465157)) (leaf 4260225))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 43431850270727)) (leaf 53330676293649)) (.fork (leaf 136904298930329) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 132506789388489)) (leaf 44535388905541)) (.fork (.fork (leaf 647) (leaf 140204577906811)) (leaf 4522493))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 34636696870927)) (leaf 4424093)) (.fork (leaf 55073325) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 135805324288227)) (leaf 457066963705)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4260113)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4489723) (leaf 67627817787491)) (leaf 53942691)) (.fork (leaf 18143888236565) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 85222151577731)) (leaf 43432789811215)) (.fork (leaf 139103322218653) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4571585) (leaf 16516641038191779955)) (leaf 139104127393965)) (.fork (leaf 52883652708) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4424137)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4489697) (leaf 110512261243017)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 4506097) (leaf 4227369)) (leaf 1188499817268446144018875940960)) (.fork (leaf 70927023825015) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 47830836387863)) (leaf 56171187)) (.fork (leaf 990414902064898750246514917392) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 117110136348821)) (leaf 74225826193411)) (.fork (leaf 138003407855771) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 673482904471784551806394269704)) (leaf 464718308107)) (.fork (.fork (leaf 461496689413) (leaf 871577492225609516479219892256)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 53331750395921)) (leaf 1049843277800734667185996464168)) (.fork (leaf 132506789388457) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 136904835670185)) (leaf 4260161)) (.fork (leaf 136905775308983) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 119311441272983)) (leaf 55433817)) (.fork (leaf 4391241) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54155709)) (leaf 138004481663099)) (.fork (.fork (leaf 55614063) (leaf 4211055)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 460020114175) (leaf 127007486189767)) (leaf 454248047345)) (.fork (leaf 57613155) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 85214097530899)) (leaf 98)) (.fork (.fork (leaf 4276505) (leaf 4489665)) (leaf 681))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 139104664461493)) (leaf 123709890928845)) (.fork (leaf 30238247673863) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4555259)) (leaf 62129453998121)) (.fork (.fork (leaf 4473317) (leaf 1129071441495734758279226654792)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4260137) (leaf 92919001325703)) (leaf 4210959)) (.fork (leaf 4506031) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 688339999733990172990103502854)) (leaf 69827243532351)) (.fork (leaf 50601672770) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 141304358904033)) (leaf 470758843163)) (.fork (leaf 665) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374799) (leaf 57596769)) (leaf 35737416605737)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1158785629363652716749034913876)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42817151055) (leaf 87421577420827)) (leaf 4473241)) (.fork (leaf 137997098901619) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 78624276406403)) (leaf 4309253)) (.fork (leaf 464852542219) (leaf 4424141))) (.fork (.fork (.fork (leaf 4440523) (leaf 72018481422339)) (leaf 727958917284696619459446849542)) (.fork (leaf 4473315) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 141303956250849)) (leaf 52229017165851)) (.fork (.fork (leaf 4210971) (leaf 85218258296859)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 2163392811492445440261135065858036871672676356)) (leaf 42336097181701)) (.fork (leaf 70927023611969) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1163730740281207899548793618518)) (leaf 120407194820635)) (.fork (leaf 45636067449) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4555261)) (leaf 4309293)) (.fork (leaf 4243763) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 118210990497927)) (leaf 139103053652125)) (.fork (.fork (leaf 123709622493337) (leaf 125909316690019)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4506029) (leaf 970595771292620742025836265480)) (leaf 469282267927)) (.fork (leaf 120406926319643) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 43891023967)) (leaf 53332690001951)) (.fork (leaf 57662313) (leaf 4506087))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 46734412161093)) (leaf 85218258313243)) (.fork (leaf 58384761) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4440541)) (leaf 53778831)) (.fork (.fork (leaf 105014032031895) (leaf 732911281978543932467369508872)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4588005) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 105015642808479) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 109411541508227)) (leaf 140202833862815)) (.fork (leaf 4571549) (leaf 470356140827))) (.fork (.fork (.fork (leaf 55220799) (leaf 4366867)) (leaf 792339655980340863884071403552)) (.fork (leaf 135801968320663) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4456895)) (leaf 96217938911367)) (.fork (.fork (leaf 130303739125805) (leaf 4292941)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4440571)) (leaf 4407799)) (.fork (leaf 631) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 95110776053797)) (leaf 87420906365063)) (.fork (leaf 1049843277800734667185862017064) (leaf 4276579))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 121510330736797)) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 931005867666333557035696324664)) (leaf 54876693)) (.fork (.fork (leaf 113811198697607) (leaf 473711993635)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4325659) (leaf 53332287348821)) (leaf 95115071070253)) (.fork (leaf 53959077) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 443375084243)) (leaf 58384685)) (.fork (leaf 135804653084887) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53762445)) (leaf 1178595087991454503742496538716)) (.fork (leaf 80814775779332) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe41828289032a1c246134c5586fe2d7c5ae8b5918a61ebc50d85c91552311c36c8c5509e931966258c450aae228c4ff80c70b9228e46154c67979a244435d856917962f1c6338c1d14ca30845e58289032a316c3848339184e11dc182838d0b6a12b414f813918c9319e17c803b053e04e461fc3d7187e0822632c51f0411317e4748bcb18bd318e14b87ab176a2ee44774c6191d2317e4ac820898b730745328b41167a0a240ca8709184931766228adb15b22b4c62e8ad915a6314c1598b871716316c3294c5d94362e245c782b30ca61c740634c5b98621c7412d8c5993fe315e2e48a3898ab25442104c53988a0dfc06387af0e3a17243298a391722096c6184c519322191c15b4c31938630c454f8aa1126613d404684a49863306c47080ff0fe602344998aa509e9313e6258c45189e155c4ff85c91146031c6158a3904b6023461884f5159a2e2c1594c318d5a155c4ff85c9018e228c6184c4f988a312c4518557018e2b4456b8c4d85662e1c3294c4b8d5a311610a8c4990c6096c4e18c4718922a845528c449893312416c876f10c60d0c12d8a1b011a2d6c27a4c4981fe12944708c1b153e24cc5aa8b5709ea286c33a83430edd311e5518aa7188b296460d893318871fcc4704c4185f20f442324c3f8a3e1fea61ec45f06fe04543c68a5d0bc6037c4d180f511a530ee22f8b93171a30ea619c8e90c1625643fd8c32987729f401c863f1873194c56682b2986f108427a4c3582e612b433d851f18670f5c5e182089863194c6158b91147213d412d808c985b26ec6164c2f8ce230b63c5843a985730ac5668ad505662e2450d4c2b8ca62e1c5c782b3159e286a614c45116721e8a613cb3b167e30962288bf90f45308e1828b3b12222fec2284c2193d2307e4bd8c1d94ca0da260dc6f90bb930661b68578982f22342bc4c15833215e2609c62b0af130461468578981f1e642bc4c0d889615e2605c03f0af130265168578980f1b242bc4c05848215e2601c579081e072a600c579058a072a5ffc5790fb6072a5fec5791192072a5fdc5790afa072a5fcc579074e072a5fbc5d70cb92fd6113865c97e71d1c32e4bf187f219725f7c05d0cb92fb6528865c97d71f64377857897d31f641ad857897cf1f64439857897cb1f64296857897c7082c3ec4be194621f625efc6cf0fb12f7619d87d897b7215c3ec4bd98a161f625ebc6670fb12f563f287d897a712643ec4bd181e21f625e7c72f0fb12f363ec81bd091d2f2e3ec82b5091d2f263ec847d091d2f1e3ec8a1f091d2f163ec8329091d2f0e3ec8845091d2f062bc81e501d12efe2bc83b701d12ef62bc801b01d12eee2bc8a8501d12ee63ec87e107412ede3ec849507412ed63ec80ef07412ece3ec88d107412ec64ee865c975f0f4c32e4bad8cba00f41614bab8cba08fc1614ba98cba1d641614ba78cba10341614ba58cba01e41614ba38a3a03a25d0c17101d12e7e30480e8973b097c0744b9b877203a25ccc47501d12e5e0748a1311892e56074831f11892e4e07484ef11892e46074892f11892e3e07485d911892e36074822911892e2e07483fb11892e26074805f11892e1e0748a5311892e1607487e707412e0e074849b07412e0607480f307412dfe07488d707412df638d865c96f70df432e4b79914219725bbc3a10aaa03a25bac3a1034a03a25b9c3a1131603a25b8c3a10c7a03a25b7c0fd07412db646f83a096d716441d04b69803a0e825b3ca8707412d9639483a096c70e2c1d04b61915e0e825afc3a1125200025aec3a1044200025adc3a107e600025acc3a100ae00025abc3a10dd200025aac3a106aa00025a9c4cf03952d4610381ca969f0cdc0e54b4d8596072a5a5c7df03952d260e58a970af12d1e0e587330af12d161cc81ca9687072c4d385789683072c15d8578967f072c2428578967b072c51385789677072c19785789673072c4258578966f072c432848e966b072c28c848e9667072c0b7848e9663072c4ab848e965f10cc1614b2d8d0e0b0a595c231091d2ca60e5813b11892c9e0e5892511892c960e585d111892c8e0e5821b11892c8653d82c2963f05e41614b1d8c260b0a58dc26b05852c663be82c2962f10bc1614b15858601f432e4b138cc20b0a588c2c3058e1972587c2c309221972586c2c30afe1972585c2c303a21972584c2c307521972583c2c300121972582c2c3152a1972581c2c3117e1972580c2c301c2197257fc46105852bf62b088c495f706b44624af9932e231257bc2a911892bd63e288c495e711bc4624af181a22312577ca0b11892bb635b88c495d701644624ae98dd62312573c35711892b96462878301d12b8e462809b01d12b8646289d501d12b7e34288c495bb231440280e895b7231408580e895b323142cf80e895af23141e180e895ab231401480e895a7231453780e895a323141b880e8959f231444780e8959b23142a380e8959723142788000959323144988000958f23142ed8000958b058c1614ac392920b0a560c5f905852afe12982c2957b1d941614abb88320b0a55cc0010cda231255bc52100012ad64ad80009567098c0004ab18eee0002557ca6700012ab6000890707412aae00085b707412aa6000884d07412a9e000893d07412a9600085eb07412a8e000840b07412a86000807707412a7e00089af0741) (ReplayFast.packedGroup 6 0xe4a623cccd188d382e6b487369c130efc1744e0785e2053403686229c0b05340368972985f34546174e039a560482616ca1514a930be20e876b185e04f46164e019a56080a6ffca8b1bfb0b84610c1731847308c610829e9bcf02fc44c8de711f137ee30d812d096e37e638887a69bef117c1bf82f11bbb37743114df58e2237ce1fe8df18c3612da6f7c04f1bdb36d435c4c6198c222d40214deb8526020a60fc3d1183e02ea6f4c9951059379e30d8969096e05743888de305260b340414de58abe1bc26f1ca2f19be1b2a6f0c7cf108d377e4ff8557098225cc6eec06d11a605343f4857308fd376e23f814d00d937661df81749baf2ff460184511883244460e8c410b9d365e6cb82809bab33e45d8821c9ba72e145dc8bbf03a53746082899a9b9f268c6e6c78d01be178c52e4dcb8ff615a2611c2190272308c2324dc984022eba6dbc085149e36dc3b04dc7820a0f5a6e2c6571b87288411c87010882312a6e0ca59126536fe6a184c10f1a29742f180df134603d43b1820f0b7e17dc24e87e9072e15cc3e7847f108e0534202806d0316188c4f182f100721c7422f89ff026a17246158951186e286c51c825b1b0a0b3a6dec15d010625a422b8dbb91f222626dcc55f039936de40d831c9b6b0e6c4914db389ca04da6c3cb7b1b0d36c666681c89b5f09ec6d6c8d303b21fa445e4da59b4a2a7c49984a5189e13043c68a5d0bc6037c4d180f511a536ae5a384129b53333c5e383910e5a0c6450488330b7232fc5b88b75175d314e6228c530e3a286c5c786529b4f15dc5b282be95df061c57782789b4b306c47080ff189e13043c68a5d0bc6037c4d180f511a5368e6a98a1a9b4327fc2ab84c11b3f1e344698a5d01ea178c4d180de9b3b2d5427a4d9b8b921ebc1594d998502365e52e85e301be268c6cac0f511a5360e40682590c4e2dec66783770d8a360c0e44d619ac22a726c9cd29059a249c66481589b2331ec5618c870ade31da6c1c3a31b0606fa6c7cd7b124536361d6814b1269362e69c895d0c9a2902623ccf1118530de5548c37188d30ae1bf86d907ce17244ff87af0e3a30aa6bbcd191aed362631388c29b0f1b140df4d8596b22d746184d83932a07726b7cb7b065a35fc6b789a09b032dec1968d7f1ade0ada6bfcb7b17ee1284196882a9afb31fc5838ac516422b842f480750222088c3fb8c769af70e6c54e4d79903628026bbc189117135d60f488e714121d3c29b4d73877e110a6b8c995075935be500881b152535b62af85889ad71b144154d69903608126b3c205103615d26b2c74f126a28244ca88e7075a07a466c86509ac71ae46b0c39b0029357e1d884e5001d357654e8d5b87362a3a62acb5f16ba286c5548ad5188e13d462a84211856254438e8d570db1356651c8a1a98b32b34567865314361c7462c4d5793fe17226aacc450aae13040dd4d539472096a625c1bb11fe069c6254d51978e2f2c1eb820912b20412611c91117f62ffc6118d450f462ce459f8d4e98471c8426482890c520be41e88c229a9f11441828c1d1a9b0be41e84d4b9a8a1e8a61fcbc7179630fa6a4c28905f20f4423283ed0b9e280c4888a7f17f6351e264862908a135165328708983b30740ca4c1f983e02ca6a1c8a3189531160638c44989324846244d418df225ba69fc0ab13c134f634782ee9a77202c25d4d39822623ea69bc5ab03f534d61e780349a6729e438b4d3186f6227a697c553034134b64c486389a570a5c3d54d2988b6030a693c9f90d49349618388249a47136c0974d2187c2012268fca350da5347619f885a9a3714440b24d19929617ea68bc2550ed1345620d80889a2703e446e4d118b1a078a687ca830e4934361c388a89a1726443234d0985461efa683c559185934160d48c2c9a07263c6164d018c8630b267fc29d185933f63dc8c2c99f71be43af4cf9985a10e432e4cf7985a029c32e4bb1976230b267ac5a7185933ce0fb8c2c99e30f2c6164cef806230b2676ca75185933ae3898c2c99d30de46164ce7913a30b2672c5511859338e0cf8c2c99c30b4c6164cdf985a1fac6174cdd985a03dc6174cdb985a07846174cd9985a0ecc6174cd7985a005c6174cd5985a2a046174cd3985a1c8c6174cd1985a0e146174ccf985a1e4c32e4ccd985a111c32e4ccb936e30b2664c6691859331e1688c2c998b1be448f4cc38df2171a660c6f907c932fe37c84eb074132f61f48c2e997728f46174cb9868e30ba65bcc2f006e0b0a590cb21185d32d66178719058532ce4fd8c2e99631a9c6174caf861230ba656c827185d32ae26e8c2e995304c46174ca7923630ba652c5c3185d328e1098c2e99430f8c6174c9f985a1c9c6174c9d985a0e246174c9b915630ba64ccc2f0aba30b264bcc2f132630b264acc2f054a30b2649cc2f0f8230b2648cc2d08d230ba647cc2f019a30b2646cc2f140e30b2645cc2f062a30b2644cc2f149630b2643cc2f0f620b0a57fcaff185d321661782b11859320e23c8c2e990303646174c7f942e30ba63ec6bd185d31ee1918c2e98f320f46174c778df207b263acc2d185e1a3c234855d05de1ed43824c738d4215342d2878904ee23e40ae8899124e115c0414c3d987a04d2638c821059d31be209845098db30b443083cb11761a24635c01518d30e6c2974c2198423074532803b0b6a)) (q (ReplayFast.packedGroup 6 0xd043e64f07970e2cf42288c570ec6011c350854d0b4a02943798b4111a61e8c7838d45133618a42648d509e0f2e345c58b8910760c8452a83390f122b640dd88f90ca6226405f8dbe9e0b34a45dc8bb3027e34044284ec9901a189c6898ccd1a163b2445d4f039a7e32dc1a98a490176010c65c86b11b553c063358396962331ec5888b43190e31dc2cc82fb10822caa61acb4316822cf461a4eff9a2a253261ccd3f0f01311662282b29a872dcc5ba860c9b43343c13a4d9796b20b3c2df87631a1e06ec6cb8da1129e0e4a6aac1bb17262e342608d551a8630e26e1c0f51b85374e69388cb1ba53bf65bd8bf10d8a06fc1a48efb9bd2077277ccae104453bde5dd8bc110553bd63c38cd913b53bce3c68a5d0bc6037c4d180f50bee251c3f487e30ae632a47024ef196522c8c596856f0a35356651c860298a72a845548aad15a22b5c52c8c4d1862314c2e4825b17123562629cad115ae314c1594eef93d61d6c5894eed8bce13ea775cd150bf93ba641d8a549dcf1e2447c4c1f983e0c1276cccf7198e2df43f781e89d73313475c82b29b7702fc3c48dba98bb1aec1fe861b096e1c443d38c0115560b3c09681bb0bee36943b185bf017e226447c878914aa285419c8c5d1db2234a772cd23176a2edc1794ee389a2324434d4ec79a263b1a6b5cbf11ad53b865688ad7189a04543c68a5d0bc6037c4d180f511a53b7e025851502d630dc1f38a1a98bf182c256838d01ae08ac0c282eb005a18d448a88210f4e0b3c3888c5f096e15a430d86bb07f93b7607f84a511c224cc54f8c1a986b35246208d4a984f309c61a4edb8b7e094276cc7e905e23b5e2b98ddb9bb6188a76acd1f149e2d9c2ea4e2188a21e8c4438e20989b0dfc4ff87af0e3a3132769cbb11a3222e26a6cbb717662fdc339882a98b72d0c62d8d4d06093b4610785f698af2d646d281ba98b32ec468c899c98572e5c5ca8b93171a0dfc6158c5912a20acc61b87af18ae286a614c071192621fa60ec289183a35146144dcf81ea373a767cdc511a53b366ec87309d9713941d84ec99ac2230a763c861188d3b162448cdb13513b0e68c8cb515e62bf42ef4ec195fe2adc2f24ebf9a2621847584eb39a3232d47594ebd903a198c0924ebb801e0a9c09b8eb69d732df467b8ae10fea164c02187cd0fde331c0f44eb79a722fc4155809914813ad669c8bf10556273c5204eb391c632ac2ef4eb1999a230c6b08c509d473a8c6b18c509d5f343c0924ead9a522ee45d98de314b636666cc82049d57251c3f14ea985121a52753c19d110a26aa752cbb10ca2051c45c4ea397662ed41124ea19272396a74fccf909422fdc4854e9d86322a445e74e9b8316278a6facd19176222e2638c39b118137fe19c8dff04560614175802d0c6a245463887a718ce37d2620cbf917fe114462083049b6b36d44604e99877e0d2a72cc1891cdd397668c8bb11492396472e4e979a322ec42998099055615b45208e959b66003a749c4c11a86194a748c2751d1f31a45474e8d805619945274e5b9a322ec429284a11cb5393e7278b391a913a2e5c78b91031239bc1c88a8f063211b44198a9d197e189c6234e51833a3942709cc031222173c70984649c0b11fc70283929d130efc0604e139802384a743ccc9124e1a22709ce1316722cec3d183051a8a375e1e8828905f1384e7098dd69d0b249c6f34e83997a2a6273fc5411cfd3a0626484491cff18a44438c289aa32f34488872108ca173c6a84e7d9062276a6e3c9591b8d39ee3a082609cf31e240874c33986615a273bc2fb00162d1273ac8e90ad139ce68c88b89cdf2ec47374e7197ce2fac3064e6f9a3222e2736cbb3176a1d12723c06f1c8d393e61a846507da173c50189111c9e0c12735cd29074936de3328db69cd334a454c4e678abe075a732c50f0fc5391e666864d0b42391c0274e6398be15a26fdcdfb059d398669d87909cbf186c404824a9c1f383c4884e5d949214da72dc5371cb336343284def8aca37ba72bc8d30fd215ca72ac0bb08a2307434a4db799fe1c3c6db4e538ece33826f7c90f0f4a37bc02d4e518606016a727ca7f17fe393626487a31c97221c2244c358a820a2417c83d1060938ae6948e2a9b8b162c6e24dc38382370a6fecdfd003d312e1408c4a9847308c61a4dff9bfe0aba610cc210cf53926611851e9c8f363c15f4e458d720e6c11b4e2f9c5e241261fcc23187d377e5018a7f0609365e10785f7093a0e5c3e78847080a14e46cb8ddf05e21d8c2e485bf059e36146a98c549c6738cc5274e438006139439a4e41859e38fe2df87629c7b0e6c2dd4e3b99e21a244618e3990ea38de27280029c6b38946f34e3388e236e44d54dfb87fa37ea718c89908ad38be3d18e2d910e1e52715cb31166a0012714c0d31c4f052c1d14e259a4e374a6cbcd971895388e1cd86b89c272cfc5fe8c01180611443d18e13122138863ca8a03120a229a613c541089218a44438c26984b13242248629110e309270fca4304c2082270ec2a70d2d36de6678db69c2f26d470b4e1b873627426a4cd4906093866178871c9baf375c1824e17999e341c44b8db69b33206c3a74deb8e2237aa6d0cc4b1b4231246cc87cc9c2b0a9c5064e139a8a173c314846509921c82708c7410ee9383e23285ce9b2b36544d14e0d99f2242a6cccc471b32) (q (ReplayFast.packedGroup 6 0x25cc3c68a5d0bc6037c45e8d19106e0e442cb86ab19ee2924637899d193a33ac6768cef0f9a02ec1c98cf715c22ed45d98b5904f607646a28cc519822de468f84e10fde07a4665815d19760b9429e87051a6a1ed42ea85270a11351667b8ae1176a2ecc5be87ef03d2332c0ae8cbb05ca14f469a87a1010624e43a24edf9e22315c3b180470d4215342d280a50de62e3478383390642266c6a884c91cfe28ac11e8757179a307417c8c3f0ad2285452a878911f2226405f820f128e17dc087827700c21a5460285ed0632071c20183d5073a165c4b38b8716b23b746278d8504b62d7c5ae87e31dbe35442648bcd12223514314845116760c141e884650b9e2f2c5e38dc704113b7e3d188d30fd215cc23f814d037601b42608df71b7e188c09a865305e23b7c62a8a3909c63b644698c57128e1f8c69f819b1e113b6676c8cad017621bc6568ef301753b6625e8cb515c21d344718ed90f9930be57f86c702aa229420384c5185d39ce5ac8edd189e13040dd4f0b99ee327478586e30176329c0ec827b1ce53c2e64e8cf718dd3c2605d87ef1e123bcc7858d2d062e21c43e6850911c631f445b83009e1734cc37e853713ce34943e8824b0d82135c2538b1d157e25aa779c5f70fd21e3452e85e301be22f464e8ca91de632ac6508ccd03ea15dc3e681d9062e331c76283df086d39fe73f84489e2333dc5e68b8d180a17b418c839118ae1d8c02386a10a9a169405286f31e0e0ce4190899b1aa2132460e8695187e15a450a8a550f1223e444c80bf041e251c45a80431e223c2c7818b9b1a5e17dc13b8449073a2e1c5ac8edd189e361412d8b5f16ba3c3c05f820f0bee2d6476e8c4f1b0a096c5af8b5d0a82351451589ad0f46234c3f4857308fe05340dd806d098237dc6df8623026a194c1788edf18aa28e42718eb89e1f18a42288b390f46234c44387e9047a28ac4d687390ae611fc0a681bb00da13046fb8dbf0c461e3409a865305e2297476f8c550bc628e406f84e3117a3c3c68c8c6f133a33b43518cef0f9a076405d81010ad6025c7714f0f91a632dc69787e305b63c343608f0f161a36ac65e89bf02b93c3e2fb87e90f1a29742f180df117a01a47798cab19421f340ec82871d8d3c3616d8b1d08022bf47864eb98cde3ae46378ced19de1f3405d8101012e0f3275cc66f18ae02fc10789470ec6011c22b87e3196a0b6c25e8401079a00cc3a68b1d1a5a25946928ef30d82020c36b8ea298df34643284f039e0616745368c6e9e0711443148d450f4626041b78c6f8fc602ec67786509e173c2c7888c570ec6011c350854d0b4a02943798b8d1e0e0ce41908bcd183a30fc45a80430ad2285452a878911f2226405f820f128e266c6a88695180a17b418c839119ee31bc62b820f128e35442648cf71a8a18a4228859d14da1f8c05d8cef0ca131be3d1898106de02ec3f18cef0ca13c2e62b8763008e1a842a685a5014a1bcc5c68f0706720c845e68c3f116a010c2b48a1514aa1e2447c8899017e09dc4cd8d51099230142f6831907aa1abc7858c6f041e17dc6a884c9170e36145af8b5d1672114446986290a8226b40dd8df71b7e04d43298edf0cde3c343608b791ad531be3d18d4518de18a459784509ad72edc5d98d6a9e132ee45d9815d199634042814c6f88922ee45d98d45110e18a439c8451196e36ac64f8cbd02ba332c2814f119a7e315c3b180470d4215342d280a50de62e34783833906422f3460e8c3f116a010c2b48a1514aa1e2447c8899017e083c2fb845704ee266c6a88695099230142f6831907aa20dc2cb8cf7170e2b846c2825b16be2d747888d3f18ae1d8c02386a10a9a169405286f3171a3c1c19c8321179a307461f88b5008615a450a8a550f1223e444c8457017e09dc4cd8d510d2a13242248c050bda0c6441b8731170e34bc5cd89bf02ba31bc10785f71aa213246c2825b16be2d7459c845111a618a43f485410ae626b423f814d037601b46fb8dbf0c4604d432982f11dbe19bc62a8a3909c634bc69f86071e1234b42d483cd088a25dc08080830d821f344148c5098df1e8c6a288870c521ce42288cb7197a2cbc6374f119e163c4462b8763008e1a842a685a5014a1bcc5c68f0706720c844cd8bcd183a35442648d450c5211440dd8c3f0ad2285452a878911f2226405f820f0bee234c3f4857308fe0534036862305e20dfc6c2825b18aa28e42e487af1bee138c5ae8b5f026a3b7c65b8449110e1ce45158d3f128e22d434a8c050bda0c64357859715c22edc5d98b7d17e220ac59786c51e0631bc36087e319263ae458e80689e231e8c59c845111a618a43f485410ae626b423f814d037601b46fb8dbf0c4604d432982f11dbe19bc62a8a3909c63c343608b791e2204047874f119a7e2ee45d98033079a34946968f091bc60572787c1e9198e1f32786c7f512ee00ca785cc570ec6011c350854d0b4a02943798b8d1e0e0ce41908bcd187e22d40218569142a29543c488f9113202fc10785f704ee266c6a884c9180a17b418c83d50b2e33dc5c38ae11b0a2ee45d98b5f16ba1ac443384e708a205743148de3199615046a28d2d135a1e8c46981bb1bee36fc09a86531dbe19bc53b87f503d22de43604f099a7e2ed45d98f090b3623b404180bb01421752784cbb5176616a41e6844512ee040404182250d82) (ReplayFast.packedGroup 6 0x403e40d885ea01b206c249500b903606ba804c81b0d99401e4298daaa00b056c6d550038e7236aa800c0ed16893ffe2c18b449ffb11ec5954ffb8662326a7fcc24316253fde27f8b129feb050477c4ff389da3be27f8c8351df13fbe2f48ef89fdb258456f4feb82fe2b7a7f4c52915bd3f9e3fe8c769fcb166463b4fe380ea31da7f0c15718093f7e1998c049fbb14046024fdb817a04a27ecc8d5179d3f5e4848bae9fab01447c94fd3836a2e627e8c99917313f3e3258cbe9f9b229c5014fcb94861dd27e4c1eb13353f1e44c80be9f8b23642b94fc388be04d2625ca5d1895310e28a8c429f832544621c4211885396668586b908da00542b84ea39a3e3a8a723cd131c8d3a866998ea09cb734cc72d4d6f9a1635ba6c0cd0b1b0138766898e1c9d5b34cc7564e8d9a3e3a3273ecd0f1cf93a466878cdf19b63a4472c4db79a3e2fd46db4ebd9a1e3af2577cd0b15dd3efe68a8cab03fa15ac2fe4fbd9a66296a743cd0f1d0d3a0e6948e829a5734ac40c4fbb9a5200127dccd2d08d53ede69c8a409f6b34e436e4fb39a720faa7d8cd3f04393ebe699806a9f5b34cc1b04fab9a460bca7d4cd2309853e9e69188109f4b348c4804fa39a1e27ca7d0cd0b0ae13e7e68589a09f3b342c32a4f9b9a1622ea7cccd2d0c1d3e5e69f89d29f2b34b41334f9395c621a27c8cd0b10ed3e3e69580249f1b345448c4f8b9a2a17027c4cd0f10393e1e69e853c9f0b34a42814f8399ee07a27c0cd3d0fa93dfe69488509efb34a40ac4f7b9a520cd27bccd330df93dde699887c9eeb343c21b4f739a1e028a7b8cd330a6d3dbe6998a5a9edb34ac4774f6b9a5607c27b4cd1f07e93d9e68f8a4e9ecb347c1124f639a3e016a7b0cd0f0d113d7e68f85d495572aac2514f5d9a7a29827adcd1504ad3d6668a81669eaf34fc2184f559a6a15227a9cd3511253d4669e86589e9f34f40724f4d9a5a19227a5cd3314ed3d2668781249e8f343c1804f459a6607e27a1cd330b513d0669983cc9e7f34a40e74f3d9a7a0d9279dcd3d0e093ce668f809e9e6f347c21a4f359a3e2762799cd1f04e13cc669987149e5f34cc0194f2d9a1609e2795cd1f0f093ca6685896a9e4f342c2984f259a161872791cd0b030d3c8669186409e3f348c4c64f1d9a460a6a78dcd230f6d3c6666780849e2f347c3a24f159a72013a789cd0b037d3ae65a48a6a9daf32d476b4e9995c61434676843f031239644348e99072131be5d88c6e9e1f2ef469887ac9d83344c7604ef996423be2737cced1cdd39b668f8e6c9d4b34647524dd59a7e3752623cd13188d378e6948de29d8b34f47624b9b9a1e3bd263bcc8718ed36ae65b8daa985334f46144ee39a1e3b8a781cd29118e32642bd4d77976235da779cced1cb13c1e78383fe9e133c2477987d9125a15e2779cef30396275c2bc4ef3891e04343ec4f099e123bcc24788f30fb13bce0e5809d0af13c263ec81430af13b666948b23164e0e54641857a9b8f2ec46768c6e998334e41a44e1d95fe32bc52f4e9f82ba25a447c4d7f968e2edc5d98d7f1d3e38742314cc589ca1892617cd0f0caa00541d8839b09ca14bc2f089db173e21f276bcd1900d209f42ef4e079a6a201a782ccc91e09313661b85c9189a0bc40dd4c2b9a2a208a61dc6c516f6314260dcd1509b1373e6e7876311a6083c2df85f7183630ec3f4825b026a15cc615847f1c0e06ea6c4cccd1a2609646c44d5b9ab6230261dc8d318761fa476b880e9e172a3c6a2c39b0f51314e28488f90e921e226dfc101021204926cecb891716314475187311b8332fc1df8832954b348c08b4edd8cea0b642528edd154a2a846e04edd9b3a3b7274dc7cf108e101474d4c23830a08ac06b8c23071937166e288d298cb0e3423b4dcf91a6373c6aa4df79bee2f241a68c65084e08226fbcdf70dbe24426fbc9c918c931563798edf814a37fe2d28ecf8a9a1a8471fce3f082e3b3a62fc1611e233c4462f8c351bfd3c467098c5e98cb0eec32781450de602942d2854d0d4206ec71f841703be268c06f85e314ba1e342608c6504b6306c4698dc507ba105a71fc0470ec60f7471f4da59b4a1d8c2df8b5f059d313e0dd8b57189d36960dd8b571b4938fe62b82ce984f1c8461384c8983736141674aad955a38fc60d4aad96ba0b3a6a9c1bb16aa313e76e84c1189d306e0dd8b551b49310e6218c1a9dc339fc77085c89cff39fc6a98aad1542354273fcaa91e0e286a6a8ca5918613c1e7838d5101d2258c1d04d519aa2231444a80e89aa300044c183a09e0f3c1c6a880010c5e0e826a8c8c506ea03a2783c0e903020e826c8c79d13d623ac6c84c3f9a7a0af261bcd8504b62d7c5ae86d91472254461b8a1a983b2f3460e8c3f0ad2315c3b180470d4215342d280a50de6361412d8b8d180a17b418c8f0706720c844cd8d5109921a5450a8a5500c21e2413b88f9113202fc22b820f0bee39fc7888edf11a61fa42b9847f029a01b431181bb05e2315451c8df709c6083c2fb88d30fd215cc23f814d00da188c0dd82f1170e2d745af8dbf0ca6314c73989730f1a29742f180df117a0e7c1ea839119ee35147858d3f15aa346411e8bb9176631bc4ce8cd919b633ac67686a319de345c1c987cd03b202ec2b58c2f046631ec40e8d2d05ca21440ae4d45841e17dc46987e90ae611fc0a6806d1ce6)))) (q (q (ReplayFast.packedGroup 6 0x44f68528ad915a644da89dcd070102163c7be513996462c947a2873b1e8544de80d8c49170e386289acb2916462cb428d513395b23a4c5698b8721463112898c20f1c8217dc897cddd222544b66638f60a25730dc80b5121a242353a88fcad3188a447c56c909b1b3630dc6fc8e190bee3772894d11f15b2426c80d901d1c3230dc88ecddb1bf24472893cb7f17023682892cb41167a448e7548e5522432fe46a54b5b9cca395c6ed8ad915a6355c888d1111c3135666ac8b5b0d821b640b54b5b96ae2d6c618511f9e023a6a88ec5f71cad446e25f850d1f3631ac6d04ebf998e2df46238ebf0e6e181c87d511999d642da875c9f721d5445e675828704f6445685b8d5d1da5444e56c8ad3189944468528b871b3535061198d40a21f2d0459e8541184944368868adb15b22b4c8528e1917222e3c5c38d511b36368a886cadb15a6355c622910b97162e246d18d50a2132b6456d8d591c32355a617cd33185d38ce68f8ccd1c6535d65708cf71ae93c3668c8d331e1937be69c8d1f1bdd38ee6898ccd1c75359668c8bb11ac9350652c80671a8131b66878c6c9d63344c7584e5d9a663972745cd1319d63a2a70bcbed1c2d360e6858d131b053f0603384f51266286c1f38fc09887019c27a89330d82012c6214ebf99e23afa74bcd391d2d39462898d1f1ca1362e5f78d8a9c1b2d1c0a589ef1c19441e58080dd0386288a882cb0113be26945114f8395c2161416f8f82a2072c0434c84811445440664485f107de1b9287fcb471036132c70650fd90361eec06550fb95c2206c4738f82a1f32c0415c8a22a1ef2d1c05a8e0ca1eb2d1c34b8e0ca1e72b842cb8f82a1e32b843fc8f82a1df2b840818f82a1db2b842558f829deb343c3b6850d1de93ad64248eb49de31e3c5618ef09d4f333468985131d4d43ae5c08d0d025543a669d8190a1cf34745da879e9a6f34dc41c50e595fe344c20350e395fe344c3a850e195fe344c52f50df9a622ef406250dd9572342422c50db9572342431b50d99a3a16f286bcd1d07b1435668b843ca1a734bc5dd85fe9593343456488cea1a332d468c874ca19f32d468c8068a19b32d468c8400a1972bfc6898a5ea1932bfc68985e4a18f32d468c8234a18b32d468c85dea18734442d74d279a4e2efc2c050c19a322ec42b650bf9a322ec44ce50bd9a2e08ba85dcd19176206e285ccd31177a18ea85bcccd1a26230a6d8cd131b6142d66668d131355369e6898ccd1b4d42ce6898ccd057d42c66898ccd0aed361e6858d869a432edc6908bc10f8d2b2e6938acb145142be03384f512661b647e04cfb9a362ecc67d4f198296251478c50ad89ca17d478c50ab8736093c78c50a990361d8478c50a7882a3c6262fc15f1e31370e4698dc303b13c064698c5f1e0137861c98de1080a14e2625c3931896037c2f14e19837638643294e939d2606ea74dce9b037542960dd82f106fd428e0dd84c10aad428615987cd0c7e138a624c2b30f9a1ebc6244df7856618fc09a4e2d860a114405d87a31c5a37dc08e855a9bef20bc6fb4dd79bae0c1284fc30507060c3a610c3d700861fec45a4c6587ae0ce46108c64a13b0f5c0218c210e55372e6e583d69ba337441eb4edf8672142476f8a1500c137f619c80431bfa11da76dc339095a3192616cc2d0671315662a832106713b3e0ae824b1d9e25a40874dff9bfe09dc0ae4c2398461a2c1254e79849639e47674dc5859e1f8c76d8dc49bf30b3c6fc812ca13700e4329509988a202ec31488149c5f38bc2284e4b81761e8c72588149d533aa405d50978e921422718c0831c6238fa73dc9111cf60822708ce111221425648880530125424e4ac82089c9339241045091808612b43954f11808623a445a4e659e223992595c77314322caa589c7730bde2c4a63bc773095e31da847c5e70d7e2caa64dc5e7076a326a846c5e7020e31da845c5e7148d42262f386eca10f179c05750858bce0a3a841c5e7049130160a5884f18092f3e0a58587179d394e0a58e52a103052c54d507f82961b8283ec4e50d3e04a283dc4e503b62f3a5d7c4e5023e2eba555c4e513822aaa65fc4e50f8632fa83cc4e5069d41de272845ca0eb1394231507387360ebc5e750718736033c65f506f873609ca836c39b115941ae1cd87dc9df3037418d8ef8a0d303741718c76a0cf037450e506581ba08b2831c0dd005d2d164ef88cd168941864ef80db1655417e4ef8941162536ae4ef85051b5541764ef83c4a0b7277c361505993be0caa82bc585102e2eba7c9c5850e7e3e4a5ccc5850ace2e6282ac585035632fa829c585130d41462c28a449d730efc0118eb8a09f0efc2f68c04a09b0efc26a8128a0970efc1a58f92a0930efc3e58b98a08f0efc3f88aaaa08b0efc29f5043877e068a820c3bf01d540fe1df870aa07b0efc279503b877e115281cc69910822caa56fc69904de2b7a81bc69913d940d634c8380a0671a6434e50318d32153a817c6990fa540b634c8692a0571a6450750298be20c9459550278be2006464d50258be2186456f50238be2091c6d550218be224ac77c501f8be223ac63b501d8f9a117c271501b8f9a27fc6244edd94361b041f3816a9ab3286c3608d591db9406640d893f1809405e40d8013179d338640d89b919c1405640d85b9175d404e40d82ad1731404640d86b5197d) (ReplayFast.packedGroup 6 0x7d48f4d0c11aba46f2736c5a123d239b2929c64d06c63ea2714d0b31c523c5a785cf0b1f15494663d924f9586470a926c1b71dc5492e7928af51dc549260bb8cc0a48f07d48de5245836e08ca921d19d1bb549067da8d8f237948fe5c9923d985a395c91dcee70bee3f1c10752399a5e163c7f78c811bfd48de10785f71cae376a8efcfc31cae477a91acde91f6d366655e8d251772079c9058fef1a7e32047d78d991bcd48ae7398bb517663d947af8a371a6a48aa905ca2b163a2af490590cea46734bc2c78fef19023a7a918c0ad1e2548be6bc874e9da3472c8fa921f1dce3b42916ca371c8d48ae7028ca9219548665158757163a2afc7c88af924324314817922999223f8a913c757157e3e4490c902f22a5489682d8ad318f232ac81090cf1dae2d345a252239ee6488666f8f4ea43f30d47098c2ca43b3c0474d521ba0fe25d290ccab916be2d6456a82111f81485e3268fa8a42b15141e088f122452c2e5da8bb323d23da2792cf2516163c9a731d1c723822f34613910f1c1e395c73185f7041e3f1c7738c2d17fa30047405213957a3cb2908c0c918ce38f46f1520f8c8a47ba906c467197a400a8f7cc79158a3fba8f2ca2b23c6479484d8d9b23de43348688b0b241732447f75209a19e2c5c72b8e04a40f30045fe86b123c948166008bfd1bae47f68fe8d4ea25f30dc9008d56a407480c5c9912f1859480e61b8d571cae376c900ce19159a45b28ffce551d5247f659c8d4aa3f729f4850901d23f32b3484d4e1d958a28147f751efa3c626b45158ac5140a3fbc7978c9919222d4c8678d4b161a46b46a351e5a3c626b45158f2f0cde2bf46a590cd21a2351c5868c932005478e2ce836f23e3352c6a351ed95fa3cba8fbcd2d18ae30dc7398bcd22264294626901d23ee444c6968109139a025c8f691f123c62b2a8f6d1cb1ce6373462b8bcd1c1e1c846138a2b23da3f1c77391e5185947b610785f71d5632ac7598ed7219e47940fe8d3f0b3a319c5658dad224613f45f88ce923d947de8e491cd1c1e30b46138ee702aa3f1c10785f71d56395c8fb8acb09fa47cc0648e2323de34d42d08e05162e38728fbcd2d17722ecc3ff8c671bc6243483a8d6aa3e347d48898c571ce62ed45dc8bb3185a319c7738de31f8e24341078e150bee3aac72b8b171c0a13f48f851f597962f1c8e751f3976e2ecc5f8882aa3e31b5c7b251ef976a2ecc7b484e11ebd47b668083c71b6945c655f8aee9e1b2b5c55f8b1d196a3c3456b8ad5157e2c7465a8af915f60844866823302920c9c82d8c8722062c4c34691ea9e1b3ca437a874b14ae419482d80a9219e3c3464789c722e147ae4e38f2ea3d338a48594c258a8216741b78c24a3cf2f347078c270eae2c7479651e397962f1c8f151e597962f1c7248dcaa3c739246e551e1971a2f346138e0f1cae398c6ddc5f7185a36ec10751df9bb642928eecabf15dd476e5db8bb317e221244154d8596be36145ac8c439dba2a8c5538aa9188547660089152a3af2afc56b8ad50eae3c9c108823323ab31ec8e151d3a14a395c6ed51d19c9230826adccef12061a0461f8d5b2349473e7248dcaa39b2f2c8a54ed19f8e3b4472b4c6798ce0ff462b8dff1d3e451e8a38c2ca397471c5e58bc7229d47268e38bcb21263c428e3cc571dd231547739146a38b2ee45d98d051f09470e2b78fe2975f43ec5498f9a9d7f333467b8b7b10c243ec8768ebf15262ebc3cb8f9aa3833f245e58bcd1cf546fe7d19085108546f614390b0a3772fd404090aca37332bc87251b797222e3c80851b59786372a8d9cc7d1f1146c661a860aa2d733f4339895f21fe45aa8d7ca5900ce3c1c82a51ad8d62167480151ab99e642c28d4cf8322d9469e3488f9aa34b14cc86051a397162e2465f510ba03a442c62451a192f242c28cfcad315b23864622519d9cca395a8cdcc0f182e3eb28cccb93209d465e644839b0542032a627cbfd1fa1354e7398d53189e40426dacf4f1b6a33028cad0a31d26406c5c389c51889464e3268f14a32319347db518f84b2253c80e8d58959738c477386bb185a0ff46e78df11bd540be55d8a8915dd3e567348fbb1f2a121c1a8902f15953e567348fbb090e3e528c6cc6921dd462e70c8c44a313163c49c82cd1eca378c40f8e249b7b428c7498b87188938fe71f80110ade36f2639cc731c7d461e4f890e8a30b1b440c9894f19e246041af8c4719a20e748c1ce89185546063138cf1129e42dc71c8da0a26f429489b517f995243228bad175188d45f66ef8e10a2f73b9c73c81271c6145e6418821f1d3e38c27a0c66f1e8145de6558f48a2eb411c1ce5173995243228b8d10301223bba8b7cb7d21f53f166ab8fc51bb645b45c38e18a2db42946cd516b8aea30fa8b4cfc722ce454c74f51679f8e004474f5165a136366a8afd0a522bd458e6798da6a2c33a4c8518acd1889457e6249159203545765518aa722b729648575159959a386262acee918aa3b9c8abcfc71b9d45565158b2f0d62145c8018c93219d454e5618c831fc53ae675c84031eed45460568f9e9d031504740514fa12637428a6cd47167e352a8a5ce4921213a0e7dd8e83090e2b2a8a4cd951b99451e7e39130a28b331c5c391439b4243ac8965141903e3db289fd10f16862d0459e8fcb1c22427c5fd8bff1c5d443e8878b431bbd)) (q (ReplayFast.packedGroup 6 0x1a446b78f9f0e6207749459198a3370cb45bd91f5186e2f345db8bb31bb6444c8b68691158a48e46b78f9f0e622a4c6b68dd9233235e427c80651056466c5d580949b3b273c933c95d23e14b266b090b69b772b6c91e51dfa43a29f46fb91df15a636ea627ca2b047a1d5c8e391c11bbe47dc8fa8e650d760ff46f8921d186e2d7c5ae911f225e3c046ed923b2392212462791f523ee1aec1fe8df1223e3c0489791c72382377c5f888491bb630dc90e8a2b0eae399453e8bb3159a37dc9648d8516f64ad469f886f139e313458b8de123ce2eec5de8ef7053235e46b6874f18a23dbc43086d71a5a42849338c56989f426c7e18d9b158a48e48f68b7b242e476c14c87b320ea35b46f48c4f18a23ad49178d3f10de36745628c91195a3fbc3228e549b3b433c58b8de110c21b5c8fd8c5718f2483c8bb842b1ca948be5bd91db1af21d3c3579043109248bc7b890df8966437a8f6cd85163a484a8f3d1f5185a3b9c7e3820f0bee395a626d0cd219e12f462652b5a56a2eec5de922ea56b47d48fb86bb07fa37c488f912f1bb630b47738fc7041e17dc72b52c9a3ea399458e9170989b32b46a58ea8a4732eec6169238a3ef47dc62691f515c2497c4bb8d8516f22e342d891471a4a485a626d1f7189a34fc8fa8ae124be2e1c7328c371aae2f349648b3b167e472c7688e0f1bb61c8461392b51c3228ac4d6912323ce32b46c290d11b3a47b2964d1f7189a34fc5c38b8d23ea39948e391c1186e355c6ef92c925a2478496891f51cca31348fb92c916f234cc69f8b87171a2f344d692051c1e367436292c725963cc46338d2d0b363a8a8f0c541221e47847548ddb195a36749638e1918ce23b465d8f3124ca1a3486790d1161a12f46d58b449d473a8c62b5205945647d461b8d5718b6375c60f9205253632b46ed8d4f21a238645fc92b6a5a72cbc8d652d1a56a3132964d2c923ef31348e38bcb178e39249398c20989b2e348fa8bcb1c922b8492f91c7178e49bc6108c4d1a4a25dc2d88d85228e2de490b4c4d979639248e38bc723ea39948e58ed124de30846ed8bcd1c1e309c570925f23ce36146268d9d23ed479e55f91e6a59f38e462352cda4ba3862965cb8d23ea4b1c63391c91b3a2e1c732921d186e08f48fb8ddb24ba426c80e8cab18fa04247a452c7999626fc93b51f7935a1b145be8b87171a47d461b8d571c3247dc9638f449b3b2e348fa8d2f09ce49dc6658c66a3ef30dc852901d16fa2b845c691f523ee04244df8c66989b2e348fa8cc724ee26fc63386c5170e2b8435d83fd1be248744d68c4d135a2e348fa8cc724ee26fc633841f183a34bc3628bf116fa485c15591471f6e0b541868f451ada166c61d834118ad3136626909b1bb6395c2fb820f1f8e3b9c61691391a5a367293bcb7d24ee35aa964d1f515c2497c7328d8512ee2afc8e391c11bbe2e1c61b8d5725922c743ab8f2ca593443c8f08c251bb63c3470c4c578d760ff46f88c571bd644c456552c785aa485c8a34b0b946e2c2a890cdd706de167489052c5962e32a476b52c3a38e2f2c5e38e4918414b066eb8177013247f295fccd921f54af613d8ed2a577375c340861123f94ae60bb809918394ade25e8d4aa56b1dec4008c1ca5574aac74f529d801e41d45bd929ca38b19cc8e25281976a2ecc5f89280a5673b2c7cd52b19cbe38c2957cd711b8d4ab6634912ca55734146a6867320ea43d2954cbef19fa43fa75dd04b07214a763628d6b1d764a72953ce0d21e14a967c184cc9b3b2de461b8b590b3604246f58d9d20394a8e4bb8d84a54335c4878529f96fa2fc45da8bb717660d8c7d4882b0f924a7620f8c1ca5371ac45978a6d25354a4e9498dd6a53732e480152998d22137c7cf8f77252f35b427c52959a0a3832917cb7b109235ac9178faca4fb30dc80e8c7924f94a4e173826923f94a3e9478dd6a523010468290f6a4c32b149305213a4263612947c95d139e47f2946cc6b18a14a2e6f48eb4a513381c6604c2f8fa2342c3488c2ea50f267c79a4d9d868236726b2cd651ee14a163e888311d470d047515217a42e02b40c68d6d1f3d4a0e2508fdea5030f1c6608ded1ebd49fe7338f8319b231ba93eccb31e9149ee55f82851e5949e65be87ef23b649de83a90eca4eb10b42928c1ca4e725744e78c1ca4e333ac637526f8fde2df45f891db05321ecc7c18de919be3ad47068c1ca4db399c6374b0b8b4220c458551a9986e45b4852901d198e2df43f791a9053247ca935ce570bee083c7e38ee7185a2ff460091f0a2af451c72f9156a4d32b4c8f1ce570bee083c7e38ee7185a2ff48f15245813205dc1a991fea4b32b5c56a92591dc631ec922526795ae2b5411e924d24a208ca8f1cc0123c54816902923ca28f1aec1fe8c571cf2397c8a352658292416c3468f4b1e6219bc3588e76a42f2ed45db80ad242d498e63f8feea46b48d44ba519197e24642930cc810f7a3fba6cccad30d760ff47e38ee7185a2eec5de8d98a407139c7344fab8d760ff45da8bb71dce397c6168bbd1f4e1bfc7d5525d971a49725adcb2516463d12925c757047a492a732cc57186e39947558b5b041e3f1c7738c2d171a480a91dd21f2476395a92fd21d14fa3f0c6fb90a5171a2e1c6ed909b24bb2b6491e525b924e3a7a92cccaf1e91495e63c8e1c9cdb0544736525586a6) (q (ReplayFast.packedGroup 6 0x47dc8fc8d85243a30dc3ab8abf21be47d48fc8d851092476c3ab8abf1e0244bc5f891f723c6315c6fb800f18de33ac6f08b1923b9437e84d8d9b242648e458c8de119d631bc74b800f0722399c6d9904309f23edc7b88fad0c9a437a6fbcbf1109236cc6608f2d0b422c646f051e3959a1d5c8fa86bb07fa37c488f91f723f2361490e8a7d186e475c8508f251b8e135c0078db3198a3edc7d5864d1f8e373c8a351dba3ee2df43f7927f0532476a905c24d1e6547e690e8fc323f2497a8f6ce15001d323e6478c8d1fed4a8e8fa8d2f0b1e40846408c669d5b2eec5de8faca3ef47dc8fa8e65238e30dc7398bcb179a2f1c7568b3b167e472c7688e491c26383c90f8ddb23be1c846138ee7214a45b489787571f8e49841078c670bee4a8c5e691cb1c1e309c3ab91f71da2376c8978c3722da42948fa8e1323be39948f691cb179a383c61391f71da2376c8cd912ea3db47b46c28d25163a0a1408c8c572416451a951cc211c3a28149518c85192231e480e8b7b0d8a1a4490b8f9f228e2a4c6b48f050b62448c25a91e2984b37947ba4eada3ee47d473291c7238230dc6ef8ead184a26b451587571d5a471c8e08ddf23ee47d4732921d186e37dc5698acd1c3a28147808c99192231e495a9269247e433c868912f213647ec5868b171f8646b46f092a324d633c44308b531cda3cbc2228c56a56b37dc7568e1d18f232446429261140a2b4c515875723ee47d47328c371ce6376c852912f1f8640745c98c2d18ce3b9c7e3820f0bee4a8c6858b7b0d224ad45bd91c72382377c1b7859d096a1b148918f9f25023c1295ad20923c631b42228c72984b398c6ed90a522da44bc7e18b93184a34944bb85b11b0a3b948a34c259726281456291c72382377c7318ddb214a3f0c612910f0a824ad45c98a05158a47d461b8bb9176613dc82d906720421a3464c8c85190231e47978f3118ce407469882fd1a5a3b7c19e900718c6351c3418d051ad23dfa95ad2b50d2230947318ddb214a3f0c95a8b7b238e470488791f5185a3b9c7e3820f0bee15047398bf10d8a3e7c549801503ba35e46bd8de91ad6491c86790d124122c34726854123ea2d1c74082ab1f6e3c5440085a11d52315c65c867f20464a2a726cd4717f219cc7268c6716a6320477c8f2e9e1b441482f4ef99df202a2945c4b91e61491e6e68c9d195a32846548ea91b5a491c70252b5a3da361458e92b4a00f2cbc80352b58e96295c82d92b520414a0671e8014a3c7342c4d68a2b1e6248246968c6ca5474a8c8f64df79d5a47dc8fa921d14fa30dc8b68d9b1bee478c5c992811a4a25dc2d88d851dca451a940d1f5186e47dc8b68ddb1726487453e8df7135a1d5c75691c72382377c732928123ea399455f8b1d1e594a066c28b7b0d8a1a447cf8a931af235a46b58d2f247e2c9489c8f2f1a5a21b469f912525024a2c62b51e39bb63ab48fa86bb07fa487484d91e31a4a25dc2d88d8516f6485c8ab51e3a3ea39948e391c11bbe3ab461b91f7243a1aec1fe8df1223e478c5f889ad17722ecc7868d8516f61b1490b921117762ff46008dcf240e3bdc8f28fc724d603242738e9f0cde38f491a8f4a9dcb2dec90b52359a5a378a908cb7b23ea2ee45d9914705aa3cbc7a58d2f09ce34b49088d6aa517487453e8c37139a166c8508f0518cd489661d8efb19812b6e56d923e9d5b47dc8e391c11bbe3ab47318ddb225e2e4c8528fc3179a309c70791c9244a34948fa928b17e235bc6c28119228e04cc32692351dc93fc682d8ff0a56b32448674eada44a34948fb91f51cca1aec1fe921d186e079c7568ddb2476472495a8ad3159a47bc91f91fb21363f0c90c926123ea1aec1fe82851b3148666c28b7b250a485c62b81ff22ad4ad68e391c123ea376c5f88a2b1a4a377c8fb8e650d760ff46f8921d14fa30dc5d98d9b1bee4ad45f88a2b1a4a47dc8fa8e65176a2edc58e82850232315c90c8b93228e3c040998b0b0c4219348678fa71a7e48d290cd21d14fa47dc6fb8c371b3647d4732921921354ad66c28d6f16f6447c84d8f01256a34fc43789cf242e313458b8de123ce373c77b8fc70532397c6b681ff18761b5c62b4eada44a47dc9618c3722da49848fa912f1726319c85281e723de407491e8fc322262394692919b2472087c6c28ead023204cc8a34d99a2f2366491b4b0ba43a29f461b8c9d195232ac6f08b0b2141482e5c991f524c2319c0aa8c3707e204cc7568d2f241647bc69f901d1eee39149154c4f9956431291ecb93247948968e391c11bbe47dc8fa8e65186e2f3491291f723ea30dc5e68c4f1726382c5bd8d6f2392383c91d8ddb17e21b148b68691158a49847cf8c670e622a4c0ee8d791bd235346b58d4f233234bc59782ab1fde3edc64c8d3f2005382e8fa91f7189e2e4c8ef87571cca361455f8b1d1e5948962a08c27221e398c7078ddb239242948b6912f1f862b145c98c2d1dce3f1c10785f7109235bc6c291ed163a1bd43a58a5720b6489480e8e0b1ced2eae3de8c8120414a2e4e7895d1d0139de5c98ac5238e470488785411bbe47d48678ed71c9a39dc26f8645004e40847548c81062e319c2c78eac9c172b148fa8e731b9a2ee45d98c9d192232b46508ca920423aa46d68e051a5e1ef418b81f518ce378c70591bca47b444c91e4d6f865a2dec5e68bb71766) (ReplayFast.packedGroup 6 0x398c6ed90a522da28145d5902118ce32646428c79203a3c142668e671de533168fa923917262e1c8ef8d8524fa471c8e08ddf23ee30dc7398cc523ea48e493e91c72382377c909923d15b646b48fa8b93170e477c6c28abf1e0247dc5e68bf1256a2fc48fb91f517262e1c8ef8d85157e3c045e68f2d1e4a062458c8de119d63b4c6dd800f0e5a0e446d98d6924d226b40738abf23ea487453e8c3717722ecc3038363228e245c119856f1fc6454c63d8c672142378c696817b16b6476a934ce97233249a42b78fe322a632148e28c66a4d305dc1198fb7122e49a295acc5702a2062495a8b19250237840bb809919d646647bc5213a3ea48e45c98b8723be361493e91c72382377c8fb8c371ce62f346ed90a522da484c9308a051c3a2c6463391ef190a381480e8ceb1de61cb41c88d69238a46648fb91f517e236ec93a8e96998b398c6ed916d2426281458c818917e238146758ed3001e33148f18ad1159e2afc8fa8bb5176e3c946848e6d0466245c9299156a3c7315c0a88ab91d2e478a782cf05238a3aa46a38a6d200d478e0bb8e809cdb31fc2b7926b98ee3fca7bcc3911da54ad67968d84a4d319348ab51db9e66093476f5239979a48e48fa91f91b0a2afc93e91c72382377c90e8c370eae476c8fa91f91b0a47dc95c9268a3b744bc78091db23ee47d435d83fd1be2447c780912f23f236143ab92b51bc233ac5668ddb186e48744d68a7d1ef234fc922929b24d619bc7dc8f4b18ae025c7368a3721413de65f891f723ea3c0489791f91b0a1d5c95a8de119d631bc0078db31ef22fc43ab91f523f2361435d83fd23c637dc1b18f251b9e135c6be4f79a1be315a8edd09b1b36484c50291db163247bc6f0901d1b76315c51b8e6ca473309c70791caa44f43ec39b51eda3da3d7a55ccceb0b422d4c63752a3a3ee4ae45c68e73256a37dc7028ceb254536ee50291f7135a1d5c6c291f5176a2edc7d58f251a12455c32683631f5206347338c6f1a7e491433f8f30a2af1aec1fe9156a1bf05442d08cc09afb397c7e35269a4d22afc3ab8f0123ea476c6be8f010eae47dc86f8b7d171a47d43038363228e47d46ed8dbb1e021d5c55f91f71e5a3c9458c8ab9122e37841198ceb0ade31bc9138fe2a1bf4a8c6758de1163249ea6bed275254549a65c6875723ea30dc6ab8e73214a386492e92b524d2381293ac15118ad476e8fb8ceb1bc22c6479652a397e247dc5be8c6f1d2e003c60e9075083e47ca913c72d190a43ea7dcc67f13023d2a6ddcb8d1b7549f68fa927d1f722e4c5c391df1b0a489c8fa8fb917262e1c8ef8d8524fa47dc52492a2a44f47245e68e0f23ee4b049514fb9979a3ee48e48e0f184e49f48fb92c1244d3ee68e391c11bbe47dc7dc8e631bb644bc93a91da9f7349f48fb8a49244d49f693e91c72382377c8fb8bcd1f7247d493e8b93170e477c6c291f7186e39cc5e687571afa437c8fb8a492471437e8e48e0f2476376c8b6921324c22c64633818925822fc470290bf19d61cb474b929f20313ee66138e0f23923ee421685251d0149f68fa91f91b0a47dc61b8d571ce62f3493e91f71492437a93ed1c91c1e48ec6138ddb0eae42948978e19256a38149608bcd1c1e309c7099268a54734945c991f723ea2ed45db8189023242fc8a3800f0c4233143268fa89f7347d45c98b8723be361461b8e631bb645b455e90a50a822ee45d98fb914ae018c9518bab210a319c93e8de3024635a43a78f711ef2255426f92951d013ee661b8b871cc6376c8b691f51726477c6c291f71ce6484c58c81891c0a21245f890bf19d63a5c007872d151e399c74090751b6641e483684f90942396c95490ff19823eb48f992910b4217145d08b9f17523ee4132848b1d2149f66968743043e49f4754529f8ce6341487f5239a3ea2e4c5c391df1b0a2afc073875723ee2fc491c923d253e2fc48fb8abf1e022e4c8fa8bcd1e5a2c646f0818919d642fc74b800f0722399c8cc8db31cb6330469692911a6a4a1c633529f98ae4a04796523997e247dc8fa8b93170e477c6c28abf0eae30dc7398bcd17722ecc6ed911322da484c91c926103122c6463390bf1c0a1cb41c88e6719d635a474b929f1bc54a067808b191bc206242d090bf16a73a5466051ad95ba48fa94fd291233135f63ab91f517262e1c8ef8d85186e21241b191c9228e48ec6ed8d7d22d93eae3ab8d851afb2b3c56892131e4a35f448b8232a4db43ec18e52279a4a47d48fc8d8523ee1aec1fe8df1243a30dc6ab922723ea47e46c291d7225e376c91d91c915b234948fa91f91b0a04649368bbb177a373c7d68fc70bc233147d5526d9bb647d456c8c2d1dce3f1c10785f71cad489e84d8e191bb648ec8e491db223e366c55e923903ce0a148f78c57203a33b44188e5ca3af34948fa8b8d050a046462b914716fa47d492e8b8d17e247dc8eb864d16323edc913830d18ce26fc93f51d7a3ee39cc8eb8e0524da0c328ebcbf11ce6381475b85a124923072934d1f719d61d5c8fa8bf11bee31bc0078db3198249a48fb875723ea30dc8eb901d1e4a371c68484d7001e451c83a8cc5253d49a62d08c56a56b2c648b8526d99d649b26fbd1f506c637da8eed2a11b8d437e8e391c121be377a6fbd14709ae3c9286fd1db225e376c73191f50d760ff46f891db223e3c048978bf11092))))) (q (q (q (ReplayFast.packedGroup 6 0x4b9e94f8c2d1b3e3552972ca8f1da54b8e5988b37204d4b265bd84fd0dae4b2478952e1994a0e3c7d152d799d64b5a95aca6325694b7e5bd84fd0c02207c7cf8fcd9ac63d926a4cc270a820fb47078d491f9a2fec5ff8b3f1c5d4b7653892db9b4e36e462f4e4f8a82393a64dcb31166e326a90dd21b15494b5e96b9118a5b342dc96bc30b21614afe6288eb1257e2a4a96acbf120294ade6ff918987e246226d5c25919d63b22932c5c51e264a5c7b752cb8c4e33345bd84fd0c023c4c549801503ba35ec6c48db119aa37dc0ce802b179d481665790cb11ea3af28f0cca50ad63e8a968cb7d199626fc87d4e7791c615ac8dfccab237e4312801cf63103e3b7a915d22b1f3535365bd832d18a1382e5bd923724573b2c676800f1da539166a380271d5148de27e8c50a5674acc00751e797ea199478c4c4d8b462db47b14b0b9c82491e923901a9b332e6c5b68f64a4332d8c7ba5235959a39047484aab824e09fc55551e58da24a0293acc8324e9481e7478da099132df46638ced1762333431390670e6e35ec71b8df721f62a3c20f8ea51fb943f664490fca1bf2fc486f4d7596fa1fbc49c8d749df3049c13f9046a047318c94a5149a2922ee2945cd9f177139366ab9247a292428a6b5d29518c7253c3138c46a0cf253c62352879b9e369455687371c6e404c6638b7d0fde43b2748cd9f1d254a566ca8c4a9afb0e547f14df797d62f9480a5007946e4462929ca591f81478e664821f1ec149d61ca901e9ef32fc41b18cc0a5030d9c6154e8b929e3a2a8e2d09f1c3d476e0aa8fe32196346c69a8f66a59f253c2868627259e2e6a941cc832505451e1268f20a4d33c443059093178630826ddcc27058238ac7348cbb183d4ad61819046a5572cc459b8ffaa423066c6a55283872a31dc7f2865f1c5640e294cc69116f60cb47cf8d6d09f24a649418f709773428c622527da18a1cec86351ad8eda33c476452a3993a32a46c48e04a2bb45746d1525d8eda3bd46358f9aa353390477091c91aae36546e690a2a39345746ac529f9b3e44ca8e8ce411b29471e8e38bcb178e474275bc41f21f5487690e8eb7253d49e633b8d849d6f3b446ed521da3ee487461b8d5723ea497c6c28eb723ea497c93c8d849d6f3adc8fb8c37094e1fd473291c9243e3b9c7e3820f0bee395c6ed90a5225e40746638ced23513ade84d8e19203a376c91d91c90a2e1dc47328d9b19da331c5be92b918de003c3968db321f6181c20f8eb71839454e0089152a3532df48fb84a71cca4ae4637800f0e5a36cc87d8607083e3adc60e5279a3ee487461b8b5f16ba212493c884923ee487461b8b5f16ba2b3425391a91cca376c524925d23f6371c3968e6709f23ab48095279a136407493c8d9b084639945248dc70e5a399c27c8ead202535d66998831198e35d293cccc724f14a7e8fb8c371aae429470c8fc30b2636127d5c64d1cbd484e4cf859b1e69466e1888feea4ef0e5473551f79da2376c8528bcd2396383c6138bcb1c9247dc8e38c37178e49dc5bd86c5233649dc5bd91f725724a74909519ba25e45b48cd92591842495c80e51d79a5e43fa93bd2771da2376c8528bcd2396383c6138b37166247d492f91f7186e39cc6c291d7170e45b45908fab193a33ac6768e05203a2bfc63c8ffa9f573eac8e58e1323ea2f347078c27186e3b446ed925f1b0a475c5c3916d24c2319c8fb818917e23b4c74b872d072246640bb929e9f5730dc7688ddb23ea497c6c291d7170e45b45e691cb1c1e309c69283631f56455a8ebcbcd2396383c61387571da2376c8fa925f23ee30dc6ab912f1c324ae48eb92a2a4ef49dc8d691f724fa2f345bd81890d223e7c39881dd1ae237a462c8eb702ee466292cc6911de6357c7cf521799a230aa751cced1de647e67478e869dcb2184859522fa38e2f2c5e3914ea4ef1b1493e51ada4fa47d48d68d2524ee44bc6ed923b245e47242d88ee522ad398e6f28e86a45f48bc93bd27d23ee4a7493b51ada38e47046ef91ad1cc6376c897927d23ee4a7493b927c9e0b471c5e58bc7212637428d6d1ad1e0a49f45af8b5d17662dec5f891f9001e1cb483a8ef7202547e693e8b7b235a3c148fc89ad23ee471c8e08ddf23ea487461b8ea317e249f45bd91ad1e0a44bc6ed91f50d760ff47808c37243a47e44d6823d23ee471c8e08ddf242e49648fa915705aa2fc493e8b7b238e47046ef91f70d760ff45dc8bb31a7e49149088f2f1e962eec6e78ef709ce34b433f80c91c7a379a92ccdc718de42fc8fd8ceb19de14cc6f08e5724b217dc04b8109041e47fc9558fc69d47426c6cd8a0523de47ec6e38d3f248a3cc4696867f1d4546b6362927c95b73a7c7e35213a3ee31bc85f8cd919b614cc60e841f17ee4a9a95ecce325793c1693e91f7253a49da8fcd1f523f244bc6ed923b245e4722662ccaf219135fe58d80b9219548be93e832d16f62d7c5ae8bb317e248bc007872d20ea3bdc809522f865a2dec90b91f714922d7c5e68b5d217e31bc2998cdb245e35fc5dd8b991fbd47e68fb927d253a49da91cccb10f42432a93bd1f7257242fc637853319b2307420f9276a4fb47d493e923924be25dc6c2525f9f86497c8fc90a515a648fc6ed51df812e3d2291cd1f524722e4c5c391df1b0a49f48e391c11bbe47dc61b8abf198a1d5c52b90650a82) (ReplayFast.packedGroup 6 0x1345fb8dd323fe37fc65d87bd002239a29a9d1ad18953afe61a8e13185a3b9c7e38e411b2a37348519235188a2df47fd8cc719ee3a4c5568da51aae45746a88ac3190e30c47708d490eae3afc5be8cc7186a384c6168ee71f8e2ab46d2915d186235446a4935316fa331c5618d490eae30d47098c2d1632454c5778dff1a4a0a1408c89bf159631cc8bd8169059a3d947c18470a6a747243b6880d175e26fc8a98dfe9d7f4a5466686271912365c6e287371af632d46fb901917ee107c7eb8ebf1602472458e8ff70b2a2bba9a8cc7f158630d47098c2d1dce3f1c8a98fe323861fdc5658c731fde05a42118e8f1b894d3e7c88af921894d366ef83eca69339046518ca91b86371430f8e6ea29b2cec8a6533f8eda331c87690fb1d96060c7d0934b96d23682984c9bf2611393e3688da09a93352459d8e4e9ff730d47098c2d1dce3f1c6d28aad1ff62ffc7208ee11b2a37348518d57203645746a88c31158631ec7078c2724a22b2c9a18b87087e2ee49a391c916f6180427e8f130e6207747658dd91ae24d2c032843f138a371462c8c11181e4d147ea534b9fde1fdc7f1534596d6272a9a1c23d1dce3f1c5568da52146355c8ae8d5118f630c47208ee1246a3a4c6228b7d26864a543138513268a472440684fd1e264b245498015193a33ac6728e231b8a370c74688e30ad634b47a34ffb986a384c6168ee71f8e36945568e411dc236546e690a31aae406c8ae8d5118623fec9a58b8717724cfc928934715964d248e4534b986a384c6168ee71f8e2ab46d28e411b2a37348518d5722ba30c46a88ee1246a3a4c6228b7d267e49445659343252a189c28993452392203427e8f13002a35ec2d08db09ff730d47098c2d1dce3f1c5568da51c8236546e690a31aae45746a88c7b190e30c41f6933b17d62f9c5f28ddf16622cdc59d8d4924a22b2c99e8b87087e2ee45908ffb195632bc6e28c4b1eda189c83f8428a69310fc30084fd16f63c4c0ee8d7115261cc47738fc71c8236546e68b87177231ec56191531fc637fc68d87f723de27146e28bb11aee335c66c8cdb1bee374c339904e9ba72a4c6b4873120823e146e98f7ca68f31ec56186771fc61fdc7f753458a26494411e875718f62b0c2c98fe323c2346c5448dc324963c9c6728d2d09ae42dc73c917b1b7214ec2388f64a6871d5c5be8ee71f8e2ab46d2915d1aa231ec5618c311c823b848a98fe31bfe26fc6659341239220343008baea6832c64817533f9d022d1c6a4507f9bb20e7299ecee71f8e2ab46d290a31aae45746188e41246a3a4c6228cf716fa4cf45be81550eae3b9c7e38aad1b4a45746a88c7b1586321c6188e411dc232bc7fd91531fc62c246ff902f219226fc66591c91a2243c4406907f08514cf694a8ccd0c4e144c80a87370a4620fc7b690b70ef2339485e533b8e42383a99ccceb1b4d4cde66e90fa9d2b3edc74a90c0a66b2db47b4533384ba0b6c8c55331894e108c8c5532f9a363f8a996c7f50ee24092552c64d15492d9e5f884731e2938ee6648d0f043e38ea73dcc0318022ff4710cb3b167e38847e48e7b1c222d9a8b2c101011e4592995d09b138a366a994cb5321814c9e5fb9014a3671ffc8d94ed98ffe3b62992cf4913663e8a991cced1b5a36bc95e9321951e31a46a28f7519a2479298fcee9243e49a298ec02b18bd4c065a19301213d4c6e5a19239207224da977cc8325dd4c6643a8f72a62f381498accf10c4e42dc9678e37223e21d489653139c4a3dea988cd2d1dce0ff41b5859b212e3a7c5198cc91ee54c3e5a18395190640e47f2530d96fa1fbc984530b8c4e42da747c50d1de63a3c5cd5309998e4ab487753079d16322488f53058d760ff46f8910d185a2e545cb8d5122ba4c0c6fc85f6a2bb45745548da2a21b44346ed8e571bf217da981cd5725fa2b4c5668e57185a376c5c98e18a38b38bc8e253018a822d0459e8e4b17f2426297ed2fd185a2b6472b92ff9bb6444297ecb8d1bba45b2728cb7b065a4bc43988f9ea33f4bec8cf8b91171e394297dcb8b171239468ae8c309edb189c96b4e1fa3c23b8c6d68d0d05ee3e2a7e5cfc91f96387c5b3cbc31ba1386e6bd8e1b22322d9c5b18f6c9d1b144c7468e5122554ba663d8ed325d21cb497792f9a5a23a7a97bcceb17222e3c0c4915d1da630c400786271c6e4b5a97acee9077a273484b8f11041a4baa716c8811e5a3d1483280a8a5df0e5476c8f93a0d201ea8a0cfc71dce0ff46f88deb22820ff46f88deb1f8e3b9c6968f93212e4bbc0f7872d217e10b42928e2ca2833e2454690970a4e3e4e10685c51f2544468888d569f272e3c9788f93080626c43bf8f6f2282163c69352f38a4a43da884cb231be2447c5c492d122123a7c55d9282a5db10fc7698a8f1a8a003c83c83910e5a44cc6e68fc71dce3ba489f8f1125e2425c9778f891a1a2a346d692ed25022fdc29284a119a643fa978c20d0b8a412a977cd2d1ad240347e38ee707fa425c712888b1d3e163c6f352ed887e0f6c1b3904b1ce2137c80c4ea196fa3b4c5478d450e5a44cc6e68b4317623ba47e4913f1e221fbc49c90fb19ba33446fb9095213e3a8469685271f12425c6868a8d250236b2975c5c51d754ba65be8ee71dd227343ff8f111d3e1fbc6fa8ccb25413aee75d8df49d432df45a08b3d0fde3a846b2842d1c5d)) (q (ReplayFast.packedGroup 6 0x2b0c5518aa11b2a37347498ebf14ae419493a80a91bfe49a4968932d06d6127c3968f4b1a7e371a86bcb19229233b468c828516fa331c6878ac321ae34cc3f790ef18d24a947ba50d79632452494f90d7163233b42b78285198e31545618c8715462a8437a8a5720ca49d480f80a91bfe325496881830e5a440c7ba8dc71dde49a46968d3f138e4cb479850d79d7e3a4c6ca8dcc9ad737149b792871ad645fc7498d951b993d560fe90c49e372c7465a8ac3190e2a8465491051c5a3e442ca8af916264312716cac316322bbc882d0610e9542260158fd8a0bb25dc79450339c6e3a9c6d3802b20f540ae769800f151e38dc7538da7005641ca8bfcca9163a2a7c2538ebf0dea1d2c816905920b645fc86281fd21854dbe9b78b1d196a15bc142929f18aa2b0c6438aa315422a7c79686f50e96295c031902b205a40cc81a905920b6417480f9089192244148628ed7219e417c9b48b2d138e06c456f81fd1d8649a48618d37096a38b48bf8f1b06d63d5486b8f2aa54b087c6ff927514ae172c75f8a3b1e593c3656184e7250540de5568da526c245746a88e4122922df46638dcf253e30b46878ac318623fec68f8169206e336c64e8cf119da4a546e28b191b2637fc0088c8326e23f940a790cb1a6a3c343f78939106243bc6348e2325493c3694f8aa315423c342538adea06f2ab46d2936122ba30c40b48d1f1aa239048a48d0f1b9e3fec9b693671b8a4dbc78652a5989a2e6a6c9cb7d198e26fc9528d929e1b2c7465a929f1586321c5508f0d196a31545618c8715462a8454f86f50e96295c0319065205640cc81a903720b64dc484580a922063bbc5978b2d0b2a271c16e81b1203e324486290cf1dae2b7c5a28ec315f22bdc59a8b3324d23d1469b84b51f32436446d8f1aa1b343647004f0d9e5a3e44544859516264da48628c911e1a3f9a9b4caf91d212c4e0a4832722062c4a9b3d14902d24db468f929f185a4d9c9b48ac319064dc452b8fe522924a7c62a8aa31542322494a8b1926e625dc934537395de2b7a9b4cb7d26d14dc656180111906407a9b7c4a71d2636546e653278e6e4c9c9af536d90624c329b5c4a721894da66ff8c7326114d9e6768b7d0ade00445658dff18e605a498453619c823932923caa11c82491c74191c91c824d846ca8dcca6cb2b0c6438aa105ba40bc3a5910520bd4d8e2b78c76a6b33b8c7998f49049a329456453619c824d545568da51d064574618929f1b9e30b463d8ac31d262ee494a85930c4e4d846668b7d19ee30b463d8ac314ae018c80f90851a3615bc00891e1159637fc6e18513137e332c67290b70e6e40346b48df7203234149ad5361a37e2c746e28ceb26c233345be8cf7185a346c544856f00223c945658dff09ae3db44df8ccb1cf21cdc6dc8d7b0a7640346b48df708e23f847468d0526b14d8663b862d23c2370c13d936104f633ac6668b7d19ee3db439b8d7b1bee2a3c80c817721814d8656582851e4a342426b8e7926c241e432689caa6c3003c6fa535f8e6e35ec6fb8fe0a37f189c2c98c7b1c822b0c6438ebf22e23e448178acb0b2a342457c8af51fce31dc8df862d1b8a47847d18f6d1b8632341ce827b20be37649aecb0104c94d6e7be93599f0a185471253559d224d5e58c8caf18f62b0c2c993570b262c646578c7b153e1bd43a58063205a4164842935521914d5e7c8934115ea31dc3168fa2a6ab47848614d9782ee43fa741ce411c99310616e901ea6a31434032843f19e246b43138d8917520e746ec904b182e183265ec757158a3fbc4588f2c9d7f2afc1428aee9ff730d47098c2d1dce3f1c6d28aad1ff63afc7208ee11b2a37348518d5722ba35446188c871586352465e8b870a1a2ee45908c7f26a247245bd876d097e46b40328f9b189648ac3988dc51bb2412c58b8ca9182e4aac04a8c4116022cbc7fb5351986a384c6168ee71f8e37345c38bb9155a30c49a88d50997b30d47098c2d1dce3f1c5568da51c8236546e690a31aae45746188ee11ff648d46228b7d197a4a547418c351c2630b47738fc71d7e390465e92951b2a37348519235188a3a4c6a48a2b0eae2ab46d28d5722ba35445618c311ff6189c6448d971b8a0e742538b1d1bb245ec73c827f1166272c68b86f7218a32846e14e83a35a47228bdc11909ae3ca265ecc351c2630b47738fc71d7e39046ca8dcd214648d46228b7d1ff6331c6a482c1155a36946ab915d1aa22b0c6438c311dc232f46ca8dcd1d2635240aa8757186a384c6168ee71f8e2ab46d290a31aae45746a88ac318622c649a0915315de3f8c6ff8d25050a04646488acb18e639e48bd90cb02d20b344598f651a6a034c5f89352997b47243b693491b8a32d458b880d175e34bc4df8dff0022320c7158c41165e32f47418ff7220a07129a4ccc726924d32727cce71c9d4d366768ea4a6932df4007872d1d9643ec3038c50a6a737a478a4ebf9a923fec61a8e13185a3b9c7e38da5155a39047708d951b9a428c6ab915d1aa230c475f8b8717724d448e48b7b26a630d47098c2d1dce3f1c7208d950eda2dec21f8f9b03ba35c47798dc524ba37345c38bb918fe2c846438d4926924aac58b934d26aa33248a98dfea6ab34b4549876d16f631fc5908ac3190e3524160911b19aa335c66d8cf526aa2b0c16e8fe2a6ab3fdc58090150db6) (q (ReplayFast.packedGroup 6 0x321c5508ed70cde0dbc82d8b130d1a16548f54e8d852236c2699cb2f0b3a2c4c867517da2fa3c4278dccab196a3c6c962537386de1674717518d998e4bcc3f7918ca05733ac8154d8d9af6005471dc80d1e25401e5e48c609f7b20347ce4d6b8326339496c50038c0232bc5bc8c7b185a13f491b8a93002a4b447118dff26e2053c3ce90cb1d7a34d4696888b20053c6e63d8c8709ee4b8c81452b3901a4acc95e5247a48e3c6c9238ad10d760ff46f88df90bee35ac7e38ee7260647247de86bb07fa37c46fc85f71f8e3b9c72b8acd1d262b4c6168b97172a4c0c8ae8c311bb64b9c57090071c764cc43b88eab1b1a4c7a71dc5f71dce395c56286bb07fa3acc7368b19140a1ef4702931f1d3e189c4a78e3aa00f2b4c7e38ee7185a2b3435d83fd1be237e42fb93031cae376c5dd92e71d262b846f5900726621dc4755931f19da20c449c8e5ca00f1aec1fe8df11bd62b4c7e38ee7185a300c5cb8b9522ba30c45df8bbd177637e42fb8e5725ce31fc5628eb324d62c6458e8e051d56189c678900717e216840a890330e6e36e448685e108e20c3474293731a663a3466087bd09724c7c69691049f7b17dc72b8acd1d262b4c6168b97172a4c0c8ae8c311bb62b448e48bbf177a2eec9738dcd18fe2a7c5628ae10d76457c33b8eb324d62c6458e8e051d56189c7de8bf115a630b45cb8b9522ba30c43138ad1239219dc6018ac51eda2b942d081510e6e36e46d78471061a32947468cc11a5a29247a4931f0f3a28148104fbd959615bc736901f140a0d6452b879d11361d7498f8f2521ba21249ac8d2d077a3ef484b8e1b046d35ae91a92469e3748d47e393051dcd363652488491b19441669f8f309b1b3ab46c68dc69cc7398c2665373a6e2407c74f8d1b124e378a987c56f24f649d68468062a5e705a44188b9a95cb33ac96b8d7b25c93ace63f8ac524d63cb452b901f0fee4082935cc7f158a079c544926aa48f491c7e38ee7260a491c7e38ee725ce1aec1fe8df1154237e42fb930323923acc5728ad92266447c89f8e5719ee4bec6ed8e1925e6406c6638b7d24ea37c488f8b7d0bee395c8998ad91bb6386480d8cc719ee2d0c5728169254a38146668627188e1cdc9af841f21f549d66f59275050a2df46638b8919ee3b9c774913f16862d0459e8ac31f922c6486c8dd11e5a2f146679095213e38bc20f8d0321f643c47c190ef0e5a13348cb8eab0a2e4c3c78893731d3d49d67028ccd129e189c623873726be107c87d4eb3a48e3f1c77386bb07fa37c46fc85f71dd230b45c68bfd1cf631147408e571bb638647598fc71dce30b47748e7b172e1aec1fe8df11bf217dc9818b9522ba30c472b8d5517822ef455091c915864b9c93a8fc71dce3ba473d9104a4eb49d477386bb07fa37c46fc85f71cae35546ed8b9726062e548ae8c311dd239ec6018bbd17762e3456192e71e3605a46aa8ee71dd239ec56186bb07fa33b46b58e2d15de381458f8f6d1b722fc42d08151061a391c6608e5f1492135c98f87f51e4d3c6e7559331163a3c6c5778e051a4a25dc6789033263e178486b527595960a1475f8e2d163a38147558cf10c4e419c1ce8d7b1ae62a3c93a8f270fea31bc524931e9d673f1c7738c2d171a31142fb8e571bb638646018ddf1c222e5c9818b9522ba30c46aa8dcd17822ef455091c91586321c97386bb07fa457c63d859326ae38143138eb318f62b0c7e38ee71dd237c452b806326e2407c8428e9f1a3615bc8f08deb1ba236b46838bf50056339496d4eb39d663aac90d8c7b15863b9c7748ceb1eda36e46bd92e51b5e4784316879d18ee4dc468d8e9f263a374290dcacb050a15bc7928c771a12135c3168e5f23c20d8c3268daf2436272a9b9c21f2275465e67692bd232e394a832d06501523cbc69f90dea54b05a45be8cc71dce3ba486c92a526e605a45be8ced265a4c229b9ceab26e634944bb81191e22397c41887ef024e43ec18e8f650cca37429b9cb19254a3b9c7748ac31e5a4cb428b8e9f1e22364c66d936ca65b2b0c64190611fcd4366830874aa4934bbc74f53099d3e249c98452a59dce3ba40088e9f1ba2341c6c952f39f8e3b9c77486bb07fa37c46fc85f71cae44fc8998b4316522c8c56c8ae515864b9c63d8b7d25e62df463d8aa11f8e3b9c35d83fd1be237e42fb930325f633dc97392a5249231ec5618ee71dd22c6484589531e224364302932d1d55436663d90391fc949267028f99199a3db439b839d1b7237dc1869249209d4bce6f582850ade407c8468c7714ae28fc32f851b1db22c3458a8e9f2116374466589bf0c0a254c5e28d071f0643cc7558f1125e6413a7ccceab0c0a2c74845524997ee16840a89248a1172b0c54f8f911e5a046454490dd20623f92996cee71dd2346c0088e9f1ba2332c1f880fb178a341c7be84cd02463e0c6028bad0a4a3832952d0390de934ce49c88311edd49d668484d71cbe0d8c55250d790623dba6b5cced177634944bb8d6b263d3a167e38e9f1be23a146f54d6b90623972759c593196a2c745778f910b2a2be45898eb2a63b341c5fa931ca48f2ab46d2936122ba354455091c9248e4d845568da522ba3544720929f1862373c7fd9037159635ac1429149253e30b46878ac31a3233b464492951632435c5198b631dbe49d469992a5261949d658c828518aa) (ReplayFast.packedGroup 6 0x30b46019095177a2eec35d83fd158633b469992e323c62b2c74f87bd250534ce3b68b7b101a3e6c0ee8d711b8e34fc6768ad31dce30b484f801518d21cc46b98bfd18fe2b0c35d83fd263e34cc5028acb0ade11149888c770d8a2a941a98e4b1cbd4b6e75592db1cae376c5668e9315c2281499993731fe2401296dd31f065a4b8c7b78acb043e3a7c3de92829fe748d47e38ee726062e52756d3051dce3f1c5568da526c232e68ae8d50a00b344c65492089c970bb47a187ed1c5e392c5978cb9200940267168ad30d760ff46f88df90bee2b8463f9247201230b491a92e71cae2eec5de8ddb22be2dec4068ead0d760ff46f8880d16f62b4c6168c7f1586023c5028ff326c637ac30084fd1e262a4c0ee8d6d1af237a45724eada63e0cb47cf8a9303ba35b46bc8de909f23ab47b78d2d14923aac4e28ae525b540267168ee71f8e48d2740cc7f16422b0c6438aa10ade39b484689c721f23fe288ac2590c4e33ac88a4e2d8d760ff46f88df90bee2a849238e2d1f8e3b9c77493031f924b9c5ca8e7b16f63a0456c8b3d1682447c8e28e57212a376c84f8e19101a38bc20f900916822cf47e38ee71dd247147e49095213e38bc20f8bf7101a2dec5ad832d1f3e2a4c6b690fb19be257487b4b5b98f62d0459e8fc71dce3ba48e28fc9212a427c717913f1be23c445ad8c7b101a44cc5a08b3d16462c945bd8ac31be234646d58e05226a107c5bd8601246e2ebc0ee8cd91ae205dc63751359bd615bc9b189cd088a41a4176817d07ee1cf47a18f35226a1e847ab4b5b9d5632ac0b68b5b172e37ac9b189cd1b2d402680d876d198e2eba740d2471c5a3f1c7738e7b16f62a8435d83fd1be237e42fb9303172a2b0c6168bbb177a2034740876d1f3635b427c900925c60cb47b78acb043e15bc74f8c8320723f92804d247154238b47e38ee70d760ff46f88df90bee4c0c5ca8c2d1aaa39ec72b880d16f63a043b68f9b03ba37a46b880151af631a45498d7920121cc46ec8d6d171a31146ed8e1918063ba47e49095213e2ff45ab92e7263e3bdc6ed933325453bde7558bb119da48ac69986c517e23bdc67d8ccf17aa40540cb8f1499f73f6467d8a6308e633242148f61174a09148cb4d33901a2dec3b68f9b03ba37a45498d791ada13f4572cc0317e23bdc3328fd908e61e9478a4e81a48e2a847168fc71dce1aec1fe8df11bf217dc9818b95185a355473d8e57101a2e346228ddb1c322ef45dd8b7b25ce457c63d8e811dce30b46aa86bb07fa37c46fc8c031cf64b9c57281011aaa17dc72b8c031dce3ba47e49095213e2ff45bd8601246e00546bd8d330c022dec0808c7b1aaa37349598dad20424782699ceab195634cc58b8e050c4e435a572cae515953a0698f832d1f3e35b427c8f6f1a5a3a0463d8dab1c0a32bc8108ebc9d033aac47192db11c600547118a931ad21cc48208ee7185a355435d83fd1be237e42fb8e571cf6300c7748fc9212a427c5fe8e811bbe384430091891d3e004478d8e051b06374296dcacb26c618b48bb50d78b4236c273dcee9168639ec61652e38eda20c49714aa597822ef455252e381c63dbc94b8fbca0b740e47f252a3a54634cc58b8e0519e23622699cd3320b638ba572d3630c5a31ec2fb8e57139a3af46578d8d1c093c6e65a8c7b1586321c5508f1b162e3f947f38e2f22062cbc82f4b97a38a44fc788880d16f618047898731152636de6558c7b1f9242545a190211e923e8c69680971a1a4c0495a8db722552e5635d83fd1be24bec88f8c2d172a2e5c6c8d15d1861386e71c9310a66f3c4c844c0151ada35ec6d8819d21114d8e63d8ac326c5408681c844ca38b2d0c5a08b3d1f922f245fd91c496b731ec5618d2509fa37ac2b789cd20d202a45ad4d978c5a3d22716d247155a36949b0915d186238b43b68b7b1c82373c8a48cc7101a2ebc7cd841f0e6200546ec903d18d2393c71090bd209e453e5f58be7012938866ec8ced1b422dac827917d97d62f9c2144e2d961631ec9238b7b155a36949b0915d1862390494f8dcf190e2a8c5508a9f1ff638b4406914916f64a7c62a8dab252a45f46ca8dcd1d2638845e28bc9229d38865bd8c551c422fdc20f8d97195e31ec561856f18ee18b475e89cd204249a26cbcacb0c0248dc5d78a9319be365a8becb7b101a452467b929f185a31548be933702023a4c6ca8dcca66f4cdc5bd8dab252a32bc4068c7b1c3637fc66592d1137e2ebc3968601257a2b2c6e18d9123c14cde7498d951b9945f68be9007065a1fbc7cf8a93266e37da8bed02116f645f47408bf7083e2b92716cdc5196a32ac7168b33166e4b8c64d89e5029e21747f68fbf1b86430c58f929504b233947644e2da48e2ab46d2936122ba30c4720880d229233dc5bd8dcf1c5a4a5412c91eb1d923e6c66c8731175e107c8274e47901a2dec66682590c4e09942918dd9202a1cc44aa8f12963f32ac58b90c89c5b2c5c8824e1b98f636fc9b8879ca0432dec19687ef1f3e2a4c0ee90fb1ae23364637852520312b960bb86c524fe3e7c87b8a9319be43ea882d14918f64a7c5618d951b9a3a4c8018acb0ade40e47f251eb97ce2fac66686271bee148c2144d33996a2b0c6438aa11a6536363138259101a2dec3628d831b0e36343988db105223a72746c62704b22dec3628d8d1d1a318282dccb51586)))) (q (q (ReplayFast.packedGroup 6 0x321c5508a9f15c62e4c7598771084637146768ef303123a6454783911a6231a495f80d514ae226c38f8bbf1de62a3c63483910a1a10fc94f8c5502d24bcc95a90931e212efe71882850ade3c8c846906921ba43e47fc8b2d03622efc1268edf25e249a25dfcf1f1ffa2cfc69b4ae59d1637125ddcead1c822e1c5dc8d951b9935566cf90a2a23f31ec7f152bf95864dc480f8dff0ade33246398f74a61f2b0c9874f9999d63b4c75d800f16d638dc88c4b95a1462ee433b901a9d5b3ab49b0d3051dce3f1c5568da51aa24d848ae500995864022716cd351e2d3ab635d83fd1be237e42fb8aa11d5a3fec71692e7260639045ca8fc71f324afc8e4876d16f6447c6aa8e57101a46b47cd8e050e622a4c00a8d731ad231a45dd8f99154238b435d83fd1be237e42fb9303172a4afc8e4876d1d5a4b9c720911f101a2dec7cd81dd1bd22a4c6bc8d6d09fa2b925ddcdeb0d76039c2fb9303154247245dd8bbf0ade0ff456191c319063a7c9af8c851cae376c6aa8bc1177a2e345ca876d25ce3e9c66d8ced1ef63aac10f8d9926664c7a7d3cee907fa36847b091e314662db46969269212e3e9c222920b1cbd4d7e1fe8d250e06109472f8de31a5a05ec799824d212d36665158155162e32a480290cb1a7e34d42278efca23f2dec5509303172a1db47e38ac305821aec1fe8df1185a2c9c591911f198e20347cd8baf002a181c1a289bf18d2388c74f801119063c0c8e18d2d1b3237aa95fcf991c5a4b9c7208fc715421aec1fe8df11bf217dc9818b9515863ab407392bf129e33c49af8bbd1782189c623839d1c6e35cc43a8fcb1d5a1aec1fe8df11bf217dc71692e71c823e6495f8aa126062e549af894f177e2eec67891531cc53f2e6f582850ade470c64291811ec228cc5b48b6d1a5a425c799824d1cbe0d8c7d3535f929e333435d83fd1be230b488f8cf7198e2df4313935f188d4afe5509303172a2b0c0aa87570d760ff46f892bf1f8e3ba45618a9f0fae12340aa875707fa37c45928ad916522cf45a08b432266447c72b8d4b198e2df47028b1922a63a7c4df92d121da060c9b38deb050a3bc48e192391e4632448658fcb20c240a469a8a7301aa437469b8f1f049a425c519817b1eea427c66d8cf52376448c84c8dd11bbe2fec70852bf985a2e345dd8bbf1aaa395c7028b1922a64afc7e38e9f1a3e05a416689271d0a398c48684cd193a38546f290cb173634d499a52bf9bd6470c75f8c7f26794d9e968818302d2364c66d8e869f332a8471686bb07fa37c46fc85f726062e549738e411d5a3fec7cc8b7b26ce096495f8b8d1806395c6ed915f101a189c9288f9b211237aa95fcaa126062e549b3825916f61aec1fe8df1185a447c8948cf724a237ac406862709fa48dc8f592bf0e62107c827536796f62a849818b95158608f435d83fd1be24d9c5bd8fc71be2447c89492511bd6180491b915325f22a4a9b3cc2d171a2eec5df8bc11806355472b8ddb1c0a457c4068caf18f649448a98fe31bd6346c30084fd246e1cc45498d791ad220ac6f38bf51a5a44ac7c48d0d25694cde27e93369f332a842fb9303172a4b9c7748ac3047a1d5c35d83fd1be247248ec8c2d171a35546e68e571bb6457c63d9251268e37ac7f1933d205e164c9a091e1163a38146d68eab0a26445a8eccfc70bee1d5c6f88ad92266447c8948e5718f649448ec8deb1d3e4b4439b831d1cf63814289862722323e6273dcc7b059a05543ab8b19195e422c86589531a6a49a449c83f11da9373e5388985202d4cf66228ddd1c31398e68f8fc71d3e398c742534396462c9c69689271e063a7a716caa11d5a0b047738fc7155a369491a8e831c8245748a48c311c5a2df49a18b0b198e4cf47738fc7246a39049a18b0b1d0636546e68e93155a36948ae8c311b9e2b0c75687571ff639ec8a4929f19da322494a8b1926ce3afc5654e7b9b8a32d458e84a726ca39ea99ed1c90eda20345d78d2f137e37fc0088c831c554d0e7738fc71c8238b46ca8dcd166e2cc494f8ead24a22b2c9a18beb17ce2f9499e4e2d9dce3f1c91a8e41155a3694741915d186245246e78e2d1616331c9238b790eda20347cd8baf0e620054765841f1bb240f46348e4f1d6e331c7104eb7a17a453c7ee52479dce3f1c91a8e41229238b45858cc719ee2ab46d28e8322ba30c46e78aa11d5a3fec8e48b7d248e452494f8ee71f8e373c5518aa10eae33b4644929516324d9c5658ebf16563faa923cdc5248e4a54666862720ce4d7e39b8eb726bd491e5618b1d14561d5c92384a71d2636546e65009850a3cb273dca2b0eae3e447f193691922431277cc1691df20e74833524799523e449b490c49c5b3b9c7e392351c824a7c5568da51d064574618914915423ab49288acb1c5a47245bc860109fa20347898a9325a2454c6ff4ff3995631ec11e8b1722ee34b48ed4e2d98f63b9c7e38aad1b4a48d4741915d186239048a48ac30eae47646ff8fe326aa2a2496892950e6e3db46e28605163a3cb2756cead0d760ff46f88aa11bf217dc7168ff3248e39ec7738fc72469491e9238b7b20121db47168acd1d2637345698c551f921aec1fe8df11bf217dc63f8ac3246a395c6ca8fc71dce20348d68c2d1f3638145dd8bbd17fa300c6b6909509f2427c96d876d16f620347cd801518d22b4c62a8fc91dce) (ReplayFast.packedGroup 6 0x3fcc6db4e6f831239bc6769206a1733ab435d83fd1be237e42fb8b9323523f1c7738c2d1cae376c5c88b8f26064574618913316522c8c56992e715862a8457190b9161a2c6458e8e051d564c1c89b8c7b25ee31046f550b99d5a2e4c8d48fc71dce30b489986bb07fa37c46fc85f71cae3fec5c88b8f260645746188ddb25ce42e475592f51c0a2b4c571930f226e14348238ead172646a47e38ee7185a3ba47fd86bb07fa37c46fc85f7260644cc72b8b91171e45746188ddb25ce42e475592f51c0a189c21f8ae315a64c3c89b9067073a38dc43a8db9061a14344a78cf116462c945618ef9256a39f472f811918c2145c8328b14a08f37ac8238c8523013106142856f20d21cf428d50478ade0a1421f850d0c4e253c833839d208e3474561906907ee3ccc69692cea207340c854530f996a2b0c6438aa118f64c3c37a874b14ae440c620905ea5eb10fc5a08b43167a2ca45698b251f8e3b9c7748ac3153e2b8c1fe8df121b232a498791370a1a4bd46428c831d3e2c546918b431dce3ba499692689a4737ac1428f2324d2087c2c78d2302aa28ac24687d7247240e47788ffd205209b483180d51872437469b90c71e3e345c126909725e217144b383d508063dd47b78cdb1c6b10947be4d238b1e2d0c5a08b3d1f9244fc8e28dd1212a427c5fa913b1a0e38bc091895d1c192c564bb85171e594bd65a190d91f8e3b9c7748ae31be2422c28b9269265a3e4c6f5532d8a1a05a49798875030638548068d6923123a7c008932ca61f31ec302908aa1732e445c7915d18621aec1fe8df11bf217dc5c98fc71dce30b472b8ddb16862c8c5698b2715862a7c57190b903122e445c7915d186210fc35d83fd1be237e42fb8b931f8e3b9c6168e5722662ca45918ee9158631ec82d8e0519d64c3c55092f6a61f37ac142856f23aa4c3c834910f227e254c1fb873d25ea3b4c803851b1e6a003c5248b151a6a36cc73d50b9a26e14346768ef31d322a3c1c890d918d2410c7478deb050a3c8c7c98c8519063dd474f817b043e42e469190dd20c63ff27c9c56f158641a47fe4e8f9de62a3c6348ced0a1a2b0c0b48ea31d1e368474f8d2d190a00447c94e7b9092330282dcc7b17263f1c7738c2d16863ba45618ae30d760ff46f890d92042422c4a9926920b632bc63d8189087e2e4c7e38ee7185a3ba435d83fd1be237e42fb8ae31a3e4bb48a98e9f1cf60fc42c7831d106e40346b492f11c69416e6f5856f20b54bb649c8d1f031210fc8998dcd16862d0459e8b9325da33bc67191411b592e566418f939f263c0a8d4cac31d5a2b8c5c78b9117263fec720929f25ce31547738e8322ba30c48d484bf172a31fc6ca8dcd21462dec7408e8d1d0246a47568e831c822dec5ca8d951b9a428c5c88b8f22ba30c425f929f1ff6180427e8f130e6200540ee8dd91af63bb45c88b8f22ba30c425f860116f613f478981dd1ae231545c9818924b235dc62c901b193a4b7c52492689ddb371458b8c4b0c4e45f46d8819d00562f3a746ce311d1a15bc5bd8c7f097e2b0c0c4908d18ee18b47888eec9d1b371458b8c4b04b246b480d919519564d8c736926b0c5a34bc8bb93251a5a3b7c746832d24c93c466ca9115189606245bd84bf253e31545c98caf1e2249a41968e511f3e3b7c0ee83bd1ae23e2495e8a8d1b853a068d48ead1d0639045bd8b951b2a37348518b91171e457461892e71dce4a7c5718ffb1d0246a47568e831c822dec5ca8d951b9a428c5c88b8f22ba30c425f929f25ce3fec30084fd1e261cc400a81dd1bb235ec8168b91171e457461884bf0c022dec27e8f1303ba35c400a8e23152635a4398904118fe4a7c62a92e715862e4c0c492b31de635dc6e1901b193a4b7c93492b72312394463b8dff1dbe18b44459358a05b371481684bf0c022dec27e8f1303ba37a400a8e2318d22a4c6b487312086347c63f8c5515862b8c6548ff50a1a49746398a4d25e64ad43de8c6104ba2eac7f884f71a2e433c8258d3f232242e27fad04118fe3154561901b232a420c93492b7231242346ff87bd1fe940b662586271b6245f40ce802b179d3a067188e8116f612fc0c49115189640b47764e819b8a2b2462591ad232a3a02564cb7b097e3154561926b24d22b2492e821f25052b266548ac30ade31fc846884315c6406c8ca902d1a2e4312776cbbb203540b6561856f18fe3f9c82c8c770c5a3f94816908d097e315454f8b93195e3c4466292692186394476f83bd26b1420e6548c7f15862a7c5028f111fe2420c8428eed1f464c9458f89bd15914d665468f88a5bf31fc5618f11011e42148468f49264a346c69692df1dbd3fc67f890c4a50737fc3de9282a4d72b0c12e8a051cd9337666b8cdd223544560c4911495cb38947bf4f11811e28147fa5007a00e38447884b959d5a39045c38bb91b2a37325ddc76d24554ade2b78011256e2b2a8d4cead1d0639045c88b8f22ba30c48d48ffb177636545ca92bf16322c745728c4a972b3ab47208bbb1b2a373485191a918fe2e445c78e8322ba30c421f92e71dce4a7c62a8ac3153e2b8c5c38b931ff62e5480d8eb324d62c6458e8c4b1b8a33ac0c4935915424bda9acce310ade4d8c736901f0be618b4502835914ae226c79390dd26b20ef476f820d25d649a295fc50d1c8231fc590843f25ce3b9c94f8c551586)) (q (ReplayFast.packedGroup 6 0x3f1c8468dc5163a4d845c391bf177247446e6508da6363b9c7e38e831c822ab46d2915d18624d8421f929f15862a8c5508ae31ff6423498d8ee71f8e3a0c7209361155a36948ae8c311ff63c4495f80651f8e2ab46d2915d186210fc94f8c55158619dc7598b191e1a33ac7568e311cda281493484df1f314afe6aa8e8b1e1a2c6495f4f119dce3f1c9b08b87177247446e6508da3922dec9a28f9b0eda18046aa8e3118f615bc9b1908d1fca18b47888adea68b019421f873103ba37646b88c591822303c9a2904a9f333e645b18ebaa37f108c7594f0d9b2a312a6aacd552035479e5bc91ac9e174af46718f0a9d2307f4748529598d2393a9aacb790eda2eba9b0d36126363b9c7e392351c8245247418aa126aa47245bc8aad1b4a45746188bff1ff64a547738fc726c23a0c5509355239239045568da522ba30c4406923522922de494f8c551ff6479c7188f0d26c23b9c8f38e310ade4c6c7e38e8315424d548e48e41155a36948ae8c31246a45245618aa318ba300463d9363203e423431686d513ca053c8df8b17195e31ec94f8aa3154244148648fed16662cdc71690c2a37f32bc7738fc71c824a7c6e291bf1bfe1ffc75e8fec9e1b2c2c3b68cc7175e1fbc4df8dff1e1a49a294ad29526de3b9c5bc8fc7155a3694741915d1862390440682590c4e4cdc7188dab1b8a4a7c62a8c7b26c618b47648f9b19b22a4c87d92d10fde37fc3ff906922ed4dbe8d68b0aa0d305b49344dab96f236aa8dfc533101a2de466589bf25a22ebc291872d16ca272c60790be9c5b15ac8f0900395e23baa8f3d31b1dce3f1c9b08e8315424d548e48e41155a36948ae8c31101a48d48a48b7917fe180427e8f13152600540ee8d6d18d2388c8f3931b1dce3f1c9b08e8315424d548e48e41155a36948ae8c31246a452494f8c01195e400c300880d16f213f478981dd1ae2005471187311bb22a4c2998ea525a242fc66c8dff181e43ec9b889cb068a053c6888b6f1c5a4392801cdc5162e36546e690031d25479e5858cc7269243ec9b38dc5068a37fc58b8ca926e2053c8658d351e2e2db41818da11fb2336c8f35355a6c24c6c7738fc7246a39049aa8b0b237e38c45568da51d0645746188ffb20d237149b79287204645fc7498d951b9941a68a48cc716fa15bc561934d0e5a4b4487d8dff1a5e320c834807b1c563e4a9aad3611dce46fc718856f1f8e2ab46d2931b1d0645746188e4115862a8c550923518f64d8c80f8a5726aa4a5493d86270c5a0a1494f853319d63fac94f8c010b2647847938dc31a12135c57a8e791dc622cc1de89cb1dbe21ac05889131a8a3e2a93dcdc5163a181493d51bf9dce3f1c91a91bf206e2c2a8dfcee71f8e39048df8d951b9946fe749936118f63b9c7e38aad1b4a4c6c741915d1862390494f8ac326ae4a548df86270b2614cc7b68ceb1d5a0e746bd8d0916d209fc7448a8f1cf2430460681191f163c9c6e18063210a47828dfcdc5196a2c749b29275237d3ab631385331eda33ac1ce8d7b1bb22a3c4e58c0f21814c6e98d8ead1f8e4c147734ead9d5a2e3c5c8931b1aa245747208e4ca6072fdc67685250942371c3968a8f21fe31a48d4ccdf1b414c6e98d8ead0d760ff46f88df90bee46a47e38ee726062a8485c91c916f62e4c6168e571bb62e445c7915d186244cc5698ee925ce2b0c5718ffb172a4c6c75686bb07fa37c46fc85f723523f1c7739303154242e48e48b91171e45746188b93185a395c89992e7179e381421f860116f613f478981dd1ae21cc46ec8b171d56062485f914f02ee46625cacdeb172a2c345bd843f0bee395c6ed8ad315c62c5c7558189177615bc5bd8b4316822cf45948b231dce3ba47e48ac3172631ec8ea936320d2443c8e2865f0e7a425476c851b213e3a7c69284451c5e2fc47cf900702ee35b4948929897772eec89b4b959c0a46b489b91d5238a36325e7c43f0c022dec27e8f13002a35ec3988dd903ba189c6d8917d033a00ac5e7531b9d5a1aec1fe8df11bf217dc8d48fc71dce4c0c55090b923922dec5c88b8f22ba30c421f8b93185a395c6ed913315a63ba47e492e715862b8c7fd931b1d5a1aec1fe8df11bf217dc8d48fc71dce4c0c55090b923922dec5c88b8f22ba30c421f8b93185a395c6ed8b2315a62c9c5618ae3172a3ab435d83fd1be237e42fb91a91f8e3b9c9818aa1217247245c88b8f22ba30c421f860116f613f478980151c461cc45498b93185a395c89992e71dd23fec7f392cb18f607746b887311bb210fc5a18ac3172606246bb914f19b2336c7f981dd1a36004474f8dd30ce630127f9d0391fc94b2e75592cb02da2b0c7f991c51b6d4b2e9658e049fcf31ec21f860116f613f478980151c462a4c6b4873120821aec1fe8df11bf22e4c7e38ee7185a4b9c7748ac3190e2a847f38c7b087e18045bd84fd1e2607746b880151c462a4c6b4873120821aec1fe8df11bf217dc5c98fc71dce30b45a18ee91aee327481092692312481c9764fe79d5632d493491891d3e00448468fe721f22c4482f4b95a26e497469689271d3e00445ca531b9bd64c6c2b78b43158631ec81c8fe4a63744dc286876d24ba33748d68f9b1a5a3814549801503ba4bbc6348d711d3e3bcc664813f043e3aac6d08cd51bee4254934844522724c6c4d69300a40f454c74f4db79586) (q (ReplayFast.packedGroup 6 0x37aa901cc830022480a6dbd2511bd5480e65d88ed240549a636b90b298ef31ec65991dea6c33bec5edcf9f16c2314261fcc3f17b63d3a80fc76d1f394cbe99790aca21b09643138db095531db47de50af97de3eda6f1d06b1c7a38946f151c99cfe47226d1cd57267a37348514d599d26428c5c88b8f1aae2a9c6ac8da3222a30c2898cad7159a2b548518bb91aae35646d592faa38348d472091489e132ab46d28c3122ba390472651c7a38e4bf47fd533ba67638447848dde9ba33ba473a8ffb178e3742708c3ed1c222f2477491c11ff6424c73a4e119dd247047fd8e111ce9315653e8e9b9e023a6a774cee91dce3f1c62a929fa2624a7a553caa71546296455490aea33f2fc4326919e9e1f3054787513d955a369465c4ad9a54237d288ecad115ae4474888533d9b2a37e4755519fa48a3a52770cee11c9a3a4c2c991c8a5fb42748488add97863922569ccc919c14b9e5628c7f23854836597920c98bb35748584ecd9d9a0992600c1ff12863ce2589cb7b065a3e7a995c8e32655490667292409f2b38ac7ca4c979946325a83fd07f04c9325e45290c8991f08f43ab8abf1f223cb455885951fee323c64b8fa2997b2c745618c7f084632f2914ca2b0eae2c7465a8ac326ca48a49a7cb1d094e4d3a86ccb1d196a2b0c6438aa1195243645778f910b2a2be458990c4997b32f47f1522d99e248b298dce3710ea3a1a7fdc6bb07fa37c47fd931b1802317477492e7185a2b4c56e91331bf239042fb8fc725fa395c6ed919f267a2b648e484bf16f6019489e86bb07fa37c498d8c0118ba30b48868c7b15a637e42fb92fd15ba2b648e48e5722664cf40328b7b1bb6467c25f92e71c822b0c80f86bb07fa37c498d8c0118ba30b48868ad31bf217dc97e8add15b247245bd8e572266376c8cf933d097e4b9c7208fc716863ba45ff8ffb0c0213f47d093610e622a4c00a93451c0a41046b48e231d5631dc74f918924d205b46db501f9bd615bc80f814f05561b147cf8731268a376475589cb1a22189c58f8e04a27b44f4286876d26a249749158f9b1c0a34b475587311bb2412c26f89fd182e397c4e58d11162e45cc93490590b621a3489c4db79b6e49a27d0cb7b09fa3e8256cd31b267a300462e8c2d0d760ff46f8910d1bf217dc72b8add15a64bf46ed919f25ce2b647748ffb261e4c6c99e8c0118ba30b435d83fd1be244346fc85f71cae44cc0328add15a64bf46ed919f087e4b9c7208fc716862c8c5938fc91c0a416c89e850d269a3a64747800f182e37ac83c89cb16ca3e4c6428e6ea61f3aac58e930f227a143458e8065087e2b0c5a190d9162a49a426f904b042e3ad282dd31b1802317461686bb07fa37c48868df90bee395c99e8add15a64bf46ed919f25ce39047fd8b1920b542560c990669f934cf498d8c0118ba30b456e86bb07fa37c48868ad31bf217dc97e8e571bb6467c9738e411f8e2b0c5ff8ee91f92425443c902b19d637ac7528285001e1cb45478e3718d2369c69a8dcf23aa44f4286894f1b422e6c6648d2d249147562b78ac318f6475480f930106b210ac79a512997fe0aac78a88970f4a405a9b0c80d0c4e42247cd533d98ba1aec1fe8df126363004616910d1bf217dc56c8ad3267a2b7497e8e571bb6467c9738e411f8e2b0c5a19361101a44a49b0931b1802317461686bb07fa37c48868df925ce39046008c2d0bee395c56e8ad325fa376c8cf880d15b24cf45bc8fc716861aec1fe8c771d3e4b4454986c51f3d44a68948cc726aa26fc74f8011190640e47f24c7798f62b0c00890391fc94c565498c3aa6c3317435d83fd1be24c6c6008c2d221a37e42fb8ad915a64cf456e92fd1cae376c8cf92e71c823f1c56191331dd23fec8e4936122524c542fb8e5722662b0c5a18df102d24d9c74f80111906454c63b913f0cbe4a949a19316a62b37ac98a8ac316862c6486c8f9319063a7c968872d0b9a4d347558b151d6a49a298ace05129e189c98a90671a5a1cdc97792f89c37386c833536198ba4c6c35d83fd1be23004616910d15a637e42fb92fd15ba472456c92e726c24c6c6008c5d185a1aec1fe8df1221a37e42fb8e5722662b4c97e8add23922b6499e8ddb233e4b9c7208fc715863fec29992e90bee395c2998b7d18f6343c6ed8fc716862b645698ee907fa37c458c90d9195e4084845895323b249a421687ef217e1cb488490fb1bd6336475052e99c0a33ac974853317fe40aa974cdeb23aa44fc97453619d562c749874c5da63631747738fc7155a36949b08ae31f8a4c6c7738fc71d06390455091bf23922dec8468dc5196a4d840328aad1b4a4574618843f253e2b0c6438ae318ba300473c931b1dce3f1c7418e41154246fc8e48b7b211a37149b08065155a36948ae8c31087e4a7c62a8aa315c62ffc6008ffb18f632ac99b8cab18f6343c5bd843f253e2b0c5718b87162e36546e690a31772465456490831596180427e8f130e622a4c00a90411ad2388c9b192b71ca2407c76f879d26494d8e9348c54a66f3c3412c8627266e38c49b1862d1fd6271493593251dbe39449344e799aaa14343b6935124ba3e6c7868731162e37648258d310d5227f460b8edf1cf202544e58b011a2245cc49b814f206240d49b88eef21b631cc2ca81b1228d3f166a8915d1c8229647708fc5159e30f47e051bf9dce) (ReplayFast.packedGroup 6 0x1cc400a903b209231a41438cc7251a43ac6d051f7a4b247dc61b912f23ea4b346ed92ff24e649ba97fcbcb25fe0b6c84d901ca3eb49648fa8e64a25f30dc92c912f23f6376c995919ca4b32f1c8e58b5f16ba49648e58bc7253a4ae49385259a4b221848b28ee9178e2dec6f08ee9178e07746b892129bc31a447cf5165a25e45946ed8bcb149249c4809872ca4b33ba492c8bc69dd31b145e34bcb97963ba25e3cbc71bc2376c91d8f049dd33ba48e6923a978f2f2c5e392c29bc337848e3906f1a92472c93c8cf1243a2f34779872d072235c461a8935260649e490e8ef31ae224d41c88c35001e41e46d990750e5a06248e58cf1179a2fc44248e971982406424584a1174247ca981cbf110923a5c80c84a126062e7c7d64d49a3ea39925d0cfad17522e841324e739bb639ca61acbcd0a4a10b48cc4e73a59a399293fd27f21ed45968fb8c3722ca47ea8d3cb7b234d47560c48b7b0d2248aa921cc3723ee4bfc80e90a1214a09749214dd1946e305a946cb79239633c4430928d2259472e8e58dd123aa48747398dcd179a30d46a4933b1c1e055476891f524be3c0462b921f247e36147738ddb16323f1c6f0906f24f2083c7328ced0bee432c6588ca31b5a187c5d98b3b167e471c89188310dc63a3a5d9c61f19da307c95d86b31d1f3a3c54790ba9d1f339c7474bb589423f7a768ced11a6a47545e58de120de49e47248dd123aa48745da8bb3178e372c6108c571cca24e441891ec9da33b446ed52b197e233047bc8151256137468ea921d170e39cc6e68c3717962f1c6e8925f1e02361455f828516324ab46ed911322da3784837927918ce39946768ee71f8e083c2fb922f1a924cec3ab8155176e3c8c91c8c97122e36bc7248c2122ae21248cf52ad9ba24ab293cd21d170e47dc61b90a522da3f0c93c901ca0df48745c391f7186e42948b68fc3084636125dbd1f715ce470c5678ad1046547b68f68ef29d1f35146348e8e9bc348745c391f7186e42948b68fc31bc13a3e42c8e8e9bc31dc46c252c39c92372a747cf7519a23a3c61551d58d8a47548fa92c323aa47d46f08bcd176e2ecc83792ad1bb639bc6178c3b1b021cc48cc89cf24924a22837cb7b23aa47d46f08bcb178e3144549801520de381c5e58bc7250a3b446ed8e6f1c923082703ce071cde376c91d922e9c0f30bc9568ddb225e331c939924921f6381c16b8f9d18394b0e96692ad1bb54b3661b90a5259a4072956d23b245d30be5e58bc71c9230827cecf9d055637a47da522597e24892944cde117962f1c5bd8bf118764a1400a81dd20de37a4944524999ea0c5c9248c2f002a4ab489751d5a3aa378492c51d5a3aa39928fecdd710021dec8fe52599f3a35c49098c3a9f3b2d7c5ae81dd18a23e745bc86911fa5484e6f48bb116be2f345ae873115263b2c9098c6f217e335c0c485331fa230145bc8bef215e065c80a521396be2f345ae92b902ee02648cc9048a49331447ce8b790d2244ba6f0cde11e022f2c5e38e491b9539be8fb8e6f186d30b667e8bef1b6937866f08bcb178e473a6e8cbcb178e473a747cd1121c537866f08e8f1ba2384c1a08c57184e316c6168ee71f8e083c2fb8e571bb649249098b171cca2dec92c8dc7253a44ba924ce1318b630b47738fc7041e17dc72b8ddb186e49248b6926f2585459674d9164a64f384c9934ee998c23ba28fdce9b23f537f670986bb1bfa46c48484c659c263192610cc211dd12e667098b989fa3384c7e850499c26412284dce9b213530167098c049fbb384c7ee4fe19c263f827efce131fbd413e709904ea033384c80c4fd39c263f4a809ce1320253b6e7098edaa14331548504e119bbe3842633ce1318593f9670985349ba32f347078bcb21263742909d2131a6a3f92909ce13088a376c0738155186e432c9098ca918ce399458a92c722d93f966ed91f7186e355c5bd8bf119820c346b68e671f3e371c3488e6505b638628e1cac323852c566ed8c371aae2b3458a8e18a60332a458b90caa49330dc6ab8ddb159a38646b792c2962b2dec92c4e8fa3ee30dc5e68d3f1d1e48bc6a48e0f14562c5457f924917962f1c8e752499cca487c65a8ca9162e3b9c8638fc715e2083c2fb8e571bb64444573825d25564a3c96151d597962f1c7248dca962b39cc7688e049cdf097416d9110a29b09748884e8f9d1e2f3499d92c11c1d3a3e5e58e8ea48b38449228dde9aff32c46bf52c1a58205dc04c914c9f271c8461381551afe307c619cb3b167e448a6f0d1f51bc14b368fb8c37247b27144719110a5ff30dc8fb816d011e04048ce92fe9bc347dc61b8bcd1e022bfc8e58d49243e383c7738fc7041e17dc72b8ddb214a40746578de1170e45b45908ae7138a4aac73292c116f648f476586911f3d48f60078189217d378672b8ddb186e355c8978e1923ee238c73292b9020249bc8e34f019e0230dc6ab8e731c0a378491e92cd225d4cae74d91f7265630da709ce13239630ca5b2c97d20293a3e8498dd0a0b72c7455d8757223e2a247964fc98cca42a28ddcd0723754b766798cff25b939ee5f88e7a98673fec7098c32a3bf32cc4a991de9cbb33b472e4b2784f64302591ccff17da36d2987c8130c623b1289ccc431aa1466e3b8919a95a7341c569505998f63f8a6b1c601101a3d8c6b18f12982f33c485953519daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37d66838ccf176237d4007872d1c6e35a46708f7d17062f545eb8da71b512ebe3008ccb101a2eba942ce411b29381e7a78c0d1f0149267659288a3cb31a48f252898eda20345bc8f9a9b0333cc8d04c2f99de4692989d00d1ad24c4a737c3771981455e14884731f654bf666391c0a1132d7c844511d96be44728e0cb5f23813c265af8f089ff74bf47fd4da396be368a99ecb5f2679373e5af8dce9b1b2d7c6c64e8396be3a0a815cb5f205540ce5af90329d172d7c745523596be48d2585cb5f161547465af91d0a36f2d7c8db51af96be46ba8d1cb5f2345427684e8ffaa0ab2d7c82a507196be41c26e0cb5f1b8142468488ffa9bf32d7c6fc4fd996be3f6274ecb5f1d39405e5af9016a0f72d7c83d507396be41ca7e7cb5f1f9d372e6e58ffa997f2d7c65f501196be4042720cb5f1c8137165af8dc4976f33248dd8081121a3df2917ce6718dd319e5fb90fea227062485f52ad9b2a37346de51ed999603ec5d74c21a1fa3382747cd2d14d23e0417b8c52976713a40b48cf526193b9e4768f3a9b0b22dc629523f9aae4724406921f9aae406c9aa91c8a44f331c9139066a2eb253c8ba511b99ce446a62bcb7b2359358612c82911b0e35848864f018a2636c292fc9b52151440e5fb86652205460e0a88bf105563c528d3c7d11f79446e1b3835f0a1a2dec3b6911b234d47961af8e4f19a24792768cc271da1446e88d873119a2460a768cca921954bce28692f2a67737345cfce7322c12e863628b66a0eb333c83a4fc997ea33fc7e450758e5a36a4981cb7f1706338261ac15116cd48765af91b70e5a3bca8a1cb8719da331c95e9142a4f32fd46838c5ea2cb2d7c8b24d499aae4bea837c42320754b0e0ce8e74a4770a4473a4f059722484e6218c309bc31b145bd9150a2cb2e2c5c49054a5732d7c5c88b8f20a94a762c78e5c9f57309c980532b96be3f1c52c8add07fa37c49ab8e1520f2494482d8deb2656144c625933d16be29646f88df90bee164c63d8757047a447c8f08a891b5e36b479283671f554cae2c98a590eae447c68d8a8924963c9469684d71cbe049c29d8f649f57342426b8fab1395467663f825d1c3947ee9018e9e95bb46d456e4e0f9c1e3fea8dacffb178a316c8da4e65a1424aac84790f89bf72d7c5a18e5715ba37ea939d0a31b7a355c80d93472391456670290a31aae2f1c97d8bb8a217429480e901b221632e48ac526f9892407497d52ff959e2b5481d4dfb9bf617da966c721212547d65af933ca25f2d7c8db86011f794a5e7b8929722a1452e8a58ffaa39f473c7fd4c3796be37e2875d20123914a365c78b891bbb377490050af96be21245f88bfb12ba128487a8db320f633045ec90ae96832a8c5508b4105b609747f44bc79c0a2f1c8518b91171e355c6c8503ba2224bec6228e191ce72e445c78d909e5f1fdc5448f2e9ca738145dc4ff9967e2ce45fd8d4ea31729648888cb925f6462a87cd0f91ff147ce72b830d0b9a36e46a98dcd1c0a3ba68de8daca4332d7c66391a3243244b28e6cabb23914c5680e91c8a3ef428c80d4b5d90c248925e5ce231bc6134c7af4d6f94b232e497d9160a48733d4679901b1c0a428a613c155184e424a65ccb91171e32e2850cc2721273fec707cbc5236b425c8da8e749a4332c404b8ebc96ef363c6d84be9811e387271dc6011c7535e65f781771981402e8058d7917d220aa9adc90d05924d6a632cffb17922f0c6e58c6518b6425a929cbc908e640645f781771f65466e531830320f93bf659890289acb2b846b2511b8eda446a785c27b1e1536fe6878c7d1b7d3b2612c8ec89a73342c69c8efc99bb1db466e519186c6464292ac27b19e649528aacb1d0b3a455255ecabd23353b966788ee49e0f3c1c9295101966e4402693cb8516be349a87ecb8321f92fa65f48b771a4139d673a8e0f2125425e707860a9bff425c6ff4e13939a3b8a8cfc363233d38ce6898e32985b1dec6164b238a962c8a626c3c918992ebe5bc8baea2d72fdc8b54def80de37ba636cd0b18d94896362922495a7333c5695355998e4d528c6cb7d231945ee55f917aa67f2de499f51e599ce479292ec4bf24b932267098c889cef07f473b523796f648da925c5932495385e68f8e16a33732048cd505b8c0a416a705c3411c15362e3a98d8aa5834b04390511f9576447a954c77b2551442e850910aa2e72c5c8b950a1a1422a9a8adce7f22b54bee73f92faa4b31dc47f750e9a08a413c67e90e8a42f485c7b95201a402355a5e6cb81170630aa8b7ccc7083e45ba56ecedb15ba31925e2cffb178a2f248e751cb978e2ee472b8e04978f2b3472b8e051d252e9e1fe8e9ea45b34e49164b5996be33c45b9880d1a9a1cc400a8dc118d2449a73ace751ff72d7c7fd509b951e31c47a750a1a03a2b3c56a90a1170e426a8decce523792d7e5af8b5919f22e9c5e391cb179a49644308c3b0e6237648cc86910556019404a525996b233dc92c8bc7248635bc5e54b5f96b233dc5e391cb16be2d748fb901310c24c525acd259178e2d645c391cd16b22e1c5f88ee9178e2dec8e58d0b199a2d7c678886118763ac454981dd1af2403c80a8de9050e1a446b791f3051643f47db8c0b21a6332463684111ca547369218d6f17972f2c8e68e7296b33ba45e38b7b23962d7c5ae8b5923ee33c44308c3b1d62) (ReplayFast.packedGroup 6 0x3972853ce9f1a0233245db87371c6e1cd47a78f811c0e406467c8c0b18420bdc9894bb79a02495467a8bc52342473c5fa91bb01022edc85387350ce6381c8274c5f957e1fd482e4be3978a1cdc71b8db90e6a11c47a78f811c0e3da45f19019239e302462f4c55a5de296492a8cf5254a3f1c6fd8ddb214a3f0c56e83fd21422f146ab920122da428c62a92b91b9a0e740e38ee5227238746808cfd19fe3a7c7ef91cf157a16cc6df91c69c3b2b741fe8df121422f147a78e0726863f7c99e826908463872977d2a525fa495467a92ef254a4bf492a8cf51f8e2b741fe8d1d1d3e33248598e3710ea3d82977d1c725de331460b4e1d9c3a3fea98bd0a105822cd459880110f7a3eea977ccf5259a2cfc59d8cdf19fa33fc7b08d47239e0d746a590810b6636fe1738ec4998b2f1439b8e370e6a3d3c7038269203149564c28a71239d4bf656e83fd1be2428451b8e3fa49e37aa68ed0a105822cd4598801109ce3eea952caad1b4a3904726915d18624a946e2913d190e428465a92ab195635546508dc30da232a47868193129e347471f8c63073a38dc7448875242e3dcc1af92fca54b3904726913d190e34745568da522ba30c46ca8dcd21424a949a18e3f264231bc6e1800f151e38dc6348c6324323c345dc8ca325f14a967208d951b9a428c726913d214208f480d92a515c649547208d951b9a4a945668bb92146406c726913d190e34745568da522ba30c48508155047a2f146628d951b9a2b346d58bb8998b3c3465792ab1d7a2c245878d2d198a432c82c8d111a6a346c7168dc321d23fec0808dbf14d23e8c68692ef1a8a31c498b92cd15ba2cfc59d811b05ee352c6ff8d470116378a98bd3171f014bbe5478c6f1d4a18447f05255a3923b848f093571b86495478652f996424aaa990c6d104f64c8495e5343a59a2cfc59d86810c2247c298bccd31f1943a65e286e318de2a3c1c88c711d8a3d3c08d881305ee43a2716d0a10d8e08f459b8b331c594a967208d951b9a428c80d8aad1b4a39348ae8c31227a321c8508e931b7a2c849558caf1e1a44547208e4d1b2a373489e927321414d2e3b68cc716f231bc0078a8f1d9631a49a58f9a9a3b428464e8cef255632d46e24e3f95862b741fe90a10d6604fc71f8fe29e0739046ca8dcd21462ab46d28e8322ba30c456e83fd214226b432d875716662cd463d8c8318fe35545dc8dbd19ea3c0c67a8b3f16764b34850865b15ba2ccc59a8cd31a0233f467f8d47239e352c53181b30b663b146968055062e37fc7fd849f1a56380c68e8d0d03aa41f46e182950dee4a02781cf511e9e200c69683170d6604fc6ff8ffb1d3e127c7188d2b1c0611141268aed15ea3b3c7a28f2504fe34bc90f513f967e2cec9668dfb1bb62b741fe8fc7227e340467e8cff1d3e351c8e78c7d1a96442c2d98f031d8944fe7e38dfb1bb62b741fe90a10cb62ccc59a8f511e9e200c6968c531e06442c63e8c791d3e462c3a188b71ff6127c7014f039a5a3f1c56e83fd1be242841608b35062e1acc09f8ffb1bd63a7c4cf84e71e054b1e67f91cea65f305459f8b3b259a109430382ab1a96351c67e90f5215a11cc8e74c158a96114c8e74da997ea1cc454981dd1bd23ad4827895d1b513c2e1ed8367087e187c6718e991de63c2c007872d151e30546d990791a8a494c7389281202e334c5f6932e962b02640bb91f09bbf33a408d8f5098ab2e445c78dc0983b2e445c78cbea5bb2dd45b89014a36314cc85f4bd7912e3302706cb5516ae3f426d4cd03094243fa6faca9f2146355c6b7513994b22e445c791389c3718c438791cea16f2d5c5aa912d17362ee42868b6b1c0a404c39b90b6a6d732840fe936aa44f2df43f7922698c3318484891331db60ff46f88b8714b23a4c8518abb047a1d5c91491531f3a1fbc70d901b18f6447c2c9925123c238fc5448f251bd6372c9258af51b8a39046968fa31e1a370c64e827b1be9386e3f78b7d1be237e487d90ed03063a6c7e38e9f043e48646788ced1d563c32630d1331db60ff452c90a3170e3a4c55d922922a63e7463089bf1c7e3a7c88f8fc71d36406a630cb8714b23a4c3fa875712ee3c9457d8b7d245244cc76d90a3135a318469f8f2f1e96447c696901b1c3633b487d90ed0306486270dc3fd1be237e470d4c6194b22aec8998edb170e3a4c3fa8757245225dc7928afb18c229648a983fd135a2fdc20f8da91fc6346c7978e3f0fee34fc6828ccb1e8a38346968bd698c32bd45be83fd1be237e485189ad18c246c45be8a5922663b6c1fe8df11bf2428c696886d25ba31ec60e52dd9be229647f1924f1a3638fc6f58dcb1b8a39045fa8d071e1a4b347be8ceb25ba13348ff8e67234946c6797911f183931865be8df11bf2428c11e8ee3203647747558f0d0c4e419c87d87369d3737147208c891e193e766428ccb1c7e3f8a60ed01b23ba386e6e28eab1f8e37ac786862719e2253c70d4bd782463df26d4c41f16fa0ff46f88a592146321463d901b1b52107c1fe8df10c4e33c44a78c89188e371439b8e371f8e37ac43a8e9f262234145eb8f4a9b53312c99e8ced21f643b40c1872d243231bc6968d3f1e952f5e69f8c66a4f3020493c4bd59be23f1c6f58e9f144a385a5c1cceb234a35748d04d79812e3cea5f7cd0517de05443398d791b6643d2670d0ab1245)) (q (ReplayFast.packedGroup 6 0x314a874cce91cb94c8e6fd8ddb25fe42947e18d5120762b5c7838df51b9a2b741fe8df11bf217dc853910b183a36b46749323195632bc99e9159268649548f453239bf6376c97f90a51f86354481d8ad71e0e429c88581b7214208f47d14c1da14208f4652900325c135468538dfb1bb6442c97f90a51f862b741fe8df11bf217dc8508a2b047a2c845688f071bea37346a88dfb1bb64bfc8528fc315a23c1c6fa8dcd17d2471c853910b254a3f1c56e83fd1be237e42fb90a105822cd45988cef183a33bc6fd8ddb25fe42947e18ad11e0e37d46e690a722162b741fe8df11bf217dc6969323194a39746d653239a5a4d0c6778dfb1bb64bfc8528fc315a23c1c6fa8dcd16422fa48e390a722162b741fe8df11bf217dc85086c7166e2ccc9558aff178e49549918d2d19de37d46e68add07fa37c46fc85f7071e43a46d653239cba36b47758f5b1a2e34448608d5d2355307660e90a1047a32941c78f88983b36b472e87431d3e1ef479f4d519c164cf465589c525563abc5838d2d219e34fc6a8925519e635d48de4d51a5c236b28f4c27b23d1364e6fd8ddb214a3f0c89c90ea97d3429c6fd8ddb221642845f48add07fa4a947e390a71bf6376c8858d9302123a7c6f889cd1bd602dc6a892ff214a3f0c56b8f07036e37d460e8cef19e6382a60ecdcd15c6340456e83fd1be2428411e8c1d17c62b741fe8df11bf217dc850823d26863d3c39a80072346399c93891cb195e3e8a60ed33d19563e8a5f4cbe9231542ee1c78f5a9b27429c6fd8ddb22164bfc8528fc3214208f46c990a71bf6376c8858be92141364e81d8ad702023c1c0db8ee29aeb38dc6dc8d749aa3429c6fd8ddb22164bfc8508d4117d2462a6a0cd2d1bf6376c8528fc3214208f456b81011e0e06dc77150a7a54a3f1c6fd8ddb214a3f0c56e83fd1be2428432d82c116662cd459890a71a5a015418b86b3027e314c7fd8deb1d3e3cfc7358311072a29648c592ff1c3b2b5c24f8f070756380a986ccc70eda3d8297ed2892391429e85392fd25f6296467a92a515ba0ff46f890a11c7e470c6f5912d17c60d74840818310ea4a9485392fd25f6296471f8cc719ea3f1c56e83fd261a3fec68e8e9f1a0226fc8dd93131c3a3e02569cad3239d4bf68538ae117122e2c6fd8ddb214a3f0c56e83fd1be242843ab8d57223a44448518ad525fa29646a08d5120221cdc6c98b89171641c45478cf5268631ba6c9cda31c1649547728c4304222afc2538b1d1f2135d639a8c54a5fb355c85190a7198e33d49528dfb25fa355c85190a71a26382c9a192a515ba0ff46f890a1238637ac9528fc715ba0ff46ba8ffb1a3a3a7c6808d92a5fb381492a92fd1ec221d471b9163234547d63689180a14f33d456e83fd1be237e42fb8dfb1bb6428485391f51aae48048b690a3164237347028e0b15fe4d0c9558ca31b5a216430f90bb001e4c8c60e51f5a14e4a947e38add07fa47d465c8ef31c162ee48e693171d3d382e6fd8add07fa37c46e68e051c164cf28e6d1f5254a33d48e68add07fa37c46648cc51bd632e492790a0957b34041ae908103062f147a78f811c0e0bdc80c8c0b26253316680835d2102060c5e28be31e9e3e0470390191812302c92f93131c3b131c8e74be38e1e18c48e751cd9ce6143465c8fc715ba0ff46f891cd21413bce739850d197233d49528fc715ba0ff46f890a11de62a3c63491cd97363dd40b48cc91bd63a7c1ca8ef5239a3f8a71fcadd07fa37c485081691c7d47d68538cf515ba0ff46f88df90bee45848e58dcd1c1647d45f18b5516ae404c3968f6897c7429c56e83fd1be237e42fb91cb15fe45846e68dfb1bb642843ab8be323922c6455f8e1d268633d413d90c104f64d0c5478e671a8a31c462a8bdf198938766d68ca325562c8481d8eff20063e427b4d34318dd4d4657f90a125562c3c5848a5915ba0ff46f881550eae432c7f18aef1a6a346c69281f326a1382e57f90a1196a32a49555003a1421b1c59b8b3315da400a77fd0a10d8e2cdc5998af915ea3baa5f1d34319ea4a9456e83fd1be237e42fb8bc518de2a3c7338d4518d231c45f18aff1cfe2a9c6fd8ddb214a3f0c56e83fd1be242843638b371666328c9558b2120763bfc68b8af71c163d6c6f588a523863c1a77fcca31cfe2a9c6fd8ddb214a3f0c56e83fd1be242843638b3716663bfc77588a51a1a3c1c5cd91c3068237aa5f1cdad18aa331467e8bdf12da3f7a662ca8f18e24d0c5d88c3f239e38ae5e890749cbb4d0c5d8827b21822a3c7338d4518e231545ef8c3f239e2fd483a4bdf99a633fc3aa91cf17be306a62acbc51e9e3b1467e811b1fbd4bbe4bf8d1b1cd5429e92a8ccd19ea4a947e38add07fa2f1485392ef18aa35bc6e6925519ea4a946fd8ddb15ba0ff46f890a105821d5c59a8b311cba4bbc62a8d6f1b9a32e492a8cf5254a37ec6ed8add07fa37c485082c124c21ef4715899f1bd628dc6e88e3710ea1cd47b08cdf198a3d3c7fd934326664cf272ed18b1cba495467a92a51f8e2b741fe8df121420b0459a8b3109ce3cfc715859b12fe346c6f58c53146e37446dc8be308e233fc7b484d3239d39768e38e5d24aa2cfc59d92cd19fa33fc6a391cf1a9616cc1738ec50e6a38dc6c04e5d998a3b948e48abf1cba49546e84e5d9bd6267c1428fbb15de34bc58e91f51092) (q (ReplayFast.packedGroup 6 0x2b046c290a1178a003c3968a8f072231546698c711aa23d446ef8ffb1026413c04791cf17e6475c7f7530f82a62b9617b8ae49f1b2b741fe8df12142382c8518dbd20362c848bb92ab267a32bc6254d85a6762b8c8e68a59190e428464e8cef19e64aac7058b211b794cee8e68a59214e4cec6c28ce919e63e326c2d33b182a473452c8c87254a2b741fe8df12142055411e8d85261e45dc99e8da31b9a3a4c8b18c4b1d1e32bc70a92ab1d7a2c245878d2d20b24d4468d9205239237ac27e8ed4a61f361499d8c15239a429c80d90a322c6382a6c2cd85261e47349528fc715ba0ff439b8e3722ce3fec60d92d11d3d3a3e99d8add07fa37c499e8dcd1d26429c6fc8eab1aaa4a947e391cd1b0a459c7fd8c1b1d3e340439a8c1514b2428411e8f8d18963a3c6578ebc9837347452c5167978a0b9c1348fdc9b0b4cec60a930f19ee473452c90a7254a3f1c56e83fd21420b0459a8b311b0a3e346669167214e473452c933b1b0a3e3460a92a51f8e2b741fe8df1259a2cfc59d8d0119fa33fc74f8d47239e352c4428c1b0b66473452c92a515ba0ff46f88e371b721cd47628d2d24ee37ac1818fda9837306c7538deaa2cf458c39b8e3718421cd46658f4f1d3e459c8fbcd2d1cd53f6e0d98fda9f1b321c56e83fd1be237e470590a31d26406c8bb8eab1c5a370a60dd1cd233629626c2d33b182a473452c90a7254a3f1c56e92cd167e2cec6c28e3719a6306c17b88130236314c8e78d4b1a8e2fcc8568d1b1f8e2b741fe8df121420b0459a8b31237a466c7058deb214626d480d8e9f111639aa60dcc151b0a334c9878bc51ea215d46388c1b267630546c28cd31ea2001c8298575261e473452c90a7254a3f1c56e83fd1be23e348fb8e371a5a332c56e91bd06ce1bdc7058f8b2146244c80d8c53262629a407d91c6a3ef47dc2e9919b1bd547de6658e372142196c56e8b33166a46f41b386f71c163e2c7498d0d1226314c9898e0301f6127c7fd4f8da67630546c28cd31c6e47349528f8d1a5a30547a88575201a349c56e83fd254a3f1c74f81c71c12001c82991cd214e47dc56e819316d62dbc7058f6b2146314c445901aa3ef1bdc56e8f8b16c6244c85a8c531c16222c8fb4f8d95ba0ff47e38e9f14b242841608b351662459c7354c1b9fc2107c633519ba49e4282669d1cd254a3f1c56e83fd259a2cfc59d8cd31a0233f467f8e9f1a8e473c6a5881300e6466c6968ec5000e414c60d8f8d18322db483e519b94b22b741fe8df124ee37ac0d9919a9b0b47345e282951b0a334c67e8cff1fba473c08d80730dee306a6c2c735182a4c3c9528fc715ba0ff485082c1178a2cd45988f4f1ea2377c69688131fba473c5f990f51a5e022c79fcf3f1d3d4cee8e6934326762fa471b800f24e14cee6fd933b261e473452c8c87214e4a9456e83fd1be242840aa823d1b0a4c3c9a18cef239a296464392a51f8e2b741fe8df11bf217dc85081551efa3da48e68a59254a2b741fe8df121422bcc8e18dea9ed3473452c92a515ba0ff46f890a11ed22f8c8e18dea9efb36b465192ab16122c3c8658fe31a6a346c2b791531bd63a7c68085d3199626fc7be4d859b9a428c7498d57203632bc75e92ab1a5a2c2458790cb1fc634d468d92051bd636147658e1526a23b548e484e116f2359a6c2d34319de2f1400787351e9e33f46178fdca677381474990a71bf63814851901b18964d0c67791cd14b22b741fe8df11bf217dc7168dad1b5e2c9c1b38a8f1a8a4cec6968d511ff604049528fc715ba0ff46f88df90bee428411e8ee31c3e361299dd1cd14b24a9456e83fd1be242849918be324a237aa991d34319de31545934e2d994a38b26b3c80d1f353df67a78d671ef92f1e58c897722e12bce8e68a59254a2b741fe90a10ba645a27b4d34319de31547b4530fa39a29646438aa315422d5c5aa90a7254a2b741fe8df11bf217dc6fd8ddb2142055411e8b4322be45847068fd322ee373471b9081267a4d0c5f48e05195e4aac5848b0f164241647f292051c5a3af46f58dad1a5a4c3a5f4ccef24aa369a8e6cef3214e43a48e68be9190e2b741fe8df11bf217dc6fd90a122ee2bcc5908ae1255632bc5e39323267a368c99d4af397d2321c8bb8af319d24a9456e83fd1be242849288deb17c645249a18c55164d47365f48c8715ba0ff46f88df90bee37ec6ed90a11b9a36b465292ab164238b481d4ef3a146355c5cfd2fb173d43a66fd8ddb214a407497d8e7322bd4b1e3398c66a61f2f8c6748f4f261e4b1a62acce9151e399c6388c54a2ef428465a8cab2555452656e83fd1be237e47558da325f64522579cbe9254a3f1c6fd8ddb15ba0ff46f890a1058208f459a8b311a5a35447fd8c1d15e62fa46a88ffb183a34b49528fc715ba0ff46f88df90bee37ec6ed90a1047a49dc74f895f18a63b8c7a488b7195e40ec5e39255264645dc8de933d0e6e37346a94af39bd6174c3738e9f18a63cfc188903b116e3b8a991d25519d24d0c8f44c1d9bf6376c0478101207549de85082c1166a2cc493b4d519a5a4a947e38add07fa37c485082c1166a2cc43a184e91d3e49dc6f54be99bf6376c97f90a7254a3f1c8528fc315ba0ff46f88df90bee428432d8b33166a442c5f491c71aa240ec56b8f07036e37d46e68c1d1b5a4c8c4718af3267a43a469688711c06) (ReplayFast.packedGroup 6 0x40627c0cedd186138767bf8d4119d2429c6428bc51a0238747a78e071f020b244868fdd05ee38946058f7a9cbb39746a08ce9214e3214368931324aa253c0c98f731c7242d2989d0a714b2320c72e86d11a8233a46488c8515ba0ff4850815526263f1c74f930d26422c648658d35157a3dd2990ca5918fe2abc6488dfb15ba0ff46f890a114561d5c7028c4b1b7a4d3c990933ca61b429c52c931318fe39746a08ce91bf64c3456e83fd214e29646418fc71d3e340463f8f7f1cba35046749249214e39743688d4119d232148508155260234d455e8f74a49349249a18c151e9d4c3670290a31772355c98691c8a4932b741fe8df1267a368c6e691c917724c36986924910e94c4e8538a5918fe39746a08ce91c823a0c6ca8dcd17724c4c8538a5918fe39046ca8dcd1b7a2abc72e8d4119d232448508a2b0eae4d3c9908dc4a627472498688751d964a227bfce5d1a8233a48538c85000e37947ba87351c6e397456e83fd1be237e42fb8dfb0da230547bf8e5d0da2429c9899285235e2c5c9919148a35f001c8538add07fa4c4c72e86d11e123f1c74f8c83235e011462992851bf6376c81d8d0d210224d46a08c912142196c0aa8b33166a3b047008d31093e021c8e38e5f0ea621bc7bb4f7fa37a4562989d0a7190a35040038de51cba33a42ba8d01262601147ba53139ad240349898e250a0e3dfa991c0071cce33a49a18b269cbb397499190a714b22b6c64291a316fa26fc8764e5da646429c5638dfb1bb642947e1910b18f2462c56b8f071bea37346ca81b715c629646ff8fc715b635046748c9115ba0ff46f88df90bee428432d8a2b02aa2f145998b351cba3aac4718d2b1c261cd400385751c6e41e48dd9053237a473c8ac920910261c1c58b8ec11a7e313c7618e011a2e314c5e6916b202640645ba8b73036619f2709d32314b237ec6ed910b214e2b1c8528fc318f2462c56b8f0715ba0ff46f88df91bea37346ca8ce91a8239747558d2b15b638746fd8ddb2646442c8538c7923162b741fe8df11bf22b1c8528fc315ae3c1c6fa8dcd1b2a33a452c8d411cba3aac47181b71bfe2b6c6808c85214208f4164890d1c2624346808d4119d2429c6429167227630fc8e74e139ff6384c6f58be3059a2b947c04d2b95ba0ff46f88df90bee37ec85081551a6a495498091589c3b34046a08ce91f0246ec71ac813239d4c8e8538adb1bf6376c8528aaf18f631fc6aa901d21d2312489b8d011a82429c6488c8515ba0ff46f88df9214228ac3ab93231d564d3c8e4880d137e2de49688f831526133471a8f9ea5434a8463753239a8230549914dff9c8239346aa8c7b22792b6e56e83fd15b535068538add07fa35049428adb062e3fec02a8d411a5a429c5638dfb1bb642947e18add07fa428432d8b33166a37fc6298e9f190638748c54dff862e3fec35980551a8234b48538c9115ba0ff4850865b14561d5c5998b351f8e38c45568da51c8239346ca913d22ba37345578c83186236f45dc8dff093e47347018d2b15da0934767933b19d234f4966827b233d4cee6e290c5269e2c5c8e491e718952b6e56d8c7b18fa296474f8fc71e112b6e6fd8ddb15ba0ff48858d5519062b6a942cac71bf6376c8528fc315ba0ff45688c7f19023c1c74f8df51f8e4a146e64adb95b639026a0cd2d214e32446fd8ddb214a2b741fe8df12142196c5998b35027e1d0c2e9895f1ff6350452c8aaf18f631fc6aa901b203a44dc72090a31f8e37ac6e68c53239a127c7018d2b15da093472f933b267a33a469e92cd04f6467a6a0c7431ff604fc8538ac71bf6376c8748c7b18f2350481d533b9bf642845158757178a43149a78b172392363470251cda142196c5998b3515ee2bf470150a7a14e473452c8c8726762b8c5f48d5106be2fcc8bb8e3722ce3fec1ce8e890e6e473499d90a714b2321c5718be91aa20f6c7c6819324aa36149528fc715ba0ff485082c1178a2cd45988f8b185624ec2048c0d05ee204c668901918a6473c6058c09262642a49778e9e97e745dc1ce8e890e6e473499d90a714b2321c5718be91aa20f6c7c6819324aa36149528fc715ba0ff485082c1178a2cd45988bf3239a429c52c8c8726762b8c5f4835f1aa12fce6ba8d2d1f1608ec409811b239e40645f990ff1e7e42a28bbd1cd1f1a49548b14d5195ba0ff46f88df90bee37ec6ed90a11aa22b741fe8df11bf242848bb933d1d5637346e18dbd194a4be26a8cd55203644dc75590a3164237349558ca11b592fa67c68d85239a4d0c5f48e37001e31ba7c6cd8526762b8c5c391cd14b2321c5518aa1214e4a947e38dfb1bb6429456e83fd1be242840aa8b431f1a4d0c6a88e0518aa31247f68caf19362c248658d352336454c0c48deb1d3e430468085d3213531566fd8d511c0a373485391cd14b2321c99d8ae31f1a4d0c6c28add07fa37c46fc85f721422c849558ca31b5a30545938d85254a3f1c56e83fd21420b045e28b351662003c3968a8f072231546698c711a5a3d446ef8813209e473c5f990ff215a3cfe697807f1e7d354685391cd14b2321c99d8ae31f1a4d0c6c292a51f8e2b741fe8df11bf217dc85090a31b7a406c5908ac1255632bc6528c4b1b5a0f6c30f8b270e5a2a3c6a8900d1ad235145f18bdf1bd63f8c1b392811a360e547c58cd1261e3a7a6a8d1cd14b2)))) (q (q (ReplayFast.packedGroup 6 0x34d43d08e01198237ac629830d106201146f28f7495d7462c57592cd1c0e30cc25a91c71a7e296497d8aa722b632b4850875719e2385c8548ac517e221245588cc11f220c346c98db91dc92bae7028e0b21c22bac64092851a6a1e8410f8deb144a3ed42e689231b6635a42f08e2315ba0ff46f88deb1f8e428491982cd1bce3ebc6f1879b1ebd3ec66fd90a102aa34d470b90e11c093ed66608fb517da3ec2854ce171a262b741fe8df11bf217dc85086c7166e2ccc5f8884919820c348f98db91eb63444858510ba65e35bc553915b259a381c6198cad1bf6376c8508a2b02aa08f488590a9259a37ec6ed910b1ade373489e8aa722b639fc7038c33195a32d48508a2b191e373470b8d13259a37ec6ed910b1f8e29647038c33195a32d456e83fd1be24284515823d17e21b145b392ab160e2c145f892cd1c0e30cc6568add07fa37c46fc85f7214228ac3638b37166642d47df8d3f23d92c168c589c524c23abc8678e9f1a5a10ac69f8deb19821b5c16689231c463d9a647d1c9163a181486784b5238e2afc6478849160a2c0c5b38e64a15338147058b1718f24384864918b156a42d4853c8e305063b8a7d8c473239d47b68f98cc096cf385c6898dfb1bb6442c52c8add07fa37c46fc85f721421b1c59b8b3318f22b6c8c58fbf1b5a47cc8de8b671b7249e48e7532fa59a381c6198cad196a37ec8508bc5190e4aac63d8c8318fe4cbc58b8b1d239247b43628bf11c0e2b741fe8df11bf217dc6fd8fb1214e2b8c56e83fd1be237e42fb8b591e1a472c720880d26aa3f1c4df8e9e9f63456478488611f8e3a7c70b8ee50e6e38dc6dc8d7b06260c3400a8b671e2a33046a691cf05563ec468190a8a3db406c87490a31b1a3812854c0812151385e1488377239d2d6663191e71c6e3832853cdfb1bb640ec6de8c571c094cbe9978cb5259a381c6198cad2142321c9558c7f190631ec5578aa71bf6376c8528add07fa28ac3ab90a71b9a36547208fc71d3e2d6470b8add07fa32d49668e07186632b48508c872556320c8538dcd1b2a39047e38e9f18fe31ec5578c851bf6376c8528a2b0eae47b49668e07186632b4850839f16662cc46788c631c6e3c0c696821f1e7612d47fd51eda26e312485a934f096a47248e3880d23d92d6665a92cd1c0e30cc65690a1190e4aac63f8c7b155e32146fd8ddb14561d5c81d90e9216a4d3c25a91c9238e218410f8b5916f631b270bc94f231e4d3c89b4f0390ea3d82997ccb5259a381c6198cad2142321c9558c7f18f62abc56e83fd1be237ec6ed8a2b02aa1d5c8538dcd1c0a365486592391c8234d46f5932f15ba0ff465a92cd1c0e30cc65690a1190e4aac64190a71b9a36547208fc71d3e37c40aa8dfb1c0a48e46f590cb1a6a31fc63d8aaf1bb628ac3ab8f03259a381c6198cad2142055465a8c872556432c69a8c7f18f637ec6ed8483101a180470b8155219634d451590b51a7e34e270bd137124e385c8e7830308e63d8c6b180d3175a4d4a781d1c9269e44dc0b489271e0634945128f2d0a2e3fea781ce17239e0c0c7b180d31bd22d9a997d03b21d242d49a78d3f23920d0491250a7996a4b347038c33195a428464392ab18fe31ec5578a2b0eae428c6de8d49177242d49a784b5247e1fbc8e34c15964231fc9554e079c0e305485387351b662fc47d9932f1981495658c91c8a16b42d486750a7a14e495452c8c8315ba0ff47818e07182a429c92a8a5918fe31ec7bf8c9115ba0ff46f88df90bee37ec6ed90a11456340472e8dff226e406c7e390a31b9a36b480191cd1e9e33bc921933d162e3d52781ce9f1f8e3c0a8e6d0a7192242843638add166e2ccc696895f18a607548e68eea9e07381c60a90a724aa3c0c52c4e5d99ea04fc7a74e07a59a2cfc59d877b100247c292ad0a71bf6376c5e28c1524aa31fc63c9285221604fc6808cf51c0e429c563925518fe456c7bf8add07fa37c46fc85f71bea37346d69285182a37ec85081551c6e39748ac88a51a8245cc9a1933ca4ab3dfc8538c91158e2b741fe8df11bf217dc6fd8ddb21421b1c59b8b33207635246e68dad24aa3c247e38c15214e2b741fe8bc518f6320c8748e9f19ea04fc6808e07214e31ec8748add07fa37ec6ed903b1e123f1c6418e9f027e32447bf8df11bf217dc6a48dcd1b5a400c60a90a1145638dc5db8d411a7e4d0c9049148a4ab456c0068eeb1eb607f4452914922b233bc92a8e43227d381e39a8f4f1c0e1dec7ee4d419b6646ec5f891cf08e63eca6a4d0a31a922ee289fd0a7158e456c6fa8dcd1b2a39047bf8add07fa37c46fc85f71b5a30546488dfb1bb642843638b37166640ec0068eeb03fa45249a1913ea4ab33cc7bf8add07fa37c46fc85f7214e2b1c8ad8df51b9a36b460a8c911bf6376c85086c7166e2ccc72e903b001a3d6c68890b09cbb429c6fd8ddb18f24a14885813f176d387656e83fd1be237e42fb928d1bf6376c8db9011171648028adcdfb1bb642947e18add07fa37c48ad4f7f982a3dfc70e8e5d1bf6376c853928520762b5c56390a51f862b741fe8f091f8e3a7c6418f071bea37c46fc85f724aa456464890a1145634fc9a19149162e42d49044f7f9efe35046748f4f1d8a33fc71a515b9e0e44748ad50b595e2431a92acd4119d22f1492a90b50e6e4c4c6ba50b5a4aa46f2989c77b1002) (ReplayFast.packedGroup 6 0x419c8e3821f01f6487c557894f02d2312c5b48dea955f2b741fe8df1265e368c99e8dcd2146301c6428d6f18f631fc8a48c451bf23aac6aa8dc51f8e320c74f9067238e087c07d921f1b7a2abc64890a10eae393c56e83fd1be24cbc6d1933d1b9a428c6038d6f18fe31146e28fc719063a7c96881829c9f393c8968dc319e23bfc8018c4b16323e425b4cb192471487e8e4921f0eda2de45b490fb03062e6a833cadd07fa37c49978da3267a37346b78c0718f637147e38c831d3e31fc6de90a3188a4524850875720ce2b741fe8df11bf24cbc7558da3267a37346b78c0718f6355463f8dbd214631148a48c9121421d5c98b932f15ba0ff46f88da3267a37346b78c0718fe45246fc8eab18f635544a78cf1190a1b440c98c471c6e21d46d053179b863bfc801914d23ce4722833cc4b178e26fc91f514d92ee3c92603cadd07fa37c4966932f1b464cf46e68d6f1b8a3f1c6fc8eab1c0e30cc6038c9d196232cc6538c4b1aaa370c8a68acd1d2639cc286894f0326419c71b8875262e3a7c6648da0a29b2b741fe8df11bf24cbc75592cd1c0e30cc6038cb31aaa4cf46e690a3188a32746638ca71b8645243688cb11896253c0c990671c6e21d46d04c07a142301c69a8add07fa37c49978da3267a37346b78c8725562c246e28155229a432c6f58c4b1a3b067401591ce980f2b741fe8df1265e37146038deb229b2b741fe8df1265e4cf46e68da31ade493c8504c0795ba0ff46f88df9265e3aac6038d55267a37346d18d6f190e42849558dc51f8e453449388311d3e34747fd514da65e2c848a4816915ba0ff46f8933d1b9a36f45878b091b4635bc85087571fc6346c8a68d2509062bbc8e4514d9ece45349978b21229205a456e83fd1be24cf46e68dbd214631146d190a10eae3d9c23880d31c2a35b46f48fb525fa2f144e7895d1fb94bf67fd8bc725f945362388c4b1b723742603cadd07fa37c4966932f267a37346d18d6f190e42849558b211b7a428c6229149161e37147e38e07186608f45e28fbf1bd6301c56e83fd1be24cbc99e8dcd1b4635bc64390a125562c846de823d229a3af2603cc4b1a4241648e38ebd1a36289469682e51daa3a7c18e80d31c2a332c07d8de926b63ed460389cf20313efe9668e071866428411e842b1d79382e7038f932125453656e83fd1be24cbc99e8dcd164236f46fc8eab229a33947168dc2a29b4cbc8a4851315ba37147e392cd1c0e30cc1fe82e51d3e025c8e38bc51b4e40cc6dc82c9121a11c48c450b7a59a381c61990a1073e2ccc598842b13ea3cf271cce39216d4cbe9978d5721464b347038c33195a32d459f8b3b1bf6376c85290a1229a471c7058b07162e4aac7028e171f7e212480e8cf11b263ed475a92669c174cbc6ab90a3259a381c6198cad1bf642840aa8e0b1a6a385c8658e049c174cbc8a691c71c9a39049668e07186632b465a8dfb1bb6429456e83fd1be24284515823d1c164cbc6ab90a3259a381c6198cad1bf642841cf815516662cc491e932f229a471c7268e411aae428c9668e07186632b46fd8add07fa37c4850839f16662cc4563932f229a471c7268e41259a381c6198cad15ba0ff48508a2b1a3e20c45128cb91c3a32147268e411f8e355c8518dcd259a381c6198cad15ba0ff46f88df90bee37ec6ed90a10cb628ac5998b3515ce444485a8ec320062bb469f82831c0636b47da8c5319ce0114612830c9c3b433c69f8fb50b9a248c70e8e2314b205a47b18c8306062f548e74ac79bd61e842958e051e7633c469f8d9310923ed291ecf5d247a34fc8a691c719e2364c4248fb4a47b432c7024e0ba03a382c7df92ab190e296470e85cd247a3abc21590cf1bd634fc5128fb49c174cbc6ab90a3259a381c6198cad1bf6376c8508a2b02aa08f47028e0b158e31ec63c915b2222438485a81b7214d48f66fd8ddb24793efe6ab90a31b9a2b741fe8df11bf217dc6fd8ddb21421b1c59b8b3318f631e452c91111c3a3efc39b8ee89b270c342e68db91b4e387265cd32f1aae428c9668e07186632b465a90a12556382c6438dd114b2387439b514d9c9a39047e38d5721464b347038c33195a37ec6ed90a515ba0ff46f890a1073e28ac5998b31096a3d7479d8d351a5a19fc04b88ed1bd6407474f914d162e38146e88a3702a20b34885514da19e42d48a6510b9b7211c47b3532f9c0e2b741fe8df11bf217dc6fd932f14b24bec8858cb9162e2c748ac8d93199a385c4308ee517e21b145bd8e371b7235ec189830d002a330478a8d4d1b0e303c6ea8889264d32e69978a5925f632e459f8b3b259a37ec6ed8aeb2666471c6ce92cd1c0e30cc656932f1ade3ec48858a5925f644f465c8dfb1bb64cc46c987d11b9a4b347038c3315ba0ff46f88df90bee37ec6ed90a102aa3ed41868de51b723b947028e0b21c2321457387a1231637ac8018831068236b46738f6095d74b347038c33195a428451590cf259a381c61984b5238e34fc885932f227a35bc6568add07fa37c46fd8ddb214228ac0aa90c515d64b347038c33096a471c69f932f1ade373452c8add07fa37c46fc85f715ee07f46d68bf110922a9c6898e1723d92a9e8858ce7259a381c6198cad214228ac76184b5238e34fc997913d1f8e35bc553915b1bf62b741fe8df10cb605545998b351c0a382c8708ec1190a)) (q (ReplayFast.packedGroup 6 0x349417a8e5f0c9a385c92050fd9b5a329c79e8f3b1a6a34fc6e3800f0e5a38dc87e91a115a5374698d8dea9a8338146588b19192e432c79d8dad1a6a34fc95e8d41001d4c6e68e8a37263637425b4d2cd1c0e30cc850815516d1364668e8c16a15334b49668dfb1bb6301c97f8f0922b637d46e68d951c823f1c9978fb119da381c6198add07fa37c46fc85f71962329c8ac8dad1a3a305c71b88751d0e2e6c74f80450a86314a784cf09192242846038aad249e42a26d2c9bf21d92ab65568da51d063642854d32f180e4b346fd8add07fa37c46fc85f71c0e30cc7848cb122b2329c7d88deb1a3a28dc6e887371aa6373488b8dac9e133ec46038add07fa37c46fc85f71bf630547848fc721523e4458c915902320a145f88e5f245a37aa854cc071bf6376c60a903b21522bd457690a10eae3c92854cc07182a35246e68dfb1bb640ec9978fb119da2b741fe8df11bf217dc850875721263e4458c91592582385c85491e91ff636b43fa89771dfe3c928bcd32f21264b040a88fb4982b321c60a90a09f232aec6038add07fa37c46fc85f71bf6376c81d8d491b9a3e4480187f51b5a471c99792bd001e1cb46b88db3126a301c7848fc721421d5c55d8aef1a4a3ec49978add07fa2f1484991531d7e04648bc8e5f2582362c7bb891d20313e466038dfb1bb640ec7848fc721421d5c5778d251a9237349978fb119da2b741fe8df11bf217dc8498f9109ae3bfc6d78e5f0c9a4b045f88e949f63301c9668e07186637ec6ed90a1047a1d5c8748cb31f62321c55d8c7b25562c24590903b0b26496a7d8d2cd1c0e30cc60390e9196637ec6ed92ff15ba0ff46f88df90bee42841cf86c7166e2ccc598915b1bea37346ca8e4121763ec48ac9049071e3d6c7758d111a2e4b9496c8adb2161412660390e9265e4b346fd8add07fa37c46fc85f71bb64bfc8ad8fb122b242ec6fa8dcd1b2a39047038c33196642841cf8b33166236b46d7828725ca46f496c8adb9a6a37ac2158f3ca5cb4cbc60390e9217635ec9724fb1a1764b346fa8dcd1b2a39047038c3319664cbc56e83fd1be237e42fb90a102aa424c58c92391f62325c6f592c117e205446d79328a17737d46e692cd1c0e30cc659932f15ba0ff46f88df90bee37ec85086c7166e2ccc6718ceb1b5a381445290ba980f301c9978dfb15b641247f29095177238fc84a8c0720922ee46e691d11f8e4cbc6768a59259a381c6198add07fa37c4850815521262c6491c8deb22a64b040b48e9f23f2371a71fce8b1c0942569668e0718662c8452c8c87214231fc9558cb1212a3c347208fc720924cbc6038adb1fca2b741fe8df122a64b9c71f8e9f1d4637aa84ad049180e2b6c7f28e8b265d3f9652c8c8715462a845ab8b55259a381c6198add07fa37c46fc85f721422d0c70691611fca38dc6e68b2118fe4aac6588ca7239642546d6504995b629646438d0b265e4b347038c331bf6376c56e83fd1be242845e292731b9a36547209049031240bc59f92cd1b9a36547208adb14b22aec6438aa315422a7c9978d191c0e30cc6fd8add07fa37c485086c702aa1d5c5e28b3716662d0c6598c7b268e447c92892ab1fda40945448deb1612421c4b886171e5a4354770902b1dd6381486190c8a05f44dc5908c7f25ce4aac6f58cb120563812824cc0714b22a8c5508b5716aa37ec6ed90a116863f949a3915e95b7301c6fd8ddb214a42845668ae31c1a470456d9049180e2b8c7068e3714b22b741fe8df11bf217dc6fd8ddb21421d5c3fa8c77178e457c63191caa093471c6038ae316ae2d548248391173240ba56dd32b189140be9978ced178a4d346378dff8a4a3f7a63bd2cd1c0e30cc850823d18ed301e52c8ae1170e301c6ff8dfb1bb640bc6488c7b15b6406c89b90a31b9a2aec9978add07fa37c46fc85f725a21cb42e6908b265e37ec56e83fd1be242843ab90931dfe400c7928f91050a2c646f58e052582437a845d2bd1b5940be52c8ae1170e301c6ff92cd1c0e30cc56e83fd1be237e42fb8dfb205e32c46598ca72036428c6e68e051b5a4cbc52c8add07fa37c48508bc5249e37ac13d902aa05f296455d90a11fc6321c3ab92ab161240bc8458a5921422b845c38c071bfe3f1c9668e07186637ec6ed8add07fa08f489b8f89012e0b948e38e9f01f6332c5708dbd1b9a2a845518b43204a25c49978add07fa37c46fc85f715b24cbc68c90a10d8e2cfc59b8b3321aa3baa56ccdad19c637349978add07fa37c46fc85f716fa36bc56c508b94b2321c85092ab16122b846038abb15462a846fd8ddb0eae2d0c5859025226e185c8458ee1a65e34649668e07186642841cf8b3f16762ccc598885512a63cf479d83731f2d2c2e5768af51f2137fe55d8c871a164b347038c33214208f43ab8e411bfe2c2c6ca8cb31b9a4aac6de8ee11612496e7c88af51f45301e9978ced15c2296455d92cd1c0e30cc56e83fd1be242840aa87572126454c6038cb1163248e48658d352582371c0078a8f1b6631a47da92191a4a2bbc6de8dcd1b2a39047e3925b1bd5301e8508a5922a64cbc68c8e9b16fa331c9978add07fa4b3459f8b3b1f8e3a7c4df8b1523b935be0078db31f694cbe56e83fd1be237e49978eab259a368c99e8dcd1ade301c63d8d551b8a3f1c6418e9f214631fc6229149190a381c61990a102aa) (q (ReplayFast.packedGroup 6 0x1f447da8d351c2e45646588f3d1a5a396c75a90189c5b3fec7169093265e4b046e38a8f18d233b47e392cd1c0e30cc56e83fd21420b041a08e8723f538b66f58b1b1c0a385c77250e9a1d232cc63d8c15160e2ee481d8dcd1f7e37ac2418e2d183a31da716d1c71c5a4cbc6758e170dae35e48594e2da2b2432c7168d351b5a3ed4671922f06192c6e9668e07186632c4850839f16662cc43d0867f1e7935669668e0718662b741fe8df11bf217dc6fd90a102aa356458d92151d4a3e4c6ac92cd1c0e30cc56e83fd1be237e42fb8dfb214205546bf8e0522b2428c5dc8a590eda406c6598c14a42b3a9490a91c723e24cbc7c98b5516ae296488a8dc7001e1cb45478ecb202631a4554850d173623f474c4b1ba2b232c458d80b921c1445688a8ea51ab24b347038c331bf632cc7058c151ca544567528d59259a381c6198dfb1bb6429480d8c491e133c248514ea59f2648548e38d59259a381c6198add07fa37c46fc85f71bf642840aa8b791d4a35fc8ac832d17b53a967c98b79242a471c8f8932f178a2a4c0ee8d7118de336487d82d7236240628f8d32f259a2cfc59d842d23e13e4e6ac8c07259a381c6198dfb212647246ab90a31c0a32c47c94d59a59a301c9978d591b9a36547208ceb242a471c7038c3315ba0ff46f88bc51af23a940079115242a471c752800f1d9635e4631921310c2353288ad115196642dc6f58d1d206642cc36b92129d4b4cbc67592cd167e2cec9388ea523e314948f84d79873a38dc007932f19d62f149388ea50a4a413a909d213180e37ec6ed8b8b172243aa909cadd07fa37c46fc85f7180e47249468dfb1bb642947e19212a42b4b347038dfb242a35e4955931b1c0e4b3490a92ab15ba0ff46f88df90bee37ec61491311c0a45643b6880d265e2f145bd91d524563e6c8b085330e622a4c8b7904ea637406c8518e05222b301c6fd8ddb214a40748e490e9265e36ac88a915ea2634cbc6039131185221849978e07259a48546198add07fa37c46fc85f721420e7c5998b311b2a390498d8f3b194e445c6d651319b9a35668988d589853381c96692152556301c9978c3315ba0ff46f88df90bee37ec850839f16662cc48e48d571c9a428c7208dcd1c0a4c6c79d8c29194e27d46d68deb146e445a98dd32f1f8e33b49668e0718662b741fe8df10cfe23b46f5931b1d3d4aae9668e07186642841cf8b33166232c405c8f5c9e1330546588e049af34b347038c3321420e7c5998b31196635e282ecabf20b9301e6fd8ddb180e4bfc784915b1bea37346ca8e41265e2b741fe8df11bf217dc850815521264aac6488b69255637ec6ed8c0725fe3c248ad8df51b9a4cbc56e83fd1be237e42fb8ab1157232446fd8ddb15ce400c8c54ab99b5a4af40078e371c2e46f2558d2ab19222ac46fd8ddb180e4bfc784915b1bea37346ca8e41265e2b741fe8df121421d5c8498f251a4a0a146f592c117e22ae25b4ce051632325c5b490cb1b5a37ac69a92bd258205446b752aba59a37ec6ed8c0725fe3c248ad8df51b9a2b741fe8df11bf217dc7038c332556329c6d6932f1a822c3c8ac8fb119da09ec14392bd001e2a3c83c8d45179a32fc5bacb7516e60992955cb07180e37ec56e83fd1be237e42fb8d41161e45648508757157e2a245588f22960f42845838b0925552ac66fd8ddb180e4bfc784915b1bea4cbc6e68fb119da2b741fe8df11bf217dc85086c7166e2ccc6848ab115663d6c6d68daf050e4af40078a8f20f235141328bcd16ea32fa587d2cd1bf6376c60392ff1e12456c7038c33214205543ab8aff19622c6495590c9161e2acc5448f229a834b346fd8ddb180e4bfc784915b1bea37346ca8e411f8e4cbc7038c3315ba0ff46f88df90bee42841cf82c102aa2ccc59a8b311a824b346fd8ddb180e4bfc784915b1bea37346ca8e411f8e4cbc7d88ced1c0e30cc56e83fd1be237e42fb8bc51a5a37449668dfb1bb6301c97f8f0922b637d46e68fb1265e381c6198add07fa37c46fc85f72142055484990a9146e38146588b1921c2325c69a8dad257a4b045f8815116a542a66fd8ddb180e4bfc784915b1bea3ec48508155215247dc43a8e371b6636447028b1921c234d48bc51f7a15234b49668dfb1bb6301c97f8f0922b637d46e68d951c823f1c9978fb119da381c6198add07fa37c46fc85f721421b1c59b8b331d0e47dc5cd912d1d3e2dfc686854318a60cf402292011b5a45747ad8eeb186234444528d1716ea2dcc8ac907f25ad47de9978ced15ba0ff485082c1166a2cc47438f6123ee3a7a6e8cdeb0cfe14ac01084b1238e314c74f8cc916d245646e88ca71b5a01147ba835d1bca35c49388ea51bfd37469668dfb1bb6301c97f8f0922b637d46e6932f1f6233b47038c3315ba0ff46f88df90bee42841cf86c7166e2ccc5988f5d1a7e371c0078a8f20f231a47ba8d0d1702011465f8dad16ea2dcc7ad8eeb1a22345c1324d419cd63a7c6a08dfb1bb6301c97f8f0922b637d46e68d951c824cbc7d88ced15ba0ff46f88dd1265e4b346fd8ddb180e4bfc784915b1bea37347d88ced1762381c6198add07fa37c46fc85f721420e7c5998b3121fa4cbc7d88ced24820a1c95e8d3518b949069668dfb1bb6301c97f8f0922b637d46e68d951c823f1c7038c3315ba0ff4850839f01ce2ccc6148f351a7e) (ReplayFast.packedGroup 6 0x37ac6808bae9b4b2df46658da4975f42848518d571b7a2ee466589bf175e4d6c99591c89b6f36dc8504c6597e231926ddcc831b75469697390a09693375c5fccbf91a954a2e590928aa20f42840078b01220e40545fb8fdd16924694969900096632e2c5c49010966b33f47a84fb5a14239346aa911f23913c4e5bd880d065a3c4a9b0d0a114b2428c80d8c7b1fc5471e1cf90a09a4326b48504b0785824282784c7d72141352607390a0967f28ac8504dfb8d8e4282909c1552141301e11e90a097031d5c8504b7f96fe2e047b94dc989fa38ea5b0c1b314c6272a8b1d0a31de6355c5ed91c89c772dec71d4c27984e2c5c73b532f887e06244e54f018c4e3c0293fcbf716fa107c93f5119a346003c95e52bb99d6333495d86271bb244646758cf7199a1cdc71b800f234a4cbc80c8b7d1bed446688c916316c229c44c2917d1d394aee1ce9163130a4aec67b8beb17ca2df46e452bb872239d495d8c6ea65f38dc007861118dd469634091a495ef28ac11e88e321a22bdc7a34c3399aa42ca703cccd0b421b5c7eb8db1225b1e5c789526d98f604048f04c4d8b2619dc6de536b963a4daa6becc83157635f25e3cbc7239146360b48b7d198e4db48c687ef24da31325cfd0a31aae2e7c676912d173614348b051d599da31ba8fad0a322c2355c66391f525f539163969270a0df32b458e92cd216a41ba65fccbf16fe3d8265fcecb197e2dc65b88b731f3548468ff92111c89487690e876d23a940ce6759033001e31ba6a3cbfb17fe352c6a34fd196ae2d5467b8fd0997737e42fb4bf997f2353a58acbf10d8a3302708cb151c2147f684991fc9c8b39147085245a126491286cd09321b144868499120a3ff47fc7085293a1264a4a95dd09325754a3e849928e9a9f424c6a74e559caa38426a3cd471c21423e849908ea053424c8144b2ba1262caa81cd093207141868499060968b424c5a24dd7a126375a7ffd0931ffd40068499000a247448c7084ea99d52384260fd093183d4b4e9698dc4a4af023c92b4b2799c62c9a773ccbb1dcd4b366568b1d219d3d063378f4110ce3d2a632cb7d20294496708912518ca392476d4ba78c0248da7cacdfd1f2a2e9a813c4fd1d6138468498e109dfb452c5e49018a203424c54f90c320522792613ccaf18f6321c5518a9f196a309c58f90c313ca440477e9026a127424c85092cd047a05547038c33265e301c960921315c22e1c6fd8cb1167e428c6a48e931e12355c52c901b239231ec5bc8b071a42432c8e38d350fa24d847da4b3fa4262cfc00791a314b21cb49668dcd1b2a39047e39093265e4b047038c3315ba0ff485082c1166a2cc45be92d11d3e480c0088c831f76471c7358d2f109234b46b24b3f967e2cec9668dcd1b2a39047e3921321264cbc9608add07fa428459b8cd919b62ccc8d18a5916fa2fc48a991b11d3e352c4df92a71a8d2cce9978b3719b2484c84992c1178a2df48d890ed083e3f7259bd093265e4b046374dfba1264cbc9608dfb166e38146758b331c2e4cbc67592131c6e369c8d14b33801e31ba59bd213170e424c99792c115ba0ff46f88df90bee42843638b371666428c7498d5d1e12406c874921315c2352452c90a31e12406c6ae8b871d2631ec7df8c071aae47249978add07fa37c46d991cf1bd639046d58f0ca1d3003c6379271217e338c6258d171b5a15ac7754f09a4264cbc60390a31aae47245708d4921264b04676934a9abb484c9978c072146355c8e48ae11a92424c96092cd1c0e30cc64e8cb32696406a909d093265e4b0460392cd1c0e30cc56e83fd1be237e42fb8dfb2426357470b8f09239243a464e8cb11966329c6258e05239636b48518c6f20362a3c3b691e4a1d3301c78491c921d2357469a921314b22a8c5508b5716aa424c9978d59258234649668e0718662cfc59d8dfb1bb62b741fe8df121420e7c5998b43166230547ae8f3d177221b46e68f971b2a09b47208adf1bd62b8c2158fd3255e457a8f2cd4523c93c266ae8e17242629649668e07186637ec6ed8d571e1245b26aed21314b2424c99792c1180e4b347038c331bf6376c6ae921321264cbc9608add07fa37c48748f0b2426424c99792c1097e2dec3628f9f1df63ed2785d1c11c1a37ac71b8db31f6a1f447fd910d16363c2a6aed1c91aae45b48518c15193a32c47028da71aba49c2874d213090618048e7830d1ada3ef2785d21314b24cbc9668e0718662b741fe8df11bf217dc6fd90a1189638148e590a3177231fc5608c151966329c80d8f0b1b59484e6fd8ddb25fe484c874915b217637ec6ed92ff21d2456c6fa921321264cbc96087d11b8e0c347da8d53265e424c960830d1f6a34d427c92cd1c0e30cc850839f178a2ccc5988cb11e7a34b47b88eb51769354e70b8e04a1773fec85d8dc7061942ee6fa8dcd1b2a3904849932f25822b741fe8df11bf6473c6f58b1b1c0a385c3628fb4a39f424c99792c109063ed43d28897239d371e6fd8ddb25fe43a48ad9093265e4b0473392b918de371c85d915ea1d3484c9668dfb1bb6424c99792c11c0e30cc56e83fd1be237e42fb90a102aa2ab48748aad2426424c99792c11bf62b741fe8df11b8e003c3968e371aa638b4849932f2582371c396800f1b6633b490992cd1c0e30cc56e83fd1be237e42fb8dfb21420e7c5e28b331662))))) (q (q (q (ReplayFast.packedGroup 6 0x3fec2d88445184637aa6b0c80d1ac13bee0a88c351df638ea649cb07192632447344fc98e1e3f226c4ceab1e193dee2c78f7a9d9b32f48504c5f9702317a7e3cfc71d373a6c5bd8ecd167e3a6c5bd8d891a2e3a0c5568e41230a20347238d15227a39045568e831d36346412c8f0d162e367c73b4d199d362dec6c48e83155a39044068d191f361cc40ee903d1bd247045718c19167e2e745d1806516f620347cd8ecb0bc207746f4801518d22a4c68b9185235a49748d48cdd1e1a2c5c863927d1a7e3bf469f832d062e3eb425092109dfb3bf467c8bf718ce40540cb86071f6d30668ca8d951b9947068e090bd182630645ac8d5526aa01343038fb69c8f431458b8f0d1d9233548f58d8c9dfb3bf45494d89a142362474d8e83227a2ab472091851c8e2c045f58ba9101a321c65a8ac3253e2a847868b171fee2cbc4e382dd0b2a41646aa8e91101a1db47cd81dd1bd20054634873124ba143469691a9209634c45a58da91d6a42bc6024b4b9a422d2c2d686fb16923d0c8484e91a3823a449aa87ef16972c5c93e8ffa95432ea48d68b591aa94a7e741913d1d362ab472091851c8e2c046c48beb253e2a8458b8d8d1e192a8659f90a11586321c5518aa1196a3fdc76b90cf218a2d2c4e381fd168a498c7f44d899d363a0c5568e41230a391c5d48ecda42644f474d8e83155a39047668dc3101a3e6c00a8d7b1b122ab488d8e9a9b1335546c48f0d22022c7a6c4cce51b11446e94a911b23812d6647189c51b7a36546e65185994246146e14e479c8e3a6c556880d1c822d648489235065a371291ad2131d062ab47208d110c4e3c3458b90c8a353336c8d44dc59a1609945bd8dd90e62367c8b14b599d362ab44068b7b0d8a2d645318e4896b309946ec87311f3d2d266a38b49212d39de3b68d55232a31ec73b4ecda42609643b68f0d1aaa440458f52958eda4a2466392950029309e81c870d1ea5391e7208aad1d063a6c7238cab1952355462b8f0c9c8f428474d8e83227a46747208aad1c8e33dc5dc8d951b99391e850919d101a391c7868b1724fa36546e68dbd1772309c0fe8d551b864a241b38ecca30b32ac6548d551e1a46145ac527d967e49f2613cc7b1c8e309c7864e839d063712915c76d24553a0e74d8aad1aee2f1489e8e411d362ab48e08e831aaa48d46ca8dcd1b7a2dec95e8ecb0d8a2f6a95ecc07001e4af46e1926d236249fc7ee842d1ff535de5bd880d0d8a35dc3628cd719aa12fc5bd8f9f0e622a4c0ee93451bee35c40c4904f02ee42fa6bbcf9f1abe35da93fc5251ff546c60078c6f2362336c93f8fdc9d074d246ca8dcc9d373a6c89e8e83239239347f78e4121b22cfc5c090a11c9a44f474191c9163a32d47f78abb1c822ab46438b0b199a318c39b8e37168e47047e88b7d25aa2e0489e8aad1616318c71b8e411d06472455d8e4d1fde2c748048737168e3f4466691c116fa37dc31392271b720c34656935d26d23ca482e81191bfa42441fe90971caa47f40fa92b0a6bb2e0459f90a1160e32b46488c93227a2ab45858c631c6e321c7208e8323922aec7268fef163a402439b935d1a5a2d1c7e88ccd23822df46fb8627244e33c465a8aa11a1e4a7c8668d090d6604fc7188d951b9a36f49b2910717022c1c6908595138e3ca47ca8afb1e89441e7fb8b01220e40548488f9517ee425c5a68d4ea5ab43149b48f290b2a3fdc58092d4a1b33c3486c92ac9d373a6c6e24b47970e2ee46ca8dcca6bb44f45568b0b18c638dc43a894f19e23a0c8e48b1d1c9a3fbc720935d170e2ee46ca8dcca6bb2cfc7208aad2382331c7b986d11b86328474890c49a132cfc86290cd195a3954848836f0b3a448a646d2c11981393674191c91c823a6c6e28423094e36f46ca8dcc9d3739045568b0b1a323a6c89e8e831c822ab45858d951c9a37340c493411d2539365c090a119da3b4c007907923922c6455d8c871b2a37347268c8d1922328c7f18dc315120b741b38f231fee34249ae4e4da142472458c8abb190e2a849a08dbd164231fc7268fe29d373c3474d8e8b2381393616e8e649fdf428455d8c7f1fde1fdc7f14b0b9702301c850913d155a3a0c5858e4123923c346aa8fb518f636546e68c4d1c9a428489e8e411b2a373457192729c9b3a4c8e091e12452370c5448dc519ca3c9495d8af51f4632cc9228e5523d2372c0158c60a27b393489e4b0b980e2e048508e831c8247246aa8abb163232bc63d8d951b9a31347d18b0b24e539367208e4c9cab307c72a8c1f168e41ac8ff4e559caa2fec84b530b929e33c471c930aa3bf301c63d91dea4b3428455d8a0518fe49629a5cb3f0a2e4b329a4cef30eda4d24676934b1a16428c6638d0f2512203491f8731002a3b2c6058dd918d23f746d08b6b22f94d065c090a11586321c56b91c926822c647f18aef192a165484790f8a433307c6828d0723fe372c835cbff212d43be56e90a1238e36948d18a5907fa37c46fc85f71b9a2df466589bf21de41ac67692d1030648640bd8e251a5a38f43968d291b2a390463792bd1f8e3a1469f8dad18a6470c63a92449f0b34847e392fb19da26fc6658b7d21de38f48358da525a2060c90c817b1c4a3e14212933f2392020410f8d2d0e5a2b846de8add213a314c3fa8977093e3d2c69f8c6ea003428452c80111a3649447e38df11d3e) (ReplayFast.packedGroup 6 0x37ac5af8ac12146355c0b4883125e621d40c18ecb1c2a40346b4912f2312472471d91531fc6476c74f8d1b24a60ff47b38e1b22494d1e80d93472392454c25f860116f63e8472c8731152641046b491891d3e2b741fe4cbda6ae2e1c5dc8b5f1de629648518d57197a47248ca92e71bd546565bd8ef3097e2e1c5dc8ae30c023e8472c8731152600548208d6918d24624979919524c23a7c56e83fc997b3bcc52c9357170e32f45dc4b5f9de6296449c91a51bd54d5e9ab8ef31d26428c6ab8b5f239238ec75f8deb02d238248b08df90bee34948518d5716be472471d8ef314b23a4c6fc92cd26ae3bcc74990a31aae2d7c8e48a591c763afc6f58169157645843598bb322f62f1c5778dfd1c9204641fe8bf11bde397a8bdd3571d26428c6ab8b5f23923bcc71d8ebf1bd61acc67a816922c2331c6fc85f718964cf4253936b22f636b4368836715554b3672a9253259a3aac9a08f0c9a4b3494625933d094e4dac8bd8dad19ce1b441b3936d1a1134967798a592146355c8e48abb178e2bbc8488d2523192aae7b988751556397c56e83fc9a134d5c7798e932146355c5af91c91c763afc6f5816922c2331c8998edb21220ff46848e5f0d662aac98c4e09a146355c5af91c91c763a4c70493572146355c7498b5f239238ec69a8ef31dae312c6fc85f7267a4dac6d68ce722c205a41e3936d1a12424491f8e549c133afc6f54ed79de629648518d57268138ee58e8b191c7548fe92990a31aae472491f92cd894e4b3476b8027169134268518d5716be47247498bc70fea312c99e8b1d1a122be462f523f9d563bac7864b5f9de64d5c5af880d22c2343c68590a3247e1fbc4df804d0c0e4a243988dd91c12005483681dd1bd241046938a93083e4a5481e90bd20322e6c1558fb71002304c6068c111e9a272c4fb8b6f1f1d2e6e9ab91611de64a245498d0f1a16428c91f841f252a1cc46ec880d207a42f480c81dd1bd200546348d730c0e0d1402684a90eda2de45cd8b6d16d60aac4e58fb71f52304c80c8bf71816402a71dd33d18952d7e779916109fa342c68790a3101a4a2491f92950e622a4c0ee841f009a376481e8de9217a2d7c80c4e69802239a29abce932146355c6fc85f71de6296480d935718f638ec625933d1956238c928880d1bd6180427e8dc90e622a4c0ee8dd91bd23d1c6fc93572146355c80d8e931de629649288deb1b9200547118731207a3764549880d15ee3bcc6e481dd1bd2005471187311bb22a4c40690a31aae0d9c8be8b8f0cca30d48954af795ee3bcc300880d256a3bcc5b68d0d14b22f5c7308d2d1586494482c8deb1a363f325ebcef314b231ec6fc85f718964cf46d688e323c12bde85e912b0cca2e3a7a3cf4715ee34342b58d3f256a36b41b3917d22562fd45eb50bd97fe42f48a74b8f9a5a13f477986011f9a3d9c1818897202d38ee6fc93571de62964851901b18f63a4c6578ebd1de629649288deb1de613f452c8ac320b2346c696880d1f9a38ec5b783030e6200546ec8e2322fa3b5444b8e9c9b133b2c6d25357a146406c7498d571de629648e49357245236225c8d0a31aae47247798a59203631347908a891e493f3630084fd1f9a3722730cc7b195e3e22929ccb1195a36225c1cd8117061cdc6dc830d24a53d4644185751e9e3d444018e609d2b09ec3268e94956f2adc5c88b8f1f012ade8758b8b17123e0283accff20e9458e8518d5723922dec8b153159afa494498a4f178bee395c6ed4ded88a62fc46608fb30c0e28449549018a327049c8c98ded1e2d497e683925ea1cb05dc04c9018a31f2964852894f15463f8c6488c7b18fe463c9a79136a51732d4755928a986b1e9461a50b1852242c26dbcdb71d35484e9098ab721c92bde57b90a0a6d72cfc9b54d7d9afa42825e3cb81178d41be59f906e9e8334847a052cd967e4b3285acb3f21693b9e8e38ee6a197484c8655257a4ae42828a6cb81229949ce93990a098a7314c7e34f2f9a423cba8ced19d21414cae74d932b2141483690690a0a0b341648505203960e480a973d2e7214130066a48c00992f484c64b4b5f96be44a29a7cb3f17024d3a65eccbd2141416e82d90a0a45348a48505005967e40128e1d1c32141301e60392e0a2f72e048bd4ebf97023afa790d11f21414d1e9a390a0a3b7476c85051e1980e478291cd2132471493e92790a0a4a3494485051b3980e46ca962cb3f258945c65c09170a5374a6c8505261a4c242828dcd21323714936603924ca497492c850520fa41e42828f7d1ef214145ce90991729fc73f8c8505153a2a642828aad15521413a7e74f8fc69daf2cfc76b4e5f9cbe3f1a6f5cdeb1d353af66038ebc9fef3fdc85051699d3645a48504eaf980e3aba577cb8115dd3b069098ec09d872cfc7614fa3980e3e8a871d21321c5438690990e0a1a32cfc86850cf967e433a866cb3f21993bae90990caa193484c8644f89980e3e227c3d1c71f0d431e59f90c6a18b2cfc8624dfb9bf63baa7accdfb1eb139a65838e689e9734847a54ee3980e3b8a7a4cc071e913d1e6038f469e8b34847a24f439a423d0a79ccd491e713cde6a48f369e6b352479a4f339a923cca798cd211e613cb65c08f2c9e5735247954f2597023c92791cb811e453c267848f209e3b3c2478e5093a1262d7c43d4e8397ce0aac7f04c239d36)) (q (ReplayFast.packedGroup 6 0x376a56acad515462b3c8c5511da23a39fa758c32d1d613b9e27388ed1dce2d447a14d0797da341c0408ce11cf54bfe8528fc314b24bfc5688f0724ae462c080924c96bb2d7455b4acda14a49bc80e901b159a39cc70c4ad195a22b5c8c54f399e72125c79b4eb196f6096475852a98e6e36e46bd92a9061a4d9a7e9cb551fa5333e6678d710e5a2f445e992dd1fa72d5c7e94bd397a638aa779ccbb21494d5e6fc85f71cae376c8524ba7974e395c2fb8df91be22b741fe4ba79f86376c8524cbb9976376a5c8cddd2391442e88590b29b9b37345cfcb9f17222e9c9ab8ced1de629645af90a31aae45848e492591772331c6de87f516c63dd46968977229a2bec8ee4b9f9de629648b08b5f2146355c9ab8ba719da472492c8dbd17722e446638b9f1b4234b4519897723ba127c56e8c52997732ec72b51dda6ae2e9c7798a5916be428c6ab9161239249645dc8b7d198e36f43fa8f4b1e8a34fc69791dc97234d5c5d38ced1de629645af90a31aae45848e492591772060c1ae8d7118de49149688add07fa480c74f5161a6ae2e9c8b08b911de64a245d35161a43a45825c8cba726ae33b40ee8d711da62e449a49160972306249ab4b5f974e4d5c5af81dd172235c48ea4b5f96be2f6c7794b5f96be2b741fe4b5f9be22e9c8518d5723922d7c8b08cc726ae3bcc52c8e9b26ae2e9c6768f2122d20d748728d71189a31ba8b4d3571de62e9c0b48a5919da3a1c8b44e9b9bd635f474f8e9b1a0e2df44df909d189a477274dcf851d353c869ab8ef3174e05a46768a5903063a1c8b450e5a6ae2e9c676835d1ae231bc79090e496bf3bcc52c9357174e33b45c3850d177246948a98add07fa37c45af8e9f1bd633240b48f7510ea060c70a900d1ad2462484e889723752e9e7798a59174e458457192732146406c7798a59234e2e9c5dc90a324ae406a8d3d1a70c0236dc6f88add07f92f6e5bd86c517b5469e7798ba722c24d5c851901b234e07746b88b91031231628d3ca591f7a469c2418dfd1be636da5c8ca9326ae29248728f219792452a626ca4926ad2e9e851901b174e2b846de8ef314b2428c80d8c7b1a1631347908b9115ea454c9288fa31966346c8928e9b21423bcc52c911f15c2400456e83fc9a370ff46f88deb1de6346c90c90011d35486674f9219175e3a6a5d3cba715ba0ff25d3cef314b2494456190a31aae47246f88deb174e2a4c9688e9f0022416255dc525085a40629abd3571be22b741fe4c4b98fe3f8a9adcd07136a4d6a9abd3571896428c55d8d1320363a4c851935718962aec689901b22663b6c1fe8d571de629649648d0f23922b847908dbd1a3600449958dcb1d3e332c4df8d0726b53a4e7498dea9a2742448998edb07fa344c8518d571bf217dc72b8ef314b2315c8e49259177231846f58ef314b2428c6ab8c572392496463187371b7a2b8c8fa4c619de6347c63090a095774d5c77986272266312c76d83fd2146355c52c8abb1bd6479c8b0918115763a4c6f55181a036315c28691c9230235f46648e9ea3cf3bcc52c90a3244e494480d4abba6ae3bcc313913318963b6c1fe90a31aae296496491c91576479c57092271b7a2e4480d93610b264cac57a8011121a3b8c6e58e9f1a5a332c89d51e7a6ae428c77991611a1e406c41892ce9a1f45845718ef326ae4b2452c8d0f24e5312e9ab90a31de6312c8f38ef314b24db49ab8ef30a26312c49c8a5918f6343c6fc90a31aae492c9ab8ef30a26312c49c8d0b22c6409c4428e48a04f2dec8138cd52111492e8e4905b189a3c849398eab1a362a2492591e11a5a370c31385a119ca38ca9b6d2511bd5479e80d8cf1129e479c418936d259e45828f3cef314b2428c6ab91e72392253c6788deb1afa318c71b887523c63a7c56e83fca3cf315c7794e939de6494452c52c9901a4b229b3ce831f65312e62593571de62964851936722c23a4c8f3880d2592406c9288dea9d274d5c779862726ce3a4c52c8df92146355c8e4897722aa3aac7da8ef318c636e47978d3f061a2fc48ab8e489e5f3bcc9b39161198e25dc74987f514b22b0c8a68ef318c638dc43a839d129e33c43fa862714b22bd457c8afb1e5e3d2c7f18d2d191632447b98b6d0da2370c6fd8d3b1c920a44239904c9f6b406c7da925123be492c68d8deb1caa34b42898cf311ee05447194c5fa206405a8aac7f5163a455462f8b4915f20dbc86653679de629648518d57170e2ee492c92572392315c80d52c98c4e2dec9648cd504b2189c8448dc8a3eb45846638cf116fa33dc7498acd1a2633347798a5923ea4d9c98590fb18423a7c6968d2f193e320c7345089999a2a4c6fb9088989742745e18e4896bf46948a98deb124e3a7a9abd35716be312c9a38d2d16be3bcc52c9357170e2ee463f90a315823bcc52c9357170e2ee463f93471de629648e191531bd6249c74f8add07f92b0680d8caf1e92023c7fd4c4b98964cf47fd8ef314b22e1c8ce8bb8a68f4d1c6f58ef314b24d5c5c38bb918fe470a9a3d357268e2d7c27e8ef30c0212fc52c8b87177231fc56090a31fc6346c7d0801518d2388c77a8ed51eca406c5ee925722954d1e5af9357170e2ee48518d571de629648e492591ff52d7e7798a5926ae2e1c5dc8c7f2146355c5af91c31bd64d1c7798a5926ae2e1c5dc8c7f1bf232f47558f0d2386) (q (ReplayFast.packedGroup 6 0x37e47e48d951d562adc9169138a3df37ac8f78e571bb547be5c18df90bee2adc58e828523de2fc468a91bd23e64aa43038cc0a3df36b49b591ef20752bbe58e828515de0a1458e91ee95df2bbc81d4ddd974e37e42fb91c91bba4a3478251ef88463cb2916cb831bf217dc08c81e71cbe2fc486f922d23e62b349b5860523de40ea89ccb1d1bf217dc89c8b1d237a1cdc8db93311e5944e66d6936b2076108c7964b91974e37e42fb8ac3157e44e45c84fd39fa637e42fb8ecd1caa395c6e58d831c093f4e8528a5916ae2d547e48fd3249e189c4a78c630e6e0e7471b90131bb221d439a843f0a1a45f49118dcf1bd633f474f8d7d2392368c9678cba9d9b2dec7668cf31d913b366fc85f71cae38128d2d251234a3122967ca59233a4b3c18b8ffaa49f37e42fb8e571c093f4e7e9862714b23734779924f1bd64944624901d1d9a4722927ccf325b236e418690de9fa737e42fb8e571c09488e67a86b311ee488a7e4d0a5248a33bc7e48fd3249e34d47418c6f001e36cc58a4c719a5a174c7a48c7d1d3d3a0e7e98fc9249e34d46fc85f719de3a0c6ee91c9163231c47e48ba71bf217dc7e98cef1d0637749278df90bee472468f8ad5159a1acc69a8f511b96351465190e31b5935166fc85f71cae376c8e48abf16322bfc8648d111a8a325c783934120762c846258c7f05ba3992638cdeb178a395c6ed8abf050a3cb4577903b1c3231bc33b87712036003c3968a8f1ff631c418b8ec495ab2c646fc85f71cae376c56a8f5320721c32871cd450e0e3922927d24f1bd62e9c8718cef176241d46778df90bee32bc92891b91e0e484c4528ab5178a3ce48d98daf1a5a0ef44e68e9f2182314c7fd8d010e5a356c1968e5b203141d656691d5001e1cb483a8db31b962f146f68e48a49f2f1492786310e1e424a927cbc519de3d448498c35061a399c6374f5197863d42871cba71bf217dc6778e831bba472458c8eeb1922438c9278df90bee33bc7418ddd23922c647758caf159a328c8718d1117621acc6d78d452182333c3188e491b95493e6f58abf249e0a147838ab31e4535166778daf1b5a4304007872d151e41e46a28c71179a3b148088b731ce14bfe92889cd25fd2d765518b5c9de737c477953579be24d5a65dcdf1197645b255bcaa3156d43be8778b9e99af335c7ce90a0986f37c461b4c5395ba314a732d11d1cc943e688e90f89b4737c46d14dcd9be24cf46e65005a00a2e7a988cadd26223f1a74fccd71d3d3b765518edc9bf337c46fc4e059c0a2e7a72fccd71cbd37ae6f88dea9e0f44745518f069b5b36b46e64feba23a2a8c7f54daf9b5e37325c1cdf1173e37e42fb8e571c093f265cf8df11bf217dc7e48b831f923f4c9228df119de37e42fb8e8319fe472a5c1ce571c0a49146758bfb183e34d473a91a11c6e003c9384cff9a6a33fc6e58b831c9133fe6668cef1d062ec467f8bf526061cdc6c08c2e9f9349147e990a51be237e42fb8cef1d063f248e5514ba29642445e4909697f72fec5ff91fe9f933f2483d898514e239246e5507b96f633bc5d8907b24e13f267e4898514e239246e54fc99be22a8c88e8fc91bd62e9c6fc85f719de3a0c6ee91c9199a474c5d891e91cba3c1c7458df119ae37ac1428ccd1c6e36cc83b90b31986332474f899f1e56250c8c88e5e9d17003c9384acd9be237e42fb8e8b159941ee666800f0e5a41d471b8df71b0241ea72eccd71afa49448d28e9f1992312283acbf520e933266808cc91cba30842ba4fc99f9223dc71b8d8117ca49c27e4c00f24e13d467e48f509d17395c6ed4fd39fa63a2a7fccdd717fe3fe46a54fe9a23a2a8c97390611fd12f96007872d1f922f927e9cfd3248a453c8524fd39fa635c492290a519de31ba8a7cdf119ae062469a8a5919de453c8608deb151e4944638915325ce3bcc74f8c4919fb340472e4ec59e9e3b1467e8cff203216cc83d4be59b6641ec5f38be51f653a2e745924515c53a2e745924521d52b8e6f88df90bee2b8c72b8dda95c737c452c8ae31c1a3f4c7658d711b9247546f5925122bd2b8e6f88b7b101a2964571818918b248ac0078ecb1b9237ac92892e7226d43ae6f88df90bee43ac72b8ddaa1d737c46e68a591bf217dc92a8deb21d64294677914ea1d73f4c8758d7116322c9c7758ca31b5949568e192e7192245b492a90caa29f10fc0c490c1001e41e48a78a8f18e20e443968fc920f6298c3188b61265e46645f08b3496cb45b48e450a5983e383a745d2451be229646fc85f71d1637c45cf8df90bee395c7024e8b99d6189c7458e0d23a638dc63192d91f3e37aa745cdf10c4e33ac52c8df90bee062474590c1001e38dc72b92d91bb637ac8528f9fa4a24b9c6244aa39be22a8a88ed11d1be337c466bcadd07f931660c48c589adb0c347338d6d0b9a2ec46378cd71f3e2d9485f4d059a0a4b1a7a8ccff185f1cb46778b27185e3d42994cbf110924ca2828d05120a633a43838bcd1a8641527a1c4a7084640ea73fc93907e2163c5e550f583fa4342741d1b70e5a31ba56acad5214a3f0c741530396624b7498190129d072adc0c78abf1e5a2bbc7414d03938a40ea741c67720752fb65f683771c6e36e46bd830d1f6639bc7418d030c0e43d26cacd951b992b3e5678add07fa37c46fc4acf8bee395a551caa31bf217da551cad51cae) (ReplayFast.packedGroup 6 0x395c7024e29970637e46ca8eab1c522e9c6fc85f71cae376c6ca8eab19d631c46348deb221635c45bd8acd24a210ac97f8f071ff631bc196800f1d9636cc8a88e5f180234d458a510b9bf23654755910b1bf236547558c6906ee37746f59271050a31c45d38db323763a7c258899f1afa3ccc78389431ef2397a938c00f24e1442e6e5910b05223922885cbf122161cdc6dc830d22ae3ecc5f39016a217372c67590b11c9138a69608e0ea4d34b047074bc38dae13f45bd8bc3005619949348e2922160e746bd8891207e005491890e698d3437c1868e6724e13b4e706800f19d606247694de99de637a2934c02b24d135c667591d510c2003c5478d711d9631a45b84f49a02e2a4a858c979216132ce63d8cb29c53199401584fd0dae38a2901d2031d3d37a66758de8996732cc7a44ae995d22b9c7f14f4988563d22638d0a51bf217dc6388b2d1a7e3f4c6548b171cae376c85a900525262cb469f8fd318e232a458b90b514b23f247f48deaa52740ec12e92931ff53f267e98c711bf23f249458aff14b22c5c68f8c2718e236d47e95293a526383a638cfc91b992cb68528ba7165a31c46888df91fa63f246ca8eab2516345c69a90c50d660d0491b8c6b197d43166f5844f218a45cc5bd8cf51bf217dc72b8ddb162e32a457f8e0f2052423c06a89e51d822c5c6548aff153e2b0c8e18fe921863ffc64590b515da2bc45a78dfa9d833c1c7608c97156636b469b8b391a9e3c242ca82dd1e661b146968c2c9e1343e456286790ac6239481d8f331d860b6c6968f091ff6397c19684a1252d34de6eb8df90bee395c6ed8fff1a9634dc56286790ac6239437b8f1d20763ccc72f90b51a5a1c0c8904d179bf23f4c7e48d951d562c5c6548eeaa18b45cc5e28cf51bf217dc72b8ddb162e32a457f92c5218a3ffc68b8ac3158a19e42b188e51e0e40ec7608c9715663b0c7998dad1e1234b472f8703162a2c8c326830d20a2424a890cdd72242352c7fd811b1166247475c4d119bf217dc72b8ddb1fa63f246ca8eab162e2bfc9458ddd17223d0c9628fffa11e3ffc597cb2f21f131c65d38b2d1bf217dc72b8ddb1fa63f246ca8eab162e32a49458acd1a0643147d591731a2e429469a8c711a2237e42fb92511e0e325c55a8dad23663b8c6748e9f1a5a3d3a638cdeb1a2234d46fc85f715fe347c6388c271e0e325c55a8dad1f4633a463e8e9f1e9f34047a78735000e15d483c905322f932fe67a8cbf1ec21cd49104b2d965a20347e991ef25ce1db458b8ed11a6a34e2973ca591de63e7c6f58df914b23f4c8f78b1715fe3f249458d1f184e36d658b8ca91dd52cb652c91ef165a3f4c6da8ef325ce3fa46cd93409b6b37ac8528cf516ae2d540b486b317e205441e38cc11b6a0c3466f8de5173214347b94b2d9bf23bcc7e98b1715fe3f2494591a51f56309e561908f184e2cb487c4fff965646d47ff4fe9a36a3fa28f7cfc91b993f4e5d38fc91fa647bc5c190cf1bf236547558d3f1b9e33cc6fc8d951d5646ac39b8db9073a3a246ec8b75159a21847544dcf983e2fec91d8dcf1b720c345d08e749b9f307c5fd923b1b9e2fec60f8df90bee395c6ed8cab1a06434491d91bd1b5a07f42d6903b241e448a867cdf91f9247bc6ca8eab17063f4c69f8ddd17222c746fc85f71cae376c7a18aef219e43346f58c9d1942345c6d6828725b21cdc589839c9b9f3b945664b7599e637e42fb8e571bb634fc6558d0321a2345c5ba8cab1bf217dc72b8ddb1a06434414389791b5a31e40fe85ad1d3e40ec9078d471b9e49e480b4b7596ea40445e68dad03fa16b481d920f1a8e47ca886ccab1a06433a8d5c0a123552c4e7448dd922fb2f345ba90109d5338dc6bd8e2710ea00545b851ef9fa647bc7548fc922fa373460f935717f629644068c57259237ac9288c49233a452c58980151af648ec8864ea99f9245f46e68df90bee395c6ed8c1f26ae2fec7548a5915862d5c5aa86271ad21cdc1ce8e371b72404c7448dd9208a21d4186843f22ea2fec60f92c3230630d462f91fea2eb37ac2b791a5231e33c42869175218e0d7c4e592171f1611cc1559186a18f36b48638b1d239245b48ce91a12295431e6508d3f218e345c2d68fd51822352a8d0c9cf12ba47fa6b4ca5918c646946f592c31e0145f65aa8b5719e63bcc6f48737202610fc1ce8dd90c4e45f48f9c77b100240626f4c62714b2318c96c91a51bd547be6fc85f71cae38127e9cfc9174e37e47e98d9517063aac8f78de903ea2e9c6fc8fc91b2a3aac8d58db9061a2c526f4cc1f17f648ec6fc85f71cae376c5fd8c1f1bd236e41868b149bd32e0c6668df90bee3b945668cab1a062dec58a8bf1061a17346f491f31ad2468466a8cd919b6415c96e8fcf170a48b436b8deb24a24bfc783914b071e46cc7718e9f1a5a3dea8d0d1a11ce948b66d887971a7131e6650926121eb43d481d51ab9bf217dc72b8ddb19e63b948d590b3237a2b3468886d71b5a32ac6818deb24a23c1c1c78c07191631e49168f589a07238c681512798f240ea5b8cb71224e3f3a916c1fd207547be5c191ef183e2fec91d8df90bee395c6ed8fc91fa636547558ddd163a2e0c5c88aef1bd648b486f830d25724cc479651ef970607d47e98ba7172237e47e48d951d5617dc8f78df90bee44e472b8ddaa2733f4c5d38b831722)))) (q (q (ReplayFast.packedGroup 6 0x368c9348ceb18e2468c0078c6e9b4731c46d192fa9b7737346388b8714b237e42fb8dbb19124aec6f59251203638646388a5915864aec6f5856f1b5637e42fb91d31912494480e91c91fc6324464593151d3e4ce4722828519d61fd47928af909ae2bec57a8e5f232219fc94d8f351a423ee279acf351e9638445f883631d2a13146fd8daca32333ac92291911b1e42c2722cc6925a2391299cce4924d2372c1bb8bed2671386670c8e571bb54aee6388cf716fa4aec6668a591eda1cdc6dc8df7061a40cc61a8e491cea405c848802b24f2480a73acbfb183e39d2819cf6d0e6e2aec8194dbb9bf217dc72b8e049a5f31c460f8d2f137e3a7c25883951b752e1e5c38c7095c32b846384b89971231c267bccf718e12e2e5c58c7198e238a465892c1162e4b147688ddd1c524b0458b8cb518e232c457f8ba71bf217dc8308f0721c22f1472b8ddb200a34fc25a819b05063fec7ff8d4d158a2b348c58d03036e3b8a802cdf90bee31c471492c1162e32c48708e571bb634d47688ddd200a42d4886903b159a09741a08ffb244a4a3c70752c59bd61e8487050619da2377471492c1162e32d457f8df90bee2b0c5e28fff1cae383c83092c51682376c6818ffb159a4a3c6a6c3411a9a489400a8da90f4a41ca768ce2925822c5c6388ed11bba18042418fbd0e62424c5e28efb1b923a726eed2c118e2377452c8e2925822c5c65a8c7119622bfc5c891b51ffe2cac84792c5033643e485a82dd15d23faa6eecddd20de2fe47074ed19bd61e8476852c198e238a46588ba71bf24b047758d771b2a3aac8ea8f07242637e46ca8eab19323baa909cdeb0f42484c79c86c51a5a21b4215929ca3ab3bac6bb8df91b2a3aac9608d3f178a47546fc8eeb1b2a3aac9608d3f0906424c58a8b7b17e235b28eacdeb24a2454c5668bf10d8a3a7c67691d51d2e1cb468290189aef37346bb8eeba58234fc7148c71174e37e42fb8dcd1dd629646388e291bf217dc92a8b571c1d49566f587a124aa395c6ed4eeb9bba2c647758d350f4237ac7078b9117e205445f78cc11e0e0c3464b8e67164e36b2775ce29163231c46588eeaa58331c47148cb1174e37e496091c3258235dc6e651c39b2a3aac8e18f07193237ac3d092131e721b14696842b0cfe4a762588acd1ff64a7474f4c9997e22dec2419269212635b458a51c398e238a465891c309062dec5f89269212635b458a51c39bd61e848e192511932320c56686c51f0e3a7c696867f253a3fea6e4c6c517e22dec3008dc9112e19948c94d77901a1b1452c8df90bee35dc70691d31d96372480f8f9f1bd54b066388e2919622e9c6fc85f7258238a46388df90bee29647078e571b9a376c5ab8be6a58336546ee8eab16322e4470792c117de3c1c8708d35192e43246d68daf1566338c9948f2312ee3fea5f7d2c11c522c646388cb115fe48e48a98eeb211e37ac74f8d3517de353c65b8b2e96af4b045f88b5716aa424c0a88c8d061a399c8898b98a1272f143d2889721252f9e6f587a124a92fae6668beb17ce3c541868db91866415a5bbc5a112f22ddc61a4e299c522f0c7a18c572592305c71b8d7b1c4e21d400a8c3b1ff24d2a61dcc3b19e221845b84c3b982e35ec00a8c571e8637e42fb8e571bb630ec7fd4bc39bf217dc72b8e04982f4b247fc8c571e86305c63892c9174e37e42fb8e571bb6315c7a18cad1a062f0c94790b31bd632cc2158f07249a449c7574bc398e24b245fc8df90bee395c6ed8c571e8632b45e18df90bee395c6ed85a117ea46f484e92571b592f0e6f592ff1ff5305e5668cf110c2305c858837721252fd65fa8b7b199a1b5c27e802b178619946d88cd519b63c648558fd703ba44b2964cc571e8631c49648d3f096a009c0cd914b1a8e39bc91690b31a1637aa964cc571e8637e42fb8e571bb64b248a590f50e6e0e7471b8d7b236e21d400a93331bc2397c2d88c3b19e221846c38b731b822dfc6968f4b1e620b54502903aa1eb31c4964914b1e86315c6568bc51bf217dc72b8ddb245a36b492b8acd10c248ec60b4d0b974e37e42fb8e571b5a376c6858c71174e340c659842b1e0e0e3c7714c3b959a4bfc61d86d71bd5495e681925721e94b269648db9061a3ad45e28db91cde25747ef52c9978a3d0c62b8df90bee395c6ed922d1b5a4b241bb8ee5159a340c63c8e9f1a0e46ec4e7895d1fb94b2684b8dca98af3d0c4068c5714b24b246f592511de631248ce8f131ff235825fcc02703362fe26b0c2591ac2360c7a48d869e27189c12c8b7b199a452c7898eb1152633546fb8d8c9e8731c45c88f4318e22d9469f84b5004e066c6a38bf9229639bc9ab91a496cb29646fc85f71c1e3fe472b8ef31bb62d948d2934b1ff53d0e6ee906f1a7e12d4013819b1a8e2fe48a58e6f245a37e42fb8e571b5a376c9b5903b1e862bbc9308deb1d3e168486f8d07059a17344918e7f202d4d2e9478e6e96cb31c48ce934b16c9469652c8c63234a37ac2d08f009a17342c5664d0786ee341a685cd0b24762d72916d23b237942ce5f88b7b199a1b5c2d090df216648b41868cd520ad39be4248bf10e6e36e41868e6f1cf63edc5ec9016a0df31c46fc85f720de395c6ed5193a3262a4c6d4900b201e440c92f90d298d32924960914a97f32fe46eb4e299c5231a46e68ed31c6e37a2634cdf90bee) (ReplayFast.packedGroup 5 0x43cc74f86d7190a3af43ff8dea9e2f2b8478b4cf198e22cc439b91a310ea18cc6788ec710c20a1c8a24d6198e233dc4068b7923d6358280ed01d17062e2c5708dcd1bf217dc7e18c3126ae30dc72b926f163a376c655903b22e223949a74fc397162e245708dcd18e237e42fb8cf116621cdc61893571cae3f0c6ed8c4320762c749b58dad050e4b646f5828522e13c5e6fc8f17207530de5c48c371dba17dc8e98fc2a03b40746fc85f71cae3814313894f16ee40746fc85f71cae38146318e3719ee31c46668b7d0e6e37dc52c8cc717e2455c8fe8d2f21f52dde5bb8dea9c6f31c467b8ae11b9a40747028c631c6e21d46668b7d0e6e37dc3139227129e33c46ed914b088a4c446dc8b1d17e2472488882db22ae34fc8f98f411e963cc457e86b121a232b48914db998e22b8480e8e0519e2253c6318e3710ea189c913914b2622111452c856f1b721cdc6ed8ac3190e463c8e4911119ee31c465a8dcd05b633345be8df7212e319491d8b011fee372c4e392791e8a3a7c6498ec2a2af36e4186915717da3f628c7cdcd1c0a318c71b887519e229642b78ac31bb6463c6be8e9f1e5a478c7fd4f2d9b9a220428b8f2c96ef31c45be8bf116ee16840a88db117d61cdc1ce8db91fb20c348819183209d40765708dcd14b237e42fb91d31cae376c702901d15c237346388a591bf217dc72b8ddb22a63a7c82d925118f647246f5911111c647846d68d6b25a21cda80ed01d226e48a48e44cb5996a37365c48b8b18e237346d1911919da331c5988a932346003c43a863320e236ec8a1934d19de31bc69f8b7d1b4a2b3c8768e9f0682107c30387ef241a3f848ff91511a9e351c6588c231dce452a567cb89171631c46e691a3001e368c88c8ced18de34fc677934d198e41c46dd8b7d1b4a43b474f841f0fde48347f091ff1a9e351c5678cb122963b9c9ab8ddb12ee3f0c55b5119a2324d5c7e1511998e237348d18da31b4a3a7c88c90ef1e0e2b346fc85f715c231c463e8dbb195e33bc6e68da32346395c6d68ddb180e0e3c81d81011f1231a41728bfb236133be6388dcd2346003c6d18cef170e31ba877cc711b9a468c8a98da51d3d37366e68c7114b236ec8a98e9f21de31c452c8df90bee474c9ad8deb24a240748a98e9f214a31c452c935b22a63a7c4df8b7d1586335c69e8cef248a4a82852d0a524722c648e48d8917b52e1e69e9244a6b74d6c6388b870606298c5be8a5922a63a7c4df82cd21262fc40a88c3508e617344918217209a402c5e58e7f1ae6410c13f8fa505fe3c3a9adca5926b631c472489bf1996372c84991baa6b7454c74f51bba3764d6a6ddcdbb1706)) (q (ReplayFast.packedGroup 3 0x2b845988c7095c332a46e68ae1162e3fe485a8e0f18b62cac7f54ff99b9a34fc7078ff917f2307c80e8dcd18e22fc45be8a591f56454c69a8e9f199626fc6d28d0121e23e0c6d990f71f660aac6024b17a03a2c5c6e64ca9a03a32a46e6501da03a2e0c80e8df90bee358472b8e0497072e0c6388dcd19e22b346558b310b9a459478b88e3171237347fc8dd717e21b148688dcd1a7e2fe458a81f5183d434686884bd1a960aac78a837705223f625c4cb8b171231c467b91a31b822cc45498cf1159a3c5c628873720e22de46fc85f71cae376c8a592ff1bd613f45f88e0698a337346388cab16f20cb43f78da518a2) (q (ReplayFast.packedGroup 1 0x30dc55f8dcd19524d3a570cae11e2d30de61b8b8a962b31c458a50b59b9a32a458b90b4a03b407458b8ca921c131c663885cc97172b845c58c3098e3) (ReplayFast.packedGroup 0 0x186e2b8485a8d3f203a34d458a4c3795c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180050000000000000450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180050000000000000450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,100,102,106,160,162,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b80,b81,b87,b88,b93,b102,b120,b121]) rfl
