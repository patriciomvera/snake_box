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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473271)) (leaf 100615985488007)) (.fork (.fork (leaf 57056031) (leaf 55040553)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 30239321546759)) (leaf 4440573)) (.fork (.fork (leaf 4374789) (leaf 4473257)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1084492905179650891422031331382)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 54843921)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4489713)) (leaf 4399639)) (.fork (leaf 138004481728715) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 50467438656)) (leaf 24740152582149)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 46173003905)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 109411541508227)) (leaf 121510330736837)) (.fork (leaf 4456905) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 67627683438643)) (leaf 124808194449539)) (.fork (.fork (leaf 99509896388629) (leaf 1188490447982663666200514658400)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4292891)) (leaf 4555235)) (.fork (leaf 935920755438411884356153589818) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 140203907735759)) (leaf 132507057627309)) (.fork (.fork (leaf 135805190037703) (leaf 4505991)) (leaf 4571535))) (.fork (.fork (.fork (leaf 4506029) (leaf 4473337)) (leaf 136904298930377)) (.fork (leaf 66527500738601) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4292929)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 58203051) (leaf 66528305913909)) (leaf 55024167))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4358445)) (leaf 30238650343447)) (.fork (leaf 655) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1208304440340565946931072008296)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 134704738771141) (leaf 53762445)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 76424849481731)) (leaf 141304224555201)) (.fork (leaf 631) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53331750363153)) (leaf 70926620958785)) (.fork (.fork (leaf 58384725) (leaf 53975463)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4571561) (leaf 15971647750865510403)) (leaf 136901614280857)) (.fork (leaf 138003407855771) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4440499)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 44964896879) (leaf 68727732084829)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 140203773255855)) (leaf 639)) (.fork (leaf 1143928535577249675705230868558) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 68725987057749)) (leaf 4407731)) (.fork (.fork (leaf 106115691372719) (leaf 70927023824991)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 56367819) (leaf 14844950634499)) (leaf 53942691)) (.fork (leaf 58399683) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 432904823479)) (leaf 468879565591)) (.fork (.fork (leaf 4489697) (leaf 4555261)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4227393) (leaf 1163730740281207899548793618518)) (leaf 436126442177)) (.fork (leaf 58384693) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4374811)) (leaf 35736342749201)) (.fork (.fork (leaf 64328477483107) (leaf 1262776220732490710621275799678)) (leaf 4342113))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 445120127705)) (leaf 4424093)) (.fork (leaf 4243835) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1247918824308831417896466317432)) (leaf 72019286728707)) (.fork (.fork (leaf 4424177) (leaf 4473303)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 124807791796355)) (leaf 4260161)) (.fork (leaf 123709890896077) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1158785629216065251710269030484)) (leaf 48934106603603)) (.fork (.fork (leaf 4571529) (leaf 51129505521691)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53221707)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522457) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 475188568873)) (leaf 58186665)) (.fork (.fork (leaf 623) (leaf 4506057)) (leaf 4325657))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 55630449)) (leaf 140200686117039)) (.fork (leaf 4210951) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 132506789388489)) (leaf 727958917284696619459513999394)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 47832447000599)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4506083) (leaf 4563499)) (leaf 74225826193411)) (.fork (leaf 136905372803273) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4538829)) (leaf 35737953558581)) (.fork (.fork (leaf 4456959) (leaf 1049843277800703140339202981928)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 762606125262424593148619816980)) (leaf 127008023060679)) (.fork (leaf 56187573) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53614971)) (leaf 29140078370853)) (.fork (.fork (leaf 4473321) (leaf 836910939368709853920291733522)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4325659) (leaf 4243741)) (leaf 101717107974313)) (.fork (leaf 1188499817268455153417153937504) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 134702322327605)) (leaf 139103053652125)) (.fork (.fork (leaf 4374801) (leaf 123710025113807)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 4440477)) (leaf 87421443301511)) (.fork (leaf 4325697) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4489647)) (leaf 53332690001951)) (.fork (.fork (leaf 140203907735727) (leaf 127005338427527)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4424089)) (leaf 123709890928845)) (.fork (leaf 130) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 47782756376)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 31339772813353) (leaf 57219891)) (leaf 4301323))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 139105067032699)) (leaf 120407194820635)) (.fork (leaf 641) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 132506252353741)) (leaf 54876693)) (.fork (.fork (leaf 132506789404841) (leaf 4571567)) (leaf 172))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 42334217674757)) (leaf 990414901474535384244131266576)) (.fork (leaf 473577759523) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 96216999387271)) (leaf 54303183)) (.fork (.fork (leaf 47834058006599) (leaf 53332555702301)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 55450203) (leaf 127007486189767)) (leaf 138004616012003)) (.fork (leaf 68727597867061) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 48934106603545)) (leaf 45501833335)) (.fork (.fork (leaf 70926889607261) (leaf 138003542139035)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4571585) (leaf 649)) (leaf 727958917284696619459446849542)) (.fork (leaf 48934106505241) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4505987)) (leaf 123709622493385)) (.fork (.fork (leaf 4424109) (leaf 4440501)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 881482221023039860632889884708)) (leaf 439079592649)) (.fork (leaf 53332690018391) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4424137)) (leaf 4497955)) (.fork (.fork (leaf 444985893593) (leaf 110512261243017)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 54352341) (leaf 123709085556937)) (leaf 52231030431771)) (.fork (leaf 85214097530891) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4342021)) (leaf 35737416605737)) (.fork (.fork (leaf 58384665) (leaf 643)) (leaf 56351433))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 45099130993)) (leaf 122608365592731)) (.fork (leaf 70927023825015) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 140200686117023)) (leaf 4309253)) (.fork (.fork (leaf 4292907) (leaf 106115288703129)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424185) (leaf 58219437)) (leaf 85218258313243)) (.fork (leaf 4473315) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 140204578791547)) (leaf 134705007239381)) (.fork (.fork (leaf 4325683) (leaf 812149115899509319876720754696)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 53598585) (leaf 55237185)) (leaf 58384685)) (.fork (leaf 99509359501333) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 42280214599)) (leaf 98)) (.fork (.fork (leaf 136905641205941) (leaf 87421711769627)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 469148033815)) (leaf 95115071070253)) (.fork (leaf 4424129) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 693292364427837482149534138376)) (leaf 54494462076)) (.fork (.fork (leaf 105014032031895) (leaf 29139004465157)) (leaf 55827081))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 140202833862863)) (leaf 114912858317001)) (.fork (leaf 123709622509721) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 70925010280481)) (leaf 136905775440087)) (.fork (.fork (leaf 53330676293663) (leaf 4456849)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4325653)) (leaf 455590388467)) (.fork (leaf 665) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 14 5 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 440556167885)) (leaf 135801968320663)) (.fork (.fork (leaf 131403384938639) (leaf 137996964618331)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4276485) (leaf 99517816152117)) (leaf 69827243532351)) (.fork (leaf 141304358969569) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 66524816023605)) (leaf 4505993)) (.fork (.fork (leaf 4210971) (leaf 132506252353737)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311307448473)) (leaf 55958169)) (.fork (leaf 53331750035473) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 116008879808643)) (leaf 615)) (.fork (.fork (leaf 120407060602907) (leaf 443777786579)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 35736342749209)) (leaf 47833655336967)) (.fork (leaf 464449839883) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1025081454921766890906921844766)) (leaf 98416693764227)) (.fork (.fork (leaf 4530727) (leaf 732911281978543932467369508872)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4538779) (leaf 53332287299657)) (leaf 452368769771)) (.fork (leaf 4424105) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 683387635040034771392100712452)) (leaf 56531679)) (.fork (.fork (leaf 55614063) (leaf 35736342732825)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 26)) (leaf 4325661)) (.fork (leaf 4473319) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 54712833)) (leaf 46732801122309)) (.fork (.fork (leaf 141304358985951) (leaf 1228113899115955198962762645616)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 43435608825863)) (leaf 64328209031237)) (.fork (leaf 53959077) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4292961)) (leaf 5014110)) (.fork (.fork (leaf 4276503) (leaf 69827109511223)) (leaf 57727649128487))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1257824460501553204927940493436)) (leaf 4342043)) (.fork (leaf 437334549187) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 127004935774343)) (leaf 56171187)) (.fork (.fork (leaf 140204578660475) (leaf 103916265447477)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 457335431929)) (leaf 671)) (.fork (leaf 121506572230797) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 38521659407)) (leaf 57449295)) (.fork (.fork (leaf 44535523156041) (leaf 125908377215173)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 673) (leaf 47830836387863)) (leaf 140202833862815)) (.fork (leaf 58022805) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4407683)) (leaf 99509627953173)) (.fork (.fork (leaf 70927023349823) (leaf 118207768879239)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4538849)) (leaf 99513654485013)) (.fork (leaf 140204578824383) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 112706183602245)) (leaf 66526426767385)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 693292363247137775041065943048)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 54696447) (leaf 136904835670185)) (leaf 67627683438675)) (.fork (leaf 4588027) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4522393)) (leaf 4522397)) (.fork (.fork (leaf 127008828317795) (leaf 85218258296859)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4374827) (leaf 53331750395921)) (leaf 53332287332425)) (.fork (leaf 4358501) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 226)) (leaf 138004481663099)) (.fork (.fork (leaf 67626206978075) (leaf 68726792429613)) (leaf 4325655))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4588003)) (leaf 4276521)) (.fork (leaf 57613155) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 135805324288227)) (leaf 128104447402121)) (.fork (.fork (leaf 55528894341157) (leaf 4309321)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 130306155323469)) (leaf 841863303177095435342177665044)) (.fork (leaf 56908557) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4571565)) (leaf 141304358985975)) (.fork (.fork (leaf 53205321) (leaf 120406926254107)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 1084509830141125496230477217846)) (leaf 985462536780692576485103419406)) (.fork (leaf 4227417) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4260111)) (leaf 70926621139049)) (.fork (.fork (leaf 139103322218653) (leaf 55531042086981)) (leaf 53746059))) (.fork (.fork (.fork (leaf 55220799) (leaf 4522395)) (leaf 4473301)) (.fork (leaf 101716973658265) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 827006209981051255601953849358)) (leaf 437603017411)) (.fork (.fork (leaf 136901614280873) (leaf 72018481422339)) (leaf 4227357))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 78624276406403)) (leaf 43432789811215)) (.fork (leaf 45636067449) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4555249)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 461496689413) (leaf 141304224768237)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4211019)) (leaf 653)) (.fork (leaf 931005867408065628105368862776) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 123709890863261)) (leaf 35736342732817)) (.fork (.fork (leaf 7194383321030331514884) (leaf 58039191)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4243717)) (leaf 629)) (.fork (leaf 123709085556881) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 141303956250849)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 464852542219) (leaf 105015105872015)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 673482905652448238364382052364)) (leaf 18144022437905)) (.fork (leaf 140204713140347) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506252353681)) (leaf 54532587)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 53332287234073)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4358523)) (leaf 4407743)) (.fork (leaf 128106594902153) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 72019286777859)) (leaf 132505178546321)) (.fork (.fork (leaf 4522423) (leaf 99517815234611)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4571543) (leaf 767577834835439091427274276902)) (leaf 4391251)) (.fork (leaf 583) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1143923699357457876775989264462)) (leaf 53331750395977)) (.fork (.fork (leaf 42334217707533) (leaf 4465183)) (leaf 4342019))) (.fork (.fork (.fork (leaf 42145980485) (leaf 127008828350631)) (leaf 461765157637)) (.fork (leaf 4407711) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 85214097530899)) (leaf 87420906365063)) (.fork (.fork (leaf 50601672770) (leaf 112705378295877)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 49796268086) (leaf 139104664461493)) (leaf 140204444672231)) (.fork (leaf 85214231748619) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1134023806189564056888371396682)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 69827243728991) (leaf 34638307581975)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 990405230067978467210733617168)) (leaf 53332555767885)) (.fork (leaf 693292364427837485998026178580) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 29139004497941)) (leaf 4587977)) (.fork (.fork (leaf 44535388905489) (leaf 713101823203226734181224775704)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 72019286745091)) (leaf 4571547)) (.fork (leaf 132506789388457) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 141304358969585)) (leaf 68726792233005)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 140202699514015)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 58384681) (leaf 140204444672215)) (leaf 39035280089091)) (.fork (leaf 52212482138) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 123709085573325)) (leaf 4588031)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 657)) (leaf 4522493))) (.fork (.fork (.fork (leaf 58384741) (leaf 140204578889967)) (leaf 119309428007063)) (.fork (leaf 101716973494325) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 70926889607277)) (leaf 4210967)) (.fork (.fork (leaf 107211712913411) (leaf 106115557138605)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4506097) (leaf 40266702889)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4432411) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 92919001391241)) (leaf 70926889607285)) (.fork (.fork (leaf 4473267) (leaf 4260113)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 141304224686305)) (leaf 4325755)) (.fork (leaf 46734143692805) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66527500738633)) (leaf 4407703)) (.fork (.fork (leaf 21441483431939) (leaf 4374849)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4407727) (leaf 438945358537)) (leaf 4407799)) (.fork (leaf 18143888236565) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 95118293082253)) (leaf 4555181)) (.fork (.fork (leaf 4571549) (leaf 841863304062557166928214392852)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 46734412161093)) (leaf 31339772813337)) (.fork (leaf 1059748007188411278803332268172) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 43354087511)) (leaf 455456154355)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4358443)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4489629) (leaf 57809787)) (leaf 4587989)) (.fork (leaf 66526426865689) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42951385169)) (leaf 645)) (.fork (.fork (leaf 141304224751841) (leaf 737863646672391243276268879882)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 67626072694811)) (leaf 85214231765019)) (.fork (leaf 4538777) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 128108474425541)) (leaf 4522421)) (.fork (.fork (leaf 130307497500845) (leaf 113810124972175)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 52642485)) (leaf 51944013910)) (.fork (leaf 120406926319643) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53332555735117)) (leaf 44535388905541)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 54499815)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 16084304263614980227)) (leaf 4571537)) (.fork (leaf 4497955) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4407707)) (leaf 86322065793051)) (.fork (.fork (leaf 118208171532423) (leaf 53025075)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4538837) (leaf 1049828770395719859609753681960)) (leaf 955748349207967563039883952259)) (.fork (leaf 53823291506) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 127008962797667)) (leaf 464718308107)) (.fork (.fork (leaf 131403384971431) (leaf 4292941)) (leaf 4309291))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 114912724066501)) (leaf 1109271653573455062324326301760)) (.fork (leaf 112711552868493) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 460154348287)) (leaf 139100905971885)) (.fork (.fork (leaf 4243837) (leaf 4440525)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4325757) (leaf 4489645)) (leaf 123709622509769)) (.fork (leaf 110511187435657) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4456951)) (leaf 57730333810761)) (.fork (.fork (leaf 44) (leaf 473711993635)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 136904835915945)) (leaf 871577492225609516479488393296)) (.fork (leaf 91818818592899) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 51132995575837)) (leaf 4538783)) (.fork (.fork (leaf 35738356211743) (leaf 48934106112023)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4227425) (leaf 466060649233)) (leaf 35737953542169)) (.fork (leaf 136905775308983) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 123709622395033)) (leaf 68725718556749)) (.fork (.fork (leaf 124802288099427) (leaf 135805726941411)) (leaf 4538755))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 46574649350)) (leaf 473443525411)) (.fork (leaf 53332287348809) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 53328528793617)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 54663675) (leaf 135804250415303)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4563499) (leaf 16408554645524209763)) (leaf 53330676293649)) (.fork (leaf 130303739076653) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 138004750229731)) (leaf 121509793849421)) (.fork (.fork (leaf 48051224604) (leaf 70926889590881)) (leaf 681))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4538831)) (leaf 4227333)) (.fork (leaf 4555201) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 58384719)) (leaf 103915460059181)) (.fork (.fork (leaf 57465681) (leaf 86322064891931)) (leaf 4268551))) (.fork (.fork (.fork (leaf 42817151055) (leaf 50064736314)) (leaf 4588001)) (.fork (leaf 4588017) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4391293)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53795217) (leaf 1129071441495734758279226654792)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4407775) (leaf 53328528744465)) (leaf 250)) (.fork (leaf 83022322917507) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4210947)) (leaf 105015105904807)) (.fork (.fork (leaf 92918464454791) (leaf 140203907735783)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 435992208065) (leaf 43431850270727)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4506031) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 55974555)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53332689936415) (leaf 4489665)) (leaf 4424073))) (.fork (.fork (.fork (leaf 4538769) (leaf 34636696870927)) (leaf 4440493)) (.fork (leaf 101715094462601) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66528440148023)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 136905372803241) (leaf 58384737)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4473305)) (leaf 4407783)) (.fork (leaf 4325729) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1138976170883411369896697168012)) (leaf 4506061)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 58384705)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 16516702610843853027)) (leaf 53332287299617)) (.fork (leaf 132505178595533) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 69825498701903)) (leaf 434515632827)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 140204310323383)) (leaf 57269049))) (.fork (.fork (.fork (leaf 56679153) (leaf 57072417)) (leaf 454248047345)) (.fork (leaf 4358441) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 70926620958809)) (leaf 139103322218701)) (.fork (.fork (leaf 4440475) (leaf 7129)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 48453926946) (leaf 461630923525)) (leaf 91819355463811)) (.fork (leaf 4555177) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(monoC true 24 7 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 54893079)) (leaf 4424161)) (.fork (.fork (leaf 140202833862871) (leaf 1064700371882249584611597336622)) (leaf 58384669))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 119311441764563)) (leaf 45631544647683)) (.fork (leaf 31339638497305) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 137997233135739)) (leaf 4210987)) (.fork (.fork (leaf 457201197817) (leaf 141303419248833)) (leaf 4325717))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 625)) (leaf 55056939)) (.fork (leaf 99517816021045) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54155709)) (leaf 4407759)) (.fork (.fork (leaf 453979579121) (leaf 99509896421429)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53286355050)) (leaf 4473241)) (.fork (leaf 1228113899115946189564484649072) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 140204578824415)) (leaf 69823350956063)) (.fork (.fork (leaf 117111747322053) (leaf 109410601984131)) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 4391269) (leaf 85221748859011)) (leaf 53331750412365)) (.fork (leaf 4432411) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 17044242358287)) (leaf 80823433846787)) (.fork (.fork (leaf 4440533) (leaf 5021876)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 55531042054213)) (leaf 4530727)) (.fork (leaf 4489725) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 56695539)) (leaf 52229017165851)) (.fork (.fork (leaf 4489679) (leaf 437468783299)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4587983) (leaf 4325753)) (leaf 131407143362735)) (.fork (leaf 16079734143533146123) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 48933972287513)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 130303739125805) (leaf 66524279119897)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 443375084243)) (leaf 469282267927)) (.fork (leaf 4424133) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1188499817268455151218130681952)) (leaf 66526426865737)) (.fork (.fork (leaf 137997233119323) (leaf 871577492225609516479219892256)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 105015105904783)) (leaf 132506789159081)) (.fork (leaf 4506001) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4473299)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 123709622493337) (leaf 1010224360840251973481320742936)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 53332690001999)) (leaf 4522491)) (.fork (leaf 136904298930329) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4440541)) (leaf 4440531)) (.fork (.fork (leaf 57662313) (leaf 56515293)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4571523) (leaf 21442020302851)) (leaf 1153833264669796396540917596242)) (.fork (leaf 48856629288) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 118210990497927)) (leaf 136905372803303)) (.fork (.fork (leaf 469013799703) (leaf 47380054034)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 57285435) (leaf 970595771292620742025836265480)) (leaf 931005867666333555936184696888)) (.fork (leaf 76425118900227) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 43891023967)) (leaf 58006419)) (.fork (.fork (leaf 112707257344069) (leaf 140204577906811)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1109271653573455062323789299776)) (leaf 1084509830362490931463398277174)) (.fork (leaf 473846227747) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 29140078338053)) (leaf 635)) (.fork (.fork (leaf 66526426882073) (leaf 1247920940039705221737177874552)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 39058595863)) (leaf 693292364427837485998026178568)) (.fork (leaf 4407767) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 119310501748873)) (leaf 53778831)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 137997098901595)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4325761) (leaf 107212249784323)) (leaf 4210959)) (.fork (leaf 105015642808479) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 452637237995)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 56548065) (leaf 4260135)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4292893) (leaf 112705378295821)) (leaf 131407277777123)) (.fork (leaf 29138736029701) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 648721082183211673325238550535)) (leaf 55253571)) (.fork (.fork (leaf 34636696870935) (leaf 931005867666333557036501762104)) (leaf 4456919))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4555241)) (leaf 599)) (.fork (leaf 58384761) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 59930430972003)) (leaf 80814775779332)) (.fork (.fork (leaf 17043571204103) (leaf 112707257475149)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 841863304062557166928214507588)) (leaf 136904835801289)) (.fork (leaf 1005271995260933923337441165334) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4309289)) (leaf 129208120270947)) (.fork (.fork (leaf 4276505) (leaf 57432909)) (leaf 58384727))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 454113813233)) (leaf 42336097181701)) (.fork (leaf 4211023) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 679)) (leaf 96217938911367)) (.fork (.fork (leaf 51407077454) (leaf 57629541)) (leaf 4506063))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4522453)) (leaf 66527500640329)) (.fork (leaf 121509793800269) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 478275953455)) (leaf 4260193)) (.fork (.fork (leaf 4522451) (leaf 585)) (leaf 4211015))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571575)) (leaf 69823350956087)) (.fork (leaf 57039645) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 99513654517813)) (leaf 4243763)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 117110136348821)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 54139323) (leaf 1109252612881106658073752371264)) (leaf 114912455172233)) (.fork (leaf 4235779) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4342045)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 113811198697607) (leaf 633)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4325695) (leaf 4227369)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4538781)) (leaf 141304358772929)) (.fork (.fork (leaf 4276601) (leaf 119311441272983)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4260137) (leaf 56154801)) (leaf 822024830477183337389646970892)) (.fork (leaf 1158785629363652716749034520660) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 673482904471784551806394269704)) (leaf 57088803)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 136904835899561)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4342099) (leaf 127005338443943)) (leaf 70926889394241)) (.fork (leaf 55530505150469) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4243797)) (leaf 4227373)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 16516641038191779955)) (leaf 55433817))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 85222151577731)) (leaf 114912724066449)) (.fork (leaf 53332555767837) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 100615985504407)) (leaf 58384717)) (.fork (.fork (leaf 4587981) (leaf 132507057823917)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 53926305) (leaf 67627817787491)) (leaf 139105067163771)) (.fork (leaf 30238247673863) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4465183)) (leaf 127008023044231)) (.fork (.fork (leaf 53330676293661) (leaf 464584073995)) (leaf 4522391))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 66524279136309)) (leaf 445254361817)) (.fork (leaf 141303956250817) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 101717107974297)) (leaf 53331750412361)) (.fork (.fork (leaf 53008689) (leaf 4407779)) (leaf 4424141))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 56875785)) (leaf 69827243728959)) (.fork (leaf 871577492225609516479488393248) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 139104933028021)) (leaf 68727329169461)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4587987)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 460020114175) (leaf 51132727140421)) (leaf 1084509830362490931464203714614)) (.fork (leaf 443643552467) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 57596769)) (leaf 57645927)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1158785629363652716749034913876)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4456857) (leaf 87421577420827)) (leaf 111610833232003)) (.fork (leaf 100617059360903) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4407687)) (leaf 114912724033613)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4268551)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 66526963769429)) (leaf 110512261111943)) (.fork (leaf 137997098901619) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 136904298930391)) (leaf 52822711)) (.fork (.fork (leaf 99515801968661) (leaf 53332287348761)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 2163392811492445440261135065858036871672676356)) (leaf 112707257376845)) (.fork (leaf 95111849844781) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 27 6 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4211027)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 53565813) (leaf 141304358904033)) (leaf 4407803))) (.fork (.fork (.fork (leaf 455724622579) (leaf 688339999733990172990103502854)) (leaf 46843117578)) (.fork (leaf 439213826761) (leaf 4260185)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4555259)) (leaf 137997233119347)) (.fork (.fork (leaf 647) (leaf 119311441666201)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 92919001325703)) (leaf 4456953)) (.fork (leaf 101716972740661) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 136905775440055)) (leaf 99517413531813)) (.fork (.fork (leaf 4571573) (leaf 18144022454287)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 118209782145159)) (leaf 673482905652376172523805573128)) (.fork (leaf 57416523) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 16084238292916330507)) (leaf 443509318355)) (.fork (.fork (leaf 99516339658901) (leaf 56924943)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 577)) (leaf 473980461859)) (.fork (leaf 48933703852101) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 112705109844037)) (leaf 4391241)) (.fork (.fork (leaf 53017886822) (leaf 121510330736797)) (leaf 4522465))) (.fork (.fork (.fork (leaf 475054334761) (leaf 451026428647)) (leaf 4456961)) (.fork (leaf 127007083520135) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4456895)) (leaf 132507192058031)) (.fork (.fork (leaf 100617059377319) (leaf 112713163448397)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4440571)) (leaf 56892171)) (.fork (leaf 136901614297269) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 85218258280459)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4292909) (leaf 4456841)) (leaf 4211007))) (.fork (.fork (.fork (leaf 4489723) (leaf 57990033)) (leaf 4456879)) (.fork (leaf 118208171548823) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 931005867666333557035696324664)) (leaf 123710025179351)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 33538661785629)) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 122) (leaf 70927023808609)) (leaf 56138415)) (.fork (leaf 4276533) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 124808731320451)) (leaf 55401045)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4366867)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 470893077275) (leaf 139103322218709)) (leaf 4358525)) (.fork (leaf 4374813) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53385567)) (leaf 688339999733990172990170652690)) (.fork (.fork (leaf 575) (leaf 1105924)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4440523) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 55073325) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 455858856691)) (leaf 457066963705)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 125909316690019)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4292897)) (leaf 58383297)) (.fork (leaf 4260169) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 441898509007)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 57105189) (leaf 4555257)) (leaf 4440451))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 990414902064898750246649167888)) (leaf 123710025162911)) (.fork (leaf 4424149) (leaf 668530540958600925356526526474))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c15081a10eaa325a660c3a517a22f3c5e58cbf100a29ec3018b0d19621c84660852e99a332d4657859111fe298406386031536326a669cc4112d61c142cf8ccb0c0e123c6698c8d1596324461f82a10342331c3aa835d192e128c19183b50bde135c15d813f19a1334e18a83fb17120c8a668c55b043d332e4a58c3f1995333e1578803185630bc4a84ccd9296332e4dc821e998f32345658bab174e0a840d08755192933266578b4516862cf46648b43167a32fc1698bfb17fe331c34e4cc994f62ff460182d30d3a1dac0634cc799421dac13a8cc594c2330e3018a9a998326c42254cbf995e0e9406388050ed6180c34e8a9b180a09d46504cbd8c96181c2478b8907f60c8a65dc9ef0d1a0b5a650ca2319422c0c58289930a5e02242674ca19916250c07f88510112264c584852e997332d46578cb90b22298430188ff018e326c54d8275011232842978b3717fe0b4a650c6f50b22298430180c711fe328265cccaf196a23fc2c880c716762d0465bc2d317f61a7265ac6f5195f08bc659c8bf04ea288c6588cb3160a2c246574cb399660bdc3e588bf06ca09d453d8089179a14ba659c0ff099e250c6458b0313262f1c5e4852f14f61afc1b287ca99632c1c5858caf957e322c4c98cad90a2250a655c31507f6123a654c487074a045c3f38ac30c46037c50080f31265329e2438c0718022b8401b8683194b1a7459b82d29947112c2974ca18d3a326c6028a9b0a5e09d40444c9d9436327264fc6bb193b1f942324c9b99362cdc59f82d317fa29ea64dc69d17f6300c1698b3914f5326623c8ba30ff1325e5d28ba9192b11e463287f899270c8c5d2896b18ce11e2648ca4d191f2764646cacb0721322e3a3861a99131d642d94c87872a16ca642c8eb0b65320e0d285b2990327742d94c7f8cde16ca63ec2a50b6531ee3f985b298f311d42d94c77807a16ca63aca8d0b6531ce38a85b298e309742d94c6f8b6610d40ef4c6d8b660b940ef4c6b8b6620e40ef4c698b6624a40ef4c678b6616dc0ef4c658b660f340ef4c638c221aa2630c2430d51317e21086a898bb017c3544c5b956e1aa262cc8350e7a16ca62bc835070216ca62ac83511a616ca629c8350ad216ca628c96d1069313e1108834989b010c41a4c4b952620d2624c8b51069311e2a38834988b210c41a4c438f0220d2620c835039e12e261fc83505aa12e261ec835094e12e261dc83514fe12e261cc835114612e261bc5b303f603a261ac5b307c203a2619c5b3003603a2618c5b315d203a2617c835107e0f22616c83509820f22615c83501de0f22614c83512620f22613ca3d0d5130961fe86a898471aa401d82e298431aa41a982e2983f1aa412d82e2983b1aa43db82e298371aa421982e298331aa403c82e2982f15640744c1582f203a2609c64901d1304613c80e8981f0f940744c0d894203a2605c0e914ea2492604c0e906862492603c0e90a522492602c0e9131e2492601c0e90c262492600c0e9048a24925ffc0e9084624925fec0e900c224925fdc0e9157224925fcc0e9108a0f225fbc0e9098a0f225fac0e901e20f225f9c0e9126e0f225f8c7690d512fbe1d186a897db23f43544beb8792163c0744be9879206d40744be7879227ac0744be587921a040744be381fa0f225f0c94107912f7e2e583c897bb0f8c1e44bdb803a0f225eccaeb07912f5e3ba83c897ab0ecc1e44bd3921a0f225e8c3c9130e00025e7c3c9047a00025e6c3c9083600025e5c3c900b600025e4c3c90e6e00025e3c3c906f600025e2c50503bd2f0e2fb81de978308740ef4bbf9522077a5dec35903bd2eee50881de97730ba40ef4bb7907a077a5dac4bd03bd2ece0ef8afb0b652ec60ef87870b652ebe1e081de975b077c50285b29757077c16d85b29753077c25785b2974f077c54385b2974b077c1a785b29747077c45585b29743077c46084b8973f077c2aa84b8973b077c4db84b8973711741714b99813a0b8a5cbca3505c52e5636582e29727169425c4b918d3612e25c7c2d109712e3641384b8971712e430c8834971312e41498834970f077c0a08924970b077c4c189249707077c30489249703077c11a892496ff2b7c1714b7d83060b8a5bdc65305c52de63ec82e296ef11641714b7585c601f43544b738d5a0b8a5b8c2e30b721aa25b7c2e303ca1aa25b6c2e3079e1aa25b5c2e300121aa25b4c2e301c21aa25b3c48905c52d962cc892496c706f44924b6193e624925afc2c712492d7640d892496b7126c4924b5981a624925abca6f12492d56558892496a71ce44924b5186fa24925a7c9250fba03a25a6c925013203a25a5c925146603a25a4c6c912492d1e492885f01d12d16492810b01d12d0e49285d901d12d0649283ed01d12cfe492802901d12cf64928ad501d12cee492839901d12ce649288ed01d12cde492858301d12cd6492852b00012cce492814d00012cc6492899100012cbe492861700012cb60b582e2965726a41714b298c720b8a593c26d05c52c963e082e2964711041714b218002020c4924b1f80021adc4924b1d8aba000258dc9bb00012c663268000962f09f40004b158fa60002589c00112c20f22588c0010be20f22587c21700012c3600088ad07912c2e000899d07912c26000862d07912c1e000843107912c16000807707912c0e0008a0d0791) (q (ReplayFast.packedGroup 6 0x36dc303866b091e13ec3b64e818f361f4273fc48f0c0d38367068a009cfb35b44b24e11994638441dd4ca39a7e328a73dcdd90f1539e62158e7787d60c1a73ac30f02aa01bc3314e7382aa01bc4e84c9f9b0e327a64eca771575327e22387c7193e050c64e4e7195de324617f817b1927324c64882ba9cbb02fc4798e5d12ad39be32c812f09ca39b63af87fc9cd7121c1d2830f1ca7394c3314e698ebe1094733c65909c939960278e639c5e1c02666cccd12260102730c2ab0101323e1fd8c8f0175397e4f8888c9cbb19644e584e502ce1d7c72c82ab05d6020272dc5970e7d39665478d530e2d395e41588a49cab29842c884ef13a2394e037893302aa211c2d584a89ca312a40aa806e9c9f0fac0be4e4d98d231bc23c8cab92d6323465586069c1f383c14c4e4b97f230bc61a81e69c9333541284e47940239163f380df0c462b0a649c233027e324c2474e4384323092720c6a11c7f2a04129874d08d232d271ecabf132538ee6da84ef0fce2b0c31180df140203cc3df82250bf218dc2638847077e16ac41584a9114a0554216806f0332198c522830f006e1dac2438a610272180c64d89b1196229ec54d82751bf60bb271cc1670102272c23f8e3792ae23ca71ac59703c138ce43b83409c6337643bd4e2f87862602716c51b027937f65f78dfc9c5734fc0ed4e2997e62fdc5fc8d5511621f0c0a981229c4f0a44712c93303da211c48f4e1d9c3a2c0c4c984cf197213bc3f38ac30c46037c50080f31265388e5d8843a997f32bc65f876b14f6300c34e4e218b622f5c16f4e1f83262d5c1474e1d9916250c07f8cb909de1f9c561862301be280407989329c37370c53d4e1994c216442778e178fce24cc56180f30c46280406f4e15978e14ba709c603100a0b4a708c2991c1f2b0c31180df1402383607989329c0f21a4139866917de35041ce870f1c0e076a6e8cdd11601382e6cd82eb130a34ec0b04e0999ca2cac67885a719c1381e1e58df903a138166f789809c070f4c0a989949c0336ac4de86951549328e6b2892299632c346518cb099370e94390840d0c062984402876b193537ae6c58dea9bff19a44914dfd8e1e07426fdcbcb179e32826fcc9f103e537de5f7834d1be637844ff4df597de0d346f98de105ad37ce5f78c6309960d344454df199d22dac5968b7f169618ac03a8111047e21546704def87862c026f6c87714c537ae0ca89169bd304f428d861e9bcf07fc4a48a6d0f5615ca6f2c3eb08d5378e4f883d29bc3298c43b8af89bbf165c2e14ddd8e1e222a6edc3411bb321dc10d4dd7843621dc2d74dd58f56265453689f112920f4c0ff8d4d0d31374e3808dd1878600526e7c3db0a3600326e6cb011b970f0c5794cc197a22f3c53d8b0d167e32c42978cc10896326c4d8876b1b8e1c826e4ca9b14f5331659b8b390d3a29ec3b58cc49b8f29843014dc5995e164427781ca9b872a6c13a4cb58396256c0db8cb4992725ac6338c6b192636dc3fc8ba317523702649c76d09f60a84335831507f6324a6e0c479064632346dfc31507f536f66db87f89b770a8418a83fb091e10543038a6712d62b8c6338db989f619ac23c4db795961d52646cc8d0341323e64780b49b6b23fc65a4caf818e32ba659c97d196536ce3a389ce9b6302b45204daf8da60c326d6c86709d136ae08a89589b5317941084da787f200ca6d2cadd0ec9368e1d088fa9b4316340d84d9f93d219f26cec2af1005366e24180c29b3329643764d978652220a6cac5110265364e20380469b232a5c38e4d8f86c222e26c6c54d02d9362e4d5863a9b1309c43e24d87888a02126c2c0f91279360e2e381f89b032b9c3b84d7f875a241a6bec9ef0d1935ee15f88149af306e464e4d7793da32726bac687193935ce15c8c9c9ae3203c64e4d6f8e8e1ef26b6cc9d08c61aa26b5cc9d01521aa2613cc27193935a62f08c9c9acf083464e4d6587ea32726b1c02f1939358656c8c9c9abf1d8464e4d5d873e32726adc8f7193935662c48c9c9aaf06bc64e4d5585e232726a9cc9d1092327a6a8cc9d01ea327a6a7cc9d03ee327a6a6cc9d07ba327a6a5cc9d002e327a6a4cc9d15ca327a6a3cc9d0ede327a6a2cc9d0756327a6a1cc9d120a327a6a0cc9d0fda1aa269fcc9d08de1aa269eca17193934ee3598c9c9a730bbc64e4d378e8e25ea69ac7470c0134ce3a3840a9a631d1c29183c89a5f1e4c64f4d2d881e327a695c04d193d34a65508c9e9a4f1c9464f4d2586d2327a691cc9f006a0b8a5bfcb7f193d348664f876705c5347e52d8c9e9a3b1bbc64f4d1b8656327a68cc885193d345e2898c9e9a2b04d464f4d1392ee327a688c5fd193d343e1148c9e9a1b102464f4d0b993a1dcc64f4d09993a0ebc64f4d079212327a682cc9f0b2a3272681cc9f0d1e3272680cc9f0582327267fcc9f102e327267ecc9d092a327a67dcc9f019a327267ccc9f14d6327267bcc9f0672327267acc9f155a3272679cc9f056a0b8a678cc9f100e0b8a5b3cb67193d33be64f82cf193933b62528c9e99d7036c64f4ce994f2327a673c707193d33961a38c9e99c7227464f4ce18e8e080a66fc6e90b0a177c3f1828d12ae059c479898508fe0202654cca90271337643f82ec99b710ec23c4cd9993a22f41fa891d0d9a335e00a8cd5878615aa648cc91191a2b2c01c85ef062a) (ReplayFast.packedGroup 6 0x3d865d68bab174e3d826dacd87135932be65782d2994b2f9c5f4864e9c3336041454dc9971633c467f8dc89c1f2f2c17685f90f7e36040e58e0f1c3226bc1dd4dc58396301c60084ef1b8a36d46524e3f81e638fa7c6cdaf1a0a33f45634e4b9b3224ac7254f8b97de317c38781d106d63e2672f81f29f0f2d2c11f4f85986230dc4454f838fc2353451d4f818fce2b0c31180df140203cc31b89a7108e21042d58d151ce53dfe54d86429efb0d047574dc9923233f40f58ce10b020c0265fcb05161a2c4c59d8b41157e32dc6508cbf0c0609d45fe8dc8997f2cec5a08cbf05a53dee52787b916e53de631485349eef361c31e4f7591362aea7b9c7e312ad3dc65b38254991f323c1914f6f8e8e08b27aecd6b1a722fc442681fe9e7b32dc79e82d29c6f02fc3f18e3699931c14212865909ca1d7c3fe8c6d16220bb409781cb0c6e38743df85f9017e23cc4ab87e3157629dc1ae8cc91eba24ca7b6cd95185630b41884f6b8a0e33f43714f479b0a3d1a6eecc5f1bb93da659d8b41196e045c3f38ac30c46037c50080f312653d9e024855102e632c42068a7a9997192c26b83b501b2091c0c88309005a19e44b8887f0ffa0bb43af8ccb09ca167c32c870508493d9607f84cf1286264c5818c8a9ec72e247b0cdbb1d8332ac6de4c97992e3b027afc5f904d532565c58d8519e22b140ab8a4f129a1df46708d051231331e27d8b81170a2e9c5d58cc7192a1b6417080bb1a52078a7aec847061e3d6e2d58e519ca2198a757cd9115662f643074cb7874a2984402876b196d3c5678a8eaf19953d666138d8b122d3d5e6168c2918c61af44454dbf975a331c6df83229eab089431b4cc3979638740e54cc5984e362c4fd4c9b981630246038c01074a326c66289b105a632c44028cc314f53d4e0398cff11bd32666368c69191b0a846468db71931391e0798e469ea339044994f4f9c9e1e0a7a6c51b07b53d2e59286c111ad3d266e889229e8f22f46514f458966353c5034f439b0a22f479a4f379b16348479b4f4190f21abc0924f3f801a0b1409e8f3a9e7b2fc46b58b4b10a617340208829109a34e40ff4f3b9b56317c164809515493ce66d58c5f059228bc5524f37928a345c30e4f359a7e248c6e88cba9e673c946e98cba9bf30f4c6fc8cba9e63366c6178c291cb22b04708ce1104353cbe4d388409e5b0a8436c4f2b835623945044f2989ae324c61e821e9e4f309c34c814f122d3c966148c2b04813c8e4cc8ed49e4335b42658c6312c93c7e19e8af718853c76613845711b2072278dc19914893c666c58c27122d39a61e1892099bb0d74738824703220c24016867912e233743fe8cd31cd132ae6328c6b08f232ac1914e2f9c5e248278bc3eb06d93c565c483229daf06547734ed39b16309c5558ed31dad3c4e6c58c270ae2025416485a3154a3c46716800c9e1f13bc6da869c9e1b0a2c785ccd515e53c264c28d3b078a1e2c00183cb067a29b416289f101d6086c46a80d51cb202941208d99034e392a783c02b0d622aca76acd8b184e15842658ed49d8f3b1c5d18dba9e0b300c60281951dce0ee4579833d093222545808d310cd2328a765c1ab1d953a0e637896b0c0e3a0c2474e73895239cc1dd4f0387d60302741cc6d1d053c0669d89850d993a0e7418ba3174a1fe41918db71c9b0fec15083149d073a0c7264eff930a397277ecd2d15f93be62bf8ef89c6738cc5314efb89f611c477cc66b11ce326277acc4112d630fc77a82009def224c51d4ef597120c8c571821f14ce3bce3cd827a9de31f8c0874eef862e002c5d74eed9296167a775cd8b122d3b9e6138ee69dd3315462c864e9dcf362c48b4ee5985230ac3d04ebf80e23afa763cec1091e10543038a6712d63b1c1914ee39b362bf2770c59703d13b7e2a588409d7f34fc34a85db1d7e013a76ecccb0b3d39be73782ec9db736b43f54ed98cb2218c1334e7f9cfe25aa76bcaab0ae53b562b98ed39c061a62732c59b1cc93b4649988470b553b3e05d8479191a1b62766c7c31aa939964b487fb1cca0172765c31f00b93b262fa83c301913b1e5718c6b1d8b13ec3fc8ec391ce11c2760c57f05420c541fd83229d5736ec32584d7076a1c14251859f06ba252c75587d09d3f366c74f4e418b8a390271fc1d31c7d3246648801e996b0a6465a4e719ce20b32649cc930ab53afe70282de992b15fc64a4ea39d46257a72aca6715c60c8a707c2250c6e131c1df882b114a10b42bb8e0f1caa0c3c3df86030bf20bb46fd8dc319813ab67568ab29d7b0bb475dc5f90f7d3ae66b68c631af22594705831b1d6f0f0c2fa4eb59aca1b344918eb391aa3ac628d8002977f36943b18bbf041d3abe1fd8e7e9d5b127471a8a089d5731a46378479064625ac335879b09f62b8c5334e6f884a39ba754ca6d0436382a753c8f308fd3a962b688629d471fe4750c8e70fdd3a7e5ce8b9f00093a7606a8e9b82a60f2a74ccd991c95383e7078cb49d2f0f0c3804e83975231a46368c6f08f21fe4741896a992f15fc238866b11ce325a74ac4fb192b11c433588e719293a4e553827b043d3a4616286dc9d1f364c3d14e8d878628c26ddcdbb06453a2e187876a9d13059c040856d055613943af4e4d9c9a0c8a743c56d09c9384643b87aa9cc31d7c7304e19996a38646598e1110513a161628a709d07))) (q (ReplayFast.packedGroup 6 0x3d763fc8933108e16ac2548155039601bc2778e6b1c76198c09c869d061e3d9c6608a9b0a323d744998cc3134e21046d881a91e793d767ae8d190176233468c8f8101753d762758d2116961ea44a28f5d1051327e5b3871302ba240421784f5193d3bae5e58f65197213bc0e54c0f9ad6342460787310176344c0f682911dd5303e6848d6b1f253cf605d884d1f2e3e0479e8d9f0676233c4148543128a339c48a831c9e7b36943a485731492365c41682670e1214342688b7b164e27327c0c637108e1f9c561862301be247c6848d151f02345c6868d3f041616c441481ed067634e47a2840508c13e666d080fb1c4634b40b34ef99df211c27cfcd6b18823004638862f067a0ee44b58cc30f7e011437485850bbe029c3a08f9506ba0d144fb8ef509f6323436c83151e2a167c53b8abb0fc6255c47980bf044a269c48980411f3e3e6479e8c0f1b4218dc1468471078a2fec5e58f65197237ec13a8bd1179e3e8405f82250c6e2f2c7b28cb91bf609d45e88bcf0afe36dc5458a0b0ff224cc42385ab095205540e5806f09de39ac71d866302721a741878f6719822a6c28c8f9c9f4319ac23c8ba30ff224cc473884704b22a2c505878d0b5612a40aa81cb00de13bc7358e3b0cc61f9c09c869d061e2b0c7b38cc10c462a6c06f8519123e3e846c58f9313f635843758d63105207b405d81010b42024c7b54fa19266348c6d0884105f23e6c3848fa116e2388c6968a1f02cd3e8631b88470fce2b0c31180df123e01ac7c08d171a1a20a40f6829f1e8d3e6e17c8b7b08522d947cd4f9d8d723e747c98d611ac620a405d810101260fda7cec6b9198602fc11289a70f7e011423f88411a420be4275842907ee00c43d48b7b1b3e27146cb8f810e12020438f8f329f27362c34c4f3d9e7a175c5698f929e7b11e43358db70ff2277c1cb8f93908202ec6b186989f333e647cf8cc30f7e011437485850bbe029c3a08c011f2a0d741a28c4112d6323418a8f15122601042cf8a7715761f8c4ab88f3017e08944d389f71dea1b64638862f067a0ee46b58f93198608944d38ef509f635ac6db866b08f2175c56988410176358c34c4f938ff2277c1cb80bb1082358c34c4f9999861efc02286e90b0a177c053874118023e541ae8345188225ac64683151e2a244c020859f14ee2aec3f1895711e602fc14689f71dea13ec638862f067a0ffc37b8f991f26089431b8ef509f62fec6fd8bd1179e2e8c23c89330cd615fc50581cb1cd638ec09c869d1ece1ae47cd870917da37727c9c7f91b6e336c3358b9b08f137766168c291bb93e5e6178c2902ce34f46ba853c99b711c46178c291b6e239c335878d08f2348c7118d0b1a5a059c69e853c9f3f36c466187bf008a1ba42c285df014e1d046008f9506ba0d14620896b191a0c5478a89130082167c53b8abb0fc6255c47980bf044a18dc23f828d13ee3bd436c84fb18e218bc19e83ff113217446b58bfb169637ec13a8bd1179e3e7c6d88cc30f7e011437485850bbe029c3a08c011f2a0d741a28c4112d6323418a8f15122601042cf8a7715761f8c4ab88f308fe02fc14689f71dea1b6427d847118e218bc19e88990f062fec6d08c0f143e059c66d82250c6e3bd427d8dfb04ea2f445e78ba308f224cc33588470afe16ac50584a902aa072c0378e6b1c76198c09c869d061e3d9c35c8cc1153614646d08db10c8e3e5c6cf85e307ee11b44ea810101021c2441488871975336e3fc8db711ce19ac3c684791a4634b45cd8cda9f3f3e647cf8cc30f7e011437485850bbe029c3a08c011f2a0d741a289f7188225ac64683151dea13ec6db866b08f2072c78a859f14ee2aec3f1895711e602fc11286371266211c2d584a902aa01bc331830f074a37ec13a8cc11536180c4028e6b0a322f3c5e881391ece348c23888e70f1a2a2c6d889a712261b64638862f067a1bdc2e88b4b185a30a45f88c5f11162e6c3878f9319b61c244208cff1e7a2dec0354f9f8ff22e8c23c89330cd6211c2bf85ab141612a40aa81cb00de39ac71d866302721a741878f670d72330454d85191f361c245f68f9f02023e727cfcdb1185e30a401883f71b2e367c7cb8e5902cd3e760ff8d3910513e6e42989d500613e6666187bf008a1ba42c285df014e1d046008f9506ba0d14620896b191a0c5478a89130082167c53b8abb0fc6255c47980bf044a18dc14689f71dea13ec638862f067a0ffc2e88d6b17f62d2c6fd8c2f18522f445e786fb1186147423c81670cd6396469e857f1b6e367c50587f91266072c7358e3b02721a747b386b915b6214c0ff8bed0e113e5e6d88c2b18523e5c2ea894f010202ec051860e9f2f30ac61485e307ee11b44ea810101020904384836310513e565fd8ba708f2330c3df80450dd216142ef80a70e822eac49987f91f2a36dc4fb866b09f63bd27cacc0117fe2ff444d834515760d743f18b430396255c34e88f3017e38ea63acd9b185e30a40a28d7511613d265f68c0117fe2ff469f8d7d197a3d242398acd123a1e0c57c833d14da225431785f31a6230946208c7518e13d266c28d3f1e6a248c7a4878b13b629b42f989b5184932f643486691e913ca626b8f29197a25aa7a4cd851a7e35f47a4891c9f2736c46918377155602ec0208d250df6388a7c8cdab1afa1a54058804f1f121a7a7c7c6b5077d) (q (ReplayFast.packedGroup 6 0x247281bccef104940d66cf8280a067367c0bf50319b0e04c2817cb4d118940b66be88d6a057367401250299b0e25d2813cd870bf540966c08878a04736bc2bd50219b3614f280fcd6b03fd40766d78830a037366c45850199b36058280bcd9b06ad40566d28748a027369446d50119b021182807cd81014940366d28572a017369456050099b3a2542803cd9d021140166c8841ca007364455950019b2209027ffcd9100b93ff66c086cc9ff736443074b11962213327fccdaf158d3fde6c3816e9feb36c422d4ff39b5e1a927f8cdaf01c93fbe6cf86909fdb369456d4feb9b0204927f4cd8106393f9e6d2820e9fcb36942f14fe39b4a0fda7f0cd9b03c53f7e6d7838c9fbb36bc3a74fdb9b2202827eccd9108bd3f5e6c88a389fab36441434fd39b2a12327e8cda50ec53f3e6d280309f9b35f41474fcb9b22195a7e4cd910fbd3f1e5c589189f8b35f44e64fc39622231a7e0cd7d0add3efe6be865a9f7b35f40c94fbb9b2a1a127dccd9510193ede6c887a09f6b36ac0274fb39afa07427d8cbb315a13cf66908f3c9e2f2d342a48d6108ce065476b88c51e2e0ee27c9cc271f253e1e5bf8f86998f366c6634f719b0a3dc2773cd611dcd3b966c88ee49e4b36447924f279b163c9a651cd85194539666cd8e589e8b36bc7a24e239b023e0a670ccf119c1348e6918e229ea736bc7a94f6b9b023daa7d7cd9b124e34142da4deb984e37aa7d6cd611dad3aae5c48eaa9f2b3e542134fab9f563eb441a898b0b653eb67d681df146e16ca7d6c4b9021a20d27d5cfab1f5a12e44a988349f5b077c04f85b29f5720d40a485b29f53364423681cd14713e9e6cd8b81170a34bc48d89269f4b366c5c08b85077a33b42da4fa3984e35847c94f9d9b560daa7d0cb671a362b127c0cd7d185a30a436a8df69d23059c4e589569e432ec46168c291be63c84748848a9f2f146c3334bbb9b021a7c00a83db0786146c2b5861f1476304c46d4f999b3627f426d8afc9e7b362c03582950c39336e6d3886098eb34ec63a4cb79962180c65b830f03953d6e61f8eda9ceb361c4404c9b8e1e2fbc65d4ca79b0e143a75dce470f7e24cc11285f90c6e3aec653884704ea04e42d58c9b095239d40e54dff9a7e36141398dfe981f01d46728c0e9b97372c4904ca79266329c4238f5b10d53d9e1e18800993f150c4ab87a50fc5303e6788b2b002233826dbc101020e049265fcbfd17fe32ec79987831c2b34c41f588949c7b365408c4f658d7e0bdc2678f6516122c1471e4f659c2a3d9278dc82b114a10b478d4f5d805a0c2464cc1911e53091c738ce7101b20ed479483151932135c7ae864a9c8339044994cd1876a128a723c9331c8e371271dce3b187a0dbc6688451043d38ee71d872b12d538ee5148cd09cd71d04660c0a719bb177c7a8c5850dd2322e645843f1ea1332e0b48f9f9f3e332c7b08cdc9ebb3d841ae4f9f9d06332a668c3e70d2e052c3a080a70bbe161437481cb191610fc0fa8a0101be188c56187e709de334413a8ebb12663904201843e991701143df84031915387670e87bf0bf22f441764cb983962f2465c4e1d83962f2470e4c8b99860bb264bc76d192e13ea75dcdfb05d92c4e5898ebb19152c4e5e782ec9b87072c5e38cb99eca13bc65c4c8b83962f1c70e4cad995a322a7b4cef91ed2180a77ccef91b862c4c5828ef49df32c347ca8a7a9deb2afc6504f959f2a3bd407489c307913bd677a892511de03a277ac00113c20f227cacf951dea000433983c89deb24941cd80e89f2b03a40c683c89c131fd4527894d1c113c566d782dc996337ec13a8bd1179e1c8454d89b1196229ea646cc4112d6323418a8f150b3e330c3df80450dd216142ef80a70e8237ec13a8c0118e218bc19e8f9506ba0d144fb8ef509f61b6453b8abb00c61f8c146895711e602fc23f82250c6e3be47cf8f5d1266211c2d584a902aa01bc33181cb061e330454d8e6b0a32089431b8933108e16ac254815500de198c0e5830f17f62f3c5e88e3b0d3a32fc77589d10fce2b0c31180df123e0f1c1ff83b91ad636dc6078db1167e362c12c8c2f18523e4c4fd8d4d1a9e357c6b086eb1ac636241dd882903da02ec2d08c9f049a339443c8d9f060622c40b34db7844a18dc49988470b5612a40aa806f1dd627443f38ac30c46037c48f8d8b11320ee42e886f31ad62aac7c989fb1a12357c6b08d63105202ec1dd8d6b169630ac6148bcb052207b46db8d371a662fb46c88517109a07fc69e81671a520c0c2bd874f1b4e202c30785630a8536de6b58b4b185630a45f8884d03fe34f40b38d29060615ec6d387f7010226643d04f5d9f3e330c3df80450dd216142ef80a70e8230047ca835d068a27dc77a84fb1df21e341e38a8b04b21ed4620896b191a0c5478a859f14ee2aec3f1895711e602fc11289a70c6e11fc087828d00c61b64638862f067a076421583ff078a17444e48bfb17963d9465c8dfb04ea2f445e788411eba330c11289a7108218dc77a84fb17f62f2c7b28cb91bf609d45e88bcf1b6e19ac23c8933108e16ac2548155039601bc2778e6b1c76198c09c869d061e3d9c6608a9b0a32336c6d880271e79336e77a84fb1b6e19ac23c8d2119b62e6c7cc4cdb9dea13ec6db866b08f230bc6148b9b19b62eec24981671f2e396405d8d9f083234642bd887d0101) (ReplayFast.packedGroup 6 0x252480f51b999e607ac7e351b799e607747e351b599ea08e439951b396d20b645415037965e27e481b51b197620c6c73e51af976202dc73e51ad97621b7473e51ab8d12032a8d4cb4b0ba2407a8d3cb4b10ae407a8d2cb4b0206407a8d1cb4b09aa407a7c1cd810f9215247c14f3991523ce2795cd3f1b0a153c7954f1d9b163c7275ccbb10d7a3ae28d0cbf51afe0c9a8cfcbf51afe04b28cecdad0339466e5b38d85085d46665b38d850f5d465e5b38d85158946566d18c330189464e58f8d7b0901464658f8d7b0cf5463e6c781289d1f2e1c747518d9b1202ba8c5cda1186218fa8c4cd7f166224ba8c3cd211b161ea28c2cd211b1601aa8c1cd211b1610a28c0cb671b0a2b128bfcb671b0a18928becd211b16093a8bdcd211b1618728bccd830f6545de6c185e89b33366461a85baa2eb362c61385a2a2e7362c61389faa2e33624125516f9b16309c0e4516d9b4630cc33f516b9af62f9c2ba51699a7e36144914e2b9b0a38aa8b3cd3f1b0a2822710cd851a7e38828b2cd851a7e0b7a8b1cd851a7e16c26fecd7d1bf9364e6168d93186e20728b0cd99166a2a228afc0690a5e264c3908ed69adf36346148d6e999724cc0f68ccb0d6a1e1271fc9331c7e07b27c7c93319963e3a72bc3bb1cae10b42bb4cb5877632d406f86229d17072c745869c9e1f3c3c0e54f1b9e36072a8aec1cb061e0e928adc1cb09de16428acc2d310521a0c28c4cb385a620a44028cb29c770b4c34181389d430c8c23c80bb0ff23a8471d811f0b2538ee4478e3a9c9b39341914f5f86460ea419a4cc186ba150c6608a7700c532461ae80411922128a668c35d09ae334264ecc9d06b939ae735834506b93a960b382671e523a927a8c16704ce3d444e5810e99bb337414681669d0f059c7948e869933326436782669de3099c7788f509ebb0bb40408f5d13ca04ba720c2ed10823d7c7204e6d85da39b40975157806e1a728aac479017619ac4384ea39d4611e2761c0bb0ff23b0c4384f2d9e5a02ea738ce710c2a150a8a9c7a50a853a9e0408ea719153bce4b58ef3043d3a06740896aa2a325ac029808ea29f26e410f4c939926087a8a6c04109ae1dda7cfc0411296244a76fcf9f1dbd2dce3e7863116e533863e784d919c1452e3e78ab4a2931f3c4534d078c520f7c68351478c52041467051458c52095a8a1c6290e75450631482a6a27f18a41324c7182a622bc6384c4382a617046214ecd82a63b32612c15309fa309289ec15315fd44ee0a989c6a273054c39651378a3607c462151358a3604846124b118a3628845884d318a36206469851338a360dca898c51b0e2144be28d87aca25b146c242512b8a36122a894c3c3064a04aa893c3c307b2310a892c3c301a234c2891c3c3051144861e1890aa23f0f0c41d4b4981ba23445a44f8781ba0cfc7c3511d81ba0c04670511b81ba29f288cc0dd0e19445e06e8248975f28fc4968baea22b28fc4d08b729a4728fc29f8d22a22728fc3855111947e0d2a6aac5bf04de3552887c5bf10ea3092817c5bf0f3240ba606c5bf0b3a3032886c5bf037634c2885c5bf035944262df8620a20f16fc15851058b7e279a881c5bf15513ec61f580231f6144061f5862f18e143fe1f5850b025543f61f5836d205d43ee1f58823181943e61f5884f162143de1f5857ca1eb0fac0d950f387d603aa878c3eb0a5943be1f5847ca1db1b841428b489f871b841b88fc2a1d71b844398b0ea1d31b841d350e78dc22632872c6e10dcd438e370865ea1c31b8421e50df8dc2161a86ec6e1105d436e37086d6a1b318cc1e88baea1af18cc00c8d06a1ab18cc1318d22a1a718cc4c48f86a1a318cc4a68ce0a19f18cc41b50cd8c661c9a865c82905660cba864c829090e1462863c82914c232ca7b2ca7b0e1210340b94f7f94f61c247bf8f64a18b21dc4cf8c70a18721dc0098c42a18321dc50c8d54a17f21dc2f98c24a17b21dc1658c0ca17721dc37f8d30a17321dc45d50b790ee12ea85ac877037d42ce43b8718a16322cc69150af82c6348a856c78d1a4542ae0768baea15316f45d750a786a2341a852c25f16e5428e21b8b72a14314e45b9509f828e3e1a84ec5251f0d426e44b8f86a13318347c350978c563e1a84ac9c11691424e0c48b48a12315945a4508f90b23382846c5d319c1422e03a8ce0a11308247d8508789ba3ec2842c15f18e1420e1aa8c70a10314ec638507f926a310a83ec4431aa941ee4b18c24a0f3104c817507780a240ba83ac1c5181941ce4fa8c0ca0e3021c588506f8d2634c2836c90314cd41ae55387d0a0d308044fb506791e602fa832c9390b55418e2438138996b2b0c65a4cad8aa232b276bc9b1195b112c6564f339b223cca64acdc919293afe6c28ebe9e4736947914ed59b4a3b526fbcd7d1bed37d66be8df49f4336147d04f319b4a3cc2783cd911e0d3bde6c08ef69c53366c7144f999a523e62786cd811aa6353c7868ed69e8336047a04f4b9afa3d2a70fcd7d1c3d41866d28ac09e0336047804efd9b363bf282fcd9d09fd41766cd8004a0b7367c06750599b3e125a82bcdab154941566d58796a0a736ac39450519b561042827cdb1046d41366d2806ca09736941c450499b2a0c42823cd9509e541166ca886ca087360452a50419b3e0b0a81fcd7d0b5140f66be89fea07735f434f50399afa)))) (q (q (ReplayFast.packedGroup 6 0x4b6476e84eb16ca3f3c37d8f62a5b74b6476e8a0b1516460c2758b651f9e1bec7b152d99dba175c1cb8f62a5af30046208c971cfe3b4476e8e378c6e327471b8224a5ab39448ae52d3964e387a968cc2d1852317c454888aa59f2f446fd8bcb23ab3d945838b0b161a4752966c01124594b2e5938b41167e1ed47e08227049a4b2667291c8a58f266495f52c59d22175473052c3a2ba3b4472852c19ac625743628f151b964a3a95ecc3f24414afe742912d185630a45e58f251ff60cb469b4f559802334c2128e6717f632c476e92bb17123d5495c92b11caa300466984251cce2fec6cf8cc3185e30a472c92bf240e47f48338acf01263dcc8fc92bd22a54afe6cf8c29185e39644b38c01196232747b99067044a18dc7688e5122ba43245168ea7225630b46148c5f02b2222a7aacd55020e47f48648c9d22ba3dcc72890671eaa3b426aaccd3084a330c66e8e912437486c64e52bd9aea0ffc73b8123227a3adc2818d6b17a2358c95e831312ba323432891b11842355295ecd63200e3c5463e865119194aee95c8c3f229e3e7a95cccc31eea39ac7b9921aa56f30bc6148d79204147262d3908a9aab355467a91c8a56b46ec57c9038a56734fc6b58bef117a46ec8d191e915f244d43f89038a56341a461f8c411de54abe821914111414ab614f9162a00f30bc6159006a557346c8cd52a98b92237482652a7980a300c85d52a5a3e22b845a28b43167a47648ab8c0518062fec77a91591c354a8e6739024a5432e24655864aa53f3d84325529d86ce113c826529b82ba1b948db8cff23354a6655f80691f2a443294bc6fb0bae42b294acd6722c54a4e80f924aa5231b5481c528f8ae245d2946cbff17fa34c28ecd0c923b232ca945c9d722c54a2642e8c8ea50f2cf45a18e8b195d4a1676f8ed0a50731ec642904aa503301c880527f99ea0f0c15e80ca997331a48394dc39dd6370c65c90baa4fb3fc47178f9ca4f7456c78790c717f6289465752798d2a3ed293bc69520ad49d613989af21923dfa939cea71ee61c1464e84251d7649c67338e60a4df2c8c5768e1ea4db3b8c82e903509620dd486e9160a06b3b8c82e84b1206949ae66a91a4a4d33a2c6574e398b92266417590011cb221ec74c4e89a2b63c3c5fd8cae9e533ca40f7877f1d11322e64580110b4e38e266fccdf19154676529919ca4cf1c6c0cf89af1aca498c1c38ca31a8a0f14932cf031ce9498e3348d65135e45a47598e18a41745749055253a4a6328a930ce551d01497e7b98ef1024e3a9a92ecd2d243d496e449823b24b33a4475352578d723f8a92acd171fd5494e87c83c4a4a334548bf524fa38a02347bd524d97e246ea832cdc720ca39449258bfb1d15492e8ae8e12a49313442269244a48f419c923922d1d21491e83380111d2149168ab8e12a47f457491f52439ace3882920cf0f22b62cdc657523f996648d4863523d9ace37fa91dd06315c2455c59b8e3aa4732c1c5859237957e457a91acb371d1539ae7ba8e6b1ee648ce8338ebaa4632a2c5cd86fb0aa642b467f9184a45f34bc8db522d965648ae676908aa4533dcc77882151d4d489e058903c9df715fc77d52258eda325c8568dc1244736e45d48dbca443324c8a6521fa0ba3bf42589160a43b3834722521ba0ce481a90cca8b0afe446c6dc8f2d004e349485852179a722fec90ace19233e480a909c87b201141ae8ee8bad17562e9c8358e811ebe319c6358ea2a3bb47745d68e54a42345745a18b3d2415483e864915917f6455a906cb8117063f9c3c88fe4a417431c6598bfb1d152e565c38b81172a155a904cb431e1e2cf45fd915b195d481e1128ebd0c6e481672991e0a40734e47fe52019962430a8fad1f51b8147fe59e8caf23e22d0c8ab8e13196239b474586371ca547f68f88b4322ae431c8648e8b196247be7288e6d23dd47ee5f98bf51c3147e65d58ba723ef3cb476791f598ca36f25e6cedf1da239445a18b3d1b8e477e8ef8e8a9eff3dfc5e687090e4205ca5e6cbc9179a32828f9d157196547c67c78f1aa3df18dc76851ed89da15248f5d03919ae38628f4cd3917e2328c7a1878b0c8e46ea8f3cd5f22d1467e52b919ea3cb357c14f829123c745a46e68f58a3c32d0c59e8cb6a3bf45745fd8e129b672d1c5a28f95049a36ca8eecbab174e15fc74a51dba3b62d145a18b3d22ba3a2c6028c0317f63bd47098e1aa3b72d1459e8dc7195e47665ff8bfd1c363bd28ebcb43168a3dfc7458dc6977736945dd4f099b22366c7844ead9b2234fc7564de7969635ac6f34cad80d214bc4c98a7b0e120acc444878f19593e6e6c58da51f3539966d58d911cc93ad66c28d3f1d6937566c58c271ba936ce55f80691b6533666c08cd89e6b361479a4ed39b4a3b4a782cd851abe3c12703cd7d1b0a381a76bc0690a5e264c53d840d1dad4756034852f13261c240248cac9e8735947a14f139b563c4a765c54f1b223b2a700cc5d1c013f1e67987cf001e3f1a8e9cb690f9e1a8c54151d199ea18a43ce87329cfb2ec40a98a511cf9473e5b480dd03aa2a0a8e6ccf3147e0f547e351cb96d228fc5018a82a03f2d2c2df82fd203d47261f584910195471e67a86e100ae1cca8e2cb690dc212ac54151c399e618cc3be8fc6a38333d431984170e6546fe5d888770a0239f28dec8771022032a8ddcb4b10ee) (q (ReplayFast.packedGroup 6 0x4e7e658915d196e43245b28d17230d4d867f68fd10d724d829cecce9212d4d369a689d2a4ef317c93b4b1596762ce43da825926363efc7b58df116294e6e6758813212d2c5658a824ca73335d4091913d1fe14d2e59e8705084a419c7b98c9d186230cc9a553978a3a3b8a9cac705084a30ac6168f731db2327461990450e9641229c7cc01271d4c0e5c18b811fcd4dce3da825926e52f366618cb11dbe3cbc5e6822520ce3dcc64e8c0126054e4e99793571da14e469958ae120c638ec8ae8c0117f639448ab938f96864d629c6ced909ee39829c5cd1b1fd54e2667192f69dcb05647725387a35e3b848ba4ee58bb64b8e9718ee4a70b310473f8c970f6a3a0c6698425185630b47df8d7b0a1a3b649c1c6950716411a9c0cd1d23013a7674e8fb6a6ff34147f453759ee6310476e8e7f192e282c5c48e4d1d06334c9ba537d99ca4dee59591c8a6f3071c7b55377964e09643da8bd117963efc7b58b1f16622c549648ed6a6eb4dd435c84c91b7a454c65587350df6323c5698fd0a6eb310476e8e7f192e282c7418cd3084a2e247268fe71fda1bec28e8cab1d2236f430589df191d4dce7df8b5d1ed54dc629383771f394dbe0c08f9ca67f310473f8c970f6a3a0c6698425185630b47df8d7b0a1a3b641c58695267e4bca9b6c20b25594dae0e3824ca6d34a147285331a0ce4b6476e8e8319a610947338b891f1e310473f8c9725ee11b46758e611d22261499853679dba310473f8c9704b2338c92a5365a0a638149565363a57a4b646208edd1cfe325c5058b891c9a4cac7e88fed26be4b3c83191570d724d866de86fb19554d7e96c8c411dba39fc64b8a8b171239345bd9183178a36f49188caaa6bb346479e91851b7a009c655535b980e4d6664e8ed126af3dcc9aac63726a7419c11253519b42172484b8ceb19b94d3e11286371da2394296ad0631da24b529a6ce5f20ad4d2e5928d97185e07f498690971b6233ac8268e111cb94ce67758c2b185240047fd8a991b4e4ce29a4ce6104494c365458b7b164a4c348c253479b42172484b8ceb1d214d166208e7f192e2a2c7268b3919622f446fd906321923d946718d1716f62c9484b91851e7a2ee476053439bda1eaa9a0c303191d4cfe37b8de5208d4cf674b8ffaa6772a6475f53399ce634548c0533795161ed45bd8b27205a2d84992917b24de4cd667e908aa6671ed4593902d264a49bc9165327a2262cf46718d1721a6461479e8bb9175d4cc66208e7f25724ac472a8e51263a2a2c998918516ee395c6b28a99264d4cc66848d191a2a323c72b895515324c82997cf611d063272996cb7b25b54cae7c78f1aa65344e44e953278bb64c82992cb1f17a22f2c59f82271dad4c8e34a9046a64330ac61492e320093efe7df8b6f1f814c7e72c8e90a63b4ae49588c41192e477473f8ed11dba18dc11290671ee632746348c6d1df54c668338f731aca10947338d9f0a060ffc72d8e77201e333c54c9318a6372c947e653199cc20e4c8a953178192355475b8e58a62b1a2c97a5313841649f2988c493261f34b485652f599c62cb484b52e995164bbc97491571c264bd48c1918716de4c3667e9096a61746145bb8ed11ce54c266368c690df64ba2983cc6d18d24c1672692fda5fa3702902ccb12602371a981d303180e481464e53039962371c7688e5126033a2c59b924aa5ff3b3c79692fd974636f297dcae122b2432497ccb3722ad4bde5968a69212d4bd69778a0b15162cb453490971f9e341467e8bc5230a36f45b892971b714ba69778a0b15163f3c35c8b651b7a460c8c38db916e233fc85652ef8bae0e5c976cdbd1b714bc66cf8cc319623bac62091e122ba32dc86492f123c2334c2128e671b3e330c6208107145a024c97692ef24e6398476e82251cfe3cbc64b8d1725b22a2c5058f63230d4bb695c92b119863bac6178c2925da3bac7228cc3188239fc3b68c9715164ba46208e7f192e057466984251cce3bac6158c2f1852419c7308f731d22327472c89671d0a4bd428b871f1ff6369c7d08e7325b64a1297ac5371e494ba611286371e5e345c79b8f3d230a4b6c1098db10bae35549398e2523ee14dc62f8d5d25d14bb676e8b89193a35549398e551ee639648338967044a3a1431b8f2f1da2345c97592ed1b4e3e842ed8e72a5e34aec95e8e7f193a325c7b9815d20ce089431b8f2f1da24bc4939853725e6032474b92ed1b4e176c7398b771f414bc66cf8c2f1852216c6aa8e5912ce44ac6ee52ef988230b461492ef1dba39fc5c48c8f07e24bb41a08ded0a6e4bc2977d1e119863bac6158c2f185232746aa8f731cb2419c4b382251d0a18dc7978ed116ee39cc29b92eea5e730b461492f198be222a977c71f20014bb66158c29200a145c7fd52eb82ba3de474a88a123094ba66ba83f124f94b9e6ed900099f72c9c70f4f9b96822c9c5bd8d211f362d0459f8b2716f634845b08b63044e460c12681510692444c67891c516e61b449724f9b9f8a1d0c3d38abd222e444c05591851f3633ec927ca27249d4b965138fcea5c73a748b252e1a5724ac48ee92d69d2b15fc2eb83971d294b7e6208e7f192e1ed45bd8fcca5bb310473f8c9715163d845bd8f8f1ca23b4431b822520ce3dcc64e92d9230a48c46848d191a2a370472b8c631b82323c3eb8d71041646fc2d78ff09ec7) (ReplayFast.packedGroup 6 0x31d46479377195637046de8d792036367c4c28bbf08da3982a02c9d5259d500e8338e6726562b8465880930d86253c8ac8e611d723a42a00cde3234d38465f88c5f185630b4614838b208e222c4109339889232329e9d3c318823b7473f8c9715164b648c15345a2ae418a718d3c31712310476e8e7f1c9a325c9bb8cab1b7a277c6e08c5d14163a0c669842526562b848318e3122ae230c2f592571db2024c34a90cb20ae3c447d14e31a7862e246208edd1cfe393464b9377195636f44ef8a0b1d06334c212932b15c230bc614906322ae1ae49b08fcf0126253c6d090cb1d223e8c7188e58a6ef1bec5cd8ad326ed2c566178c291a7a35d480d53c398823b7473f8b89257a4fdc9e153ffa7fe39329bbcd2521594d9e6388122a7d739449d24e018daa145481e9013268f377c29953f59af239f29e1d3c316964af49fa8c411dba39fc64b93c327364d1c6cf92bd1152317c5a58e8319a610946618cb11dd638049a38d9f257a22a462f93c31696310476e8e7f192e09645c48e830f3e08ec64793df22ba39449f593c318823b7473f8c9715162e24726932b15c24d9c9ae90cb16f64b3a9f5d28527da0ccc9fe8f3b210538067489067044a18dc96a8ed1259e39448ae92051c022dec9f54e019e5e4fb40ca82b70a660ccc70091731e763e747a89377001a2bcc841811b16f244cc66a84cb235e2c5473992f32096353c6a990c9183a304c60a8e19096a09fa9e7c23b1d214d0e5f788a91bba4d0c82553df9962432467193dea68f4af44548c5f27862d2c6208edd1cfe325c6618cb1268e419c11286371da239448ae920527ea4f3c83382250c6e4b549678b891dba3b44728915d188239fc64b8a8b02ba1ed4726934516f64c6c9ae829d191e4f4c75353cf9e5e4fb49e78533219240346d092f4a7a70fc49e99338a68f310473f8c9727362cb47418cd3084a30bc61493471c223a429ffc30505064bf29fbd3f71c994ff601f8d79235d38468068e111cb14fee8068e7d13294fae9e192bd18823b7473f8c9715162e24726935d27d64d129fcc99518ba35c473e5377988239fc64b939b0f6a3a0c6698425259e4c6c08d829d1db23d4420c8ea69c030ccc0cd8edd1d06310434a8e011eda25e4841539b965a4e6a98dd31b259d4f0e95e93c327ea4af49e09376a7ef26f451792fc9f03335c65d53f597de20b476e8e8318824fd436a8f81207a1e0c0f993f322014fd676e8e8317a231045e78c2d185241cc606912b1c5a37cc79c9082a7e7397c79c53d199b63e725ddc82d1afa1b545dd53dd93fa3f5a641cc83202532fe1b18cbea6ef4ef495e4dd59baa40329c2c82d11264f5e1b18f32a7e34c8c058819b1bbe40f29e1d2bd27864cac5708cb127e24f5c9e093bca7af384c71d92cf27ae4b3c6c08edd17123b4431b822520ce3a0c66984251cce310473f8c9704b222a49c28f731d06334c2128c411cfe325c995829d26ee4b2c6cf885b07d2455c74891530b9217fc79853859cc24e149678d8118823b7473f8c9715162e24726932b16f6345c9ae8f3d191e4cdc6de852122ae145496393dca70b4a149c28d9f083214847488c8f19ce4f7a9c2cedd1d062f445e792c720e64b1c006861f22e6305c80953f1a57a4f0c9958ae119624fc495e93c1277a4af29f8ce131c76456496793d71dba3b4431b822520ce3a0c669842518562f445e78c2d18be22a49f8811b1db21a5482b8333046230346f293d4a7e33b747688637044a2c9c7418cd3084a399c6208e7f192e1ed499593f120ce3b747418bd1179e2d348398f9727094fc68ab93f11152317c5938edd1da218dc11290671ee6310473f8c9701ce3a0c669842527a24a147d68d61279e00341dc8f131b3e0de411d8e2d2502454c7488f9d1c0227f46d38ed904d23f2a9f8ce6111264f3c9428b7b1f994f869f08e4ca7df132c84153ed9dba3a0c5e88bcf1dc230340ca9172a7d70cec64753e987e24f9e7ce8e631ff54f96770901f1a9a3e4a9f1cfa325094f8622b856125f94f7e68f8feaa7bb187c80953db964e0a747e653d9a58e187c80653d798823b7473f8c9715162e247268aab119a4a146478b7b26b94f563309046a7a7398c7ce53d198823b7473f8c970f6a2dec7e653cf9152317c6208fad1ac23b541dc8f1325014f367429000a79732ac24990aca7932fc442692d1278f44ac8d153c588ae158464653c39ca232c492593bd278326f45178c8ca77f357c7c953bd909a2fc462f92d1056e202480f8e5f1aa63ce473e8c8ca777089479753b99dc23e4a990c5db11264c82949ccb1249645748648d3917e2213494982b725e54ede8a986f91ea54ed67688637044a419c7b98c9d18d231b497653b39fda212c76c5233a4363b6491953b1967a4e9e7688637044a419c7b98c9d18d24e9a9d7ca8b25ee341467e9185230e2dc45e292971d814eb66929022a75702540c0837725fd4e2e5a08b3f27163dac672936aa7532d0459f825926f24df412653a798da4bba983d30726b14e968ae90c8a4371c142128cc31de23b6490d537f996245748648d17196e47849d1939f230a461c7f68b7109d62d7c08986d110ca3bbc8a086fb26fe348a9d1c15122261b447f68fd10d721bec7775323985630b40589322a743230c6208e7f192e282c7f18a8b1c9a495c5b28dbd230e173c6558cff252d))) (q (ReplayFast.packedGroup 6 0x3b747418cd3084a399c6208e7f192e282c5c48e4d1796358c7c9800d0ef62bcc8968cd52262511c76e8e83179e50745e88b891ac63e4c3bd90bd032a2bcc66a800d225a0ee49f683330a06317c9e18cd3084a399c6208e7f192e282c7268c2f18522f2c0ac86472852370484186fb059241441058f6f210e39447688637044a419c7308fb10baa367c98f5087a786310476e8e7f192e32c48ae924b25ee4c5467790c91c323ff4609815b210d44c67898f9d1b7a43141f8820b28523dbc6d086bd177e367c8988e511da218dc11292c520cd44c69e18c411dba39fc64b8cb122ba492c97b92f519de3ff48645031991e4ddca098cab1b8236f48188b8918823b7473f8e4d192e4f0c9bb8cab1b7a3704a098c5f14163a0c669842519620e2c32391af1af244c49d95031a0ae1a549d99179a7863b747418cd3084a310473f8c9725ee44c4677912f8d7a4ada9d9d24b1ca23b4431b822520ce500c9d95131941629a49cd8fcf10963d42a0ed44718be4f0c6d28c411dba39fc64b8b891d062d2c5f8942f191e4ddca10941d1b8150be5f88c5f1ac63e4c006912b285e358c7c98af31cd244847b3800d226644c48978e2d1dc21dec5f88bfb18be30fc6208bcb02b20e2c323916b237650a46a98d451a7a34e484182c90ae228ac828820b22f2047478a908720621b7c820542f9e264ce49795447a786310476e8e7f192e2a2c5c48e4d26562b84a229447288a317c9e18c411dba39fc64b8a0b1d06334c2128b891c9a2fc4996822520ce50bc996822520ce2fc45fd94452786369476e8e8319a61094733943f1ca24a149b18d9f27d22c54962543fa65a08948338bfb288a4f0c6588dc71d1650fc9f48d9f26e950fe8ae9063259e2fec6588dc71d164cb4112906717e23b747418cd3084a399c6208e7f192e1ed4730943f143e3efc748933f264950be64793771b8250ac748894f0a3a50baa23d43d044a511c9e18edd188239fc64b87b5171239349958ae12626394494292d9288638ec9678b2716f63f32989d43d044a419c62f93c318823b7473f8c970f6a3a0c669842519623bac8ae924b20c6510497b939b259e4c6c9428ce31d222de48648d751ce635a40a29312a88f323ca0992dd1ca24a149ae944316f64f4e71d92cea5bb310476e8e7f1712325c9e193771b82419c7418cd3084a399c5058e4d1962457492592f714d24e6c671942f1d2243243618eb91cc14cfe4fe922ca88b4f0c6d28edd1d06334c2128e671712310473f81590716191c0bb944517f64cb4a1f8225191e419c73086c3267e4d8c9b45445a7863b747418cd3084a310473f8c9714162e24726932b15c250f411290671db25114728928525b2510c71d92cf25ba2dec9188d9f27a632ac7f68bc51b7951169e18c411dba39fc64b87b519624574925906316722cec97b92cf19d209344b98fbea887282c53493af1f9d51069e192d918823b7473f8c971962418c70992cf14d24c32a1fcedd1d06334c2128e67265a08948338e6117f64f0c6d28edd1d06334c212933f1ca24a149b18d9f0baa50fa996cbfb2786310476e8e7f192e32c46e38cc30c6e3cbc7688e5122ba3a2c831932d259d50fe58a8e90a67f32c46e3915d1d16418c99f92cea7ab1a549ea538d9cce4e34833543da786330c65886371e5e3b4496c8e51287a29a4925543d98823b7473f8c97198632c431b8f2f1da24b5472892cf261a492a9f4cc2b1852317c9f453eb9e9a40e2a19cbed1962367c04986c3129e50cc74890671d4e089429b86371e663b441b193eaa8773b6475354399bc63e8aa1bd06717da399c6cf8b151d221754a0485371cc150d666a9202a8672fc46178c29143e4f942818e58a86332c451685d528364322a09cad313be3b027d8cd6318be3dcc2128bbf1fce36f46d182c91e263ec41c5895d28263b62a17cbbf1fa236f45698caaa85b36847e7542b9af23d5c35e912b235950a662e94279ae246faa12d3c313be3b74658924b1ca23b4431b822520ce3dcc7098c411cfe325c5058e8319a64cac5708bbf1f9e024c3ab8da30d7245648a991571f460d7c0ca86d5284743f41dc4cbfa786277c5f68bfb18823b7473f8c97141632c46e38bcb20ce3a9c11286371da239448ae8e8b24ae367c0498cbea83b3684a0e93e5235e1dec6a78f92a8434f0c5c48c411dba39fc7268c9726ee32ac6de89df17f6282c7418cd3084a4cac6588bbf1f9e024c4a786b9196e455c72890c91da234e47d186370ef608946ec9067283f501c7484f3f8e1e377479f9338a83b368437d91bb1b82354c62e91bea83731d474854139276454aa05cda10a3a46ec69e8e90a8333b747418cd3084a4f0c8339417188239fc64b8a0b17123934a0c870f20ce3dcc5f693c31dba3a0c66984251cce310473f8c9714162e24726940b162a3a44a048fe71b46132417991531db2401ca095419991e4ddc6558dbd13be1ae47e7541797da368428e8ddd282b3a4415b8d3d203d504e5df8dbca00f25748038821012e3e5c7b64b159a7a287ca068b14a8234fc476c540f9cfa469aa06d01f0a05502e8338f7327863b747418cd3084a399c6208e7f192e282c6588d9f26ea3f9c73084c92752454c02c90c8a8132fb46588bcb0baa041c7308cbf997e4322a03d3c31dba3a0c66984251cce310473f8c9714162e247268c2f1852) (q (ReplayFast.packedGroup 6 0x50f45f78e131d06334c212870f27e23b64a1686d5207a1e0c57c8ded1bba31dc6e0910126ee4a22a20d32d284236c49e18c411dba39fc64b8a0b1d06334c2128cc319623cbc94282251ca2419c8ae924b240a3dcc97b8a69273633bc6718fd11f9e3a448648d9f1b460c64a03915307fe0d7c73b8ccea87b4cb4a1e82252786310476e8e7f192e4cac570944113aa230c96790631c764cc496a5441a65a50846d893c318823b7473f8c9715162e24726932b15c251047289285288638ec9678b7b26ba48c464787d71b815106996943d044a419c7b994211b624f0c6208edd1cfe325c50587b51d06334c2128cb11dd64574925920520c6510497b8a6927364bd498d92cf250a33bc7e88fcf1d2243245bc8da30632501c739915306be4c62996d32d17da50849e18edd1d06334c2128b89188239fc7268c97286e365c461846d0bd64d846479377195636f465f93f11db150dea1b932d97f650846d893c318823b7473f8c9715162e24726932b265a3944942944513aa4b3c831915726c2323c9bb8d1919564e848c35445a65a394476e928517e23b4431b822520ce50846d893c3188239fc64b8a0b1d06334c2129445282a3b745fd93c31b4a4d8c5c4932b26be401c9a292cea74313ac6de53618fae2174646532da786457483192cf13aa4cb4112906717123b745fd8cb11b8e3a2ca108db1188239fc64b8a0b1c9a4d845f88e8319a61094a229007282b3f3c6d0851d282a4bca803cf731b3e3a0c6698425188239fc7268c971b460c6417986b922a63b646de900719564ddc6475421a7863b747418cd3084a50846cb89d5118611b42f593a1285e504476e8c4127865084a1793a111863a0c66984251cfe325c9958ae11c764b5497b939b25ea18dc67790cb044a4fb48338503283d50469678bef26a62fbc7418cd3084a310473f8c9719624574925920525ea43247d1800d1e9a326c81e8363148650eaa17cedd278650842f58d971d06334c212942f17de4d4c9e194211b2e17ac76e8c41285e2fbca0892d92742317c2e7846d118639fc64b8a0b1d06334c2128b891c9a32c48ae924b25ee4e6c97a93af1a0a43247f192971b3e3704a158e9127ae3a9aa17d3a12786508446189d518823b7473f8c9726562b84967943d20c638ec96a82252663457497a8edf2662432a9d0cedd18824f0c62f8e7f192e2e245f893a1285e3cfc7c98d4d1a9e358c64793771b821124a07542fa7422fec76e8c412786508446189d51b2e369473f8c9714162e247268e8326564b3c831915d22ae3944768942f0c6e323c11293772826419c6558e311b7a367c92b53a197e23b749e194210bd627546cb8e8319a610949d09063259e4d4ca108d97278617ac76e8c4117e227549d09063259e504423688c31d06334c2128b891cfe393464b93f11db23a9ca2393c325b22d2c76e8c412842230c6cb8e7f192e282c54593e91b3e1bf49cf5447991e4ddc65f8ec0a6a7394476893f10c6e3b649a9539fa73e3f8aa08cedd1d06334c2128cc31e5e0894a089066a7432fc45fd8edd18824f0ca108c5f08da365c7418cd3084a399c5c48e7f192e4cac8ae91571ca23b44942863725b24e841128d9f20ce39849f48c8f26ee253c6e09419a8563a42a10d4212832511c5c48edd27da140c15b8c411cfe393464b93c325ba323c9bb8cab1b7a3704a098bef0e1e37749f88da122f2509296ed4472842506476e8e8317a22f3c6b18f93001a1dec7a690bd17de1b54387903ca84350649e18c411dba39fc64b8a0b15163a0c669842517123934a108c8f26ee504c6558dc11b7a4b747288ed1250a18dc68c9443044a461ca018bc51fd94b7676e8b89188239fc72693c32842323ca099419192e330c658924b25ba510c9dd5421a832511c5f793c318823b7473f8c9714163a0c6698425171239346588c5f0e1e50847288ed1250a4fc431b92d9044a510c8338e131db250b436a903d15f207cc6f68e5f1bba415c6d082c9282e3f3aa10ccb122ba310476e8e7f192e4f0ca0c924b14d24bd4864939b240a511c3878c5f17de36947418cd3084a2e247268cc327e21b5481e8af903e637b46ec90b91cbe377463a905723163a4416490671b7a08948bc92d91e5d505e4258dbca85b2fbc9e18c411dba39fc64b8a0b1d064cac5e88bcf20e6455c89582f3285a3772a0ccedd171250647288ed10c6e08948339447286e2d2c9e18e8319a610946208e7f0e1e505ca108c5f1ac63e4c789877b191a1124a145421a842323aa0cd447286e2fec6208edd1cfe2e246588dc71d165064a2394372786310476e8e7f192e282c7418cd3084a2e24726941328664d82a0ccc8f1ac63e4c79fc00d22562fbc79f5437a786310476e8e7f192e282c5458e8319a610945c48e4d286e323c9bb9413195636f4a0c8e511da24a1431b8d19044a461c8338bc5282e3f3aa1bcbfb17de4f0c6208edd1cfe325c5058e8319a6109499594191ca23b44942863725b20894833870f27e2505c76c8fcf1fa20bcc8ab9436a8332fec6588dc71d1645745f793c318823b7473f8c9714162a2c7758e4519861c3ca0c82250c6e3cbc76892d91ec64b6c8c38b771a1a345c7398e2521920a7c7a1544798be4f0c6208edd1cfe325c5058e8319a610945c48e4d1962511ca0e93ed0a060ccc8189447283a4fb41998c5f2786) (ReplayFast.packedGroup 6 0x325c8ee931d1cfe394495d915d249648148318b2d180e32747b99067044a18dc4548df7259e50b45bd87430f4e2af48899327219239ec60f5319902633ac869536b945e26f477d4c1f980e2cb495c92b123ba15fc72a9421230a3cf47628eef0a2a1a2c01390d31e5a33ac19d8d550b923cc273dcb2d28423bac7228c2f1852342467e8d191a1a34548698f2d1c4a39cc6d088130676082c6aa8e591cf64ab29f9d1e126b137de1a68bef188230b461486d51bee40f43c181f327e64a02941c34d17de50846588c41185a30a472891e124961b5459693511bee40f43c18af91bbe393c9408ded0a66019c4459283183e02429e5ca2f137a4bb265bcc2b185232da983cdbf260d4ea66e89168a5af2d149ac4e37a6562b8471d92d5167a38da65cca8b04b21ed495c92b11caa4b7ca108bcd0e0a1094733932b19622f445e791ff240a3e3c7289393257622a465c942125be1c142128e6723fe3e3c90292b92562395462f88a91ca232c49958a8b0f6a2f345708c29166e38ec96b92cf17de4e846d888cd145e4d845bb8e57281230c46198f85056e37b46ef87ab1976402c45e871f1b3e45649d48cc29973455c8318e13165a4d44a168bef27e24b4415b88092256377c72f8cb919763ce46918db1119a4f2c5968cfd1a32425c3458ecea79746145bb8e57117a1c7c97d8cc319c64c5492a84551d9d348e5f792d11bda1eac37b90f511524d0c80693a389be4652a16d2cf16f64c6aa04d421193a3dcc83382250c6e3b429b0d183230a13ac9b053a1a74230c46199342a743508496f8705084a399c8ff92051ca232747b99067044a18dc76852d7a8422f345bd8cfaa6c334646de8f2ca6a330c464e9350a5130bcc7f64e7d988239fc9de92baa5bf4b7c73e942116964e444ea92cf17da30042f5921b1b2e4fc273ecb8925be39f46d88bfb180250845e692b9256232c46e38e5525124d8496b936128422f3473e92df25122fb46d28db117f630046208a0b274239fca04870f266250b47e88d551b3e17549eb52d78afe477496b8f2d1ca23464a0493311d1635544a78d291fa24e8c3689185230e2dc42758d23175d4f5e9eb8cc2a7432a2ca108cb11b8e36fc7268c8f260e4ddc68c8e511b82461c7458c6527413b065cd9296a6c34d8473e4c0f988239fc9b08c8ea5134a2496fce7d28422f346d88bfb180250846588dc718822e2496f8c0f278207f42e792bb1cfe4e4c64b8e4d1ca24d849988a8b1d16323c6aa8d191a52461c85684eb1d81303e5c48c41181e39fc9e092baa5bf2e246d8942116964e445fd8c011962371c62092df259e4f0495d8e7f2726325c7268e5126c24cc45458e8b191e35549ae8d191a522dc48c384eb279636f296fcb2727824b7c95d4e7d971239f28f4c8bd23d132de4499000a5e33acc6514e7d980250846208e7d1cfe2fc49de92bb25121c3c97885eb27e2486a978d2b9256239f49de8c411cfe4aec9448e55169650845e692f10e1e2fc45fd8c0128424ae49588cb11b8e34e49e38da10892287c6aa8cb70afe477496b8e951b7239445cd8d2d1a463a2c3688fcf05e64daa978d42d23ba4b5c74a92f0a6ff4e3c74552f19ca24bc49bf542d980250849988d55257650245fd8bcd265632c412c942d1ca24e3c8ab90c91a2e339c0838feaa66334f450f93c6a85b282c3878bf117f63004a108cb11b8e3a2c978942d1fcd502660094211b4214749e38d3d1aa94bc6658915d21922fc45a58c0128424bc40838a1f1aa932de60094211a724f1c50f8d550e1e2fec5a58705084a399c9958a0b196e282c60094211a724f1c50f8d55089232346d0870f18be2fc49f882c92436415c17983331fce377c2ea8c9b06c6330a65bccb722ae39447688637044a419c7b98c9d241a367ca0453c797e24f1c6ee5289a8422d2c9c88bcd259e275459392b9256239545fd8cb11b8e4a245bd87b51f994a268ee92d71d2a39447cd8e8a99871c142128e67198639849039272a85b0bcc9b5d3f1243548665cd9218a6432a649904e7da8422f3473e8c0f97f632c46e38dbf28424c1c7288e8b192e2d2c9c89337259d47d672683970bae47d273ecbed192e36fca1093070e1e317c73e8bed17f632c46e38e511d162d0459f915d02ba09646009421066618146ef8ded1936377450f8d5524b2432468b8ce7181e4dac8214e7da0ae0b2464684491bba0adc404901f1aa639f2a21cb771a2a3cf292cceeb06c622f49398e7316ee34543729180a75f21345f88de6a6a739340c0809525f94f0e6a691baa87b0a447ac542198823b7473f8b89284250f49e192b92562395464b818128824eaaa03ce4d0d8a194497e5441a6ee3702996c181012a3232a1ed43d265a4f0c76e8e8319a6109465894411b2e230c23685eb280e2fbc2e7935317de50846d893c318823b7473f8c97078e282c5458e8319a610945c48e4d185630a497b939b275e34146778cfd1fc642b48c38d9f195637046de8c770fae2f0c6ee8c8f1ff203246d38e971d6e3fec95b9258a6a74d4c9255407a786510423688c31b2e50f49968edd1d06334c2128e67188239fc64b8cc319623cbc94282251ca2419c730915d24964bdc9cd92f519de3a448648985280e0d8c4b38e851e49510676e8b8919624cb46208e7f192e39349e194211b625104a21924b1ca23b4431b822520ce))))) (q (q (q (ReplayFast.packedGroup 6 0x30c46198ebb2096419c30f8f9727294ee67289421168632747b99067044a18dc7685333a2ae3a2c728939325764ec48ff8e13164a4d440fe829d25ea330c8648d6111263b4a965cd972842300414e811b1986486c5f89421271e300462f92df25961a545bc905726660ccc6aa8a1f27c94b2e96f8eeb259639cc9dc8332a597317c7758e731e76176c9b78c8ca5d34b7c6af87b52842317ca028f93001a38b47ce92e925be1ed4a108cb1259643247df8fa31af61434006921b22563e5c70852e98bb6330a7cdcb7919f54ee66af93b8a80b50841c59404a5a750047d153a3a5724ac49d18e54a80b486c2868fbea7474ec49028e51263a508438284251cce4ec48ff8f8f240a317c45492df25f24b3c9958cb10f6a2c9c9d1942125f24b3c45493b10f6a2c9c7c7920518be4b7c94b8cc3280a00347c98d5f1cae2de496953a3a2ae384c98d935116f2395c6af8f931e2600341dc8ee11c5a43d42999057201a412c34a93a2a80b317c4548e2d1f3a3f342ed8b791cad4a5e59b87b528421c142128e6723fe4b7c97c92cf26562b8465892cb22b23efc7d1850d001a38b47cb9057272a1a548338ebb24354ec696f92d197e221349f282b725a13db65a08b3f13fa339c42d90d126f2093297cd32b20c64be49c853a79d0a0032987cc97261e3702a16d4211b4217248698ceb1aa93d5e6188c3320954b7e5c492df28422f3495c92b1196239547ab942d14162a2c3da8f5725724ac472a92df28422f349958cb1274e2cf459b92f714d23e3c6828cfd19c63db49d8935b230a461c902915725f62dc45bb9063252e395ca0293b51aca22f45e28ee51f9e11b46614f6da74e3d5c97b8ce319fa33bc9cd8a69167a2a2c3da92df28422f346588eeb1ca2457490290632192301c64e8d551ee6419c1128637280a35f45f786d51eda2fbc95c92b11caa0e5c2eb84e10e1e47dc81e8f9b18e93db69858f6d19b211b466f542da63a39448ae924b240a418c603942d1b2e27542f592cf269e486aa16cc0714d22cb495c92b11caa4c74728915d20c63a548ee857f285a301c5348b2d284232c46178c290a62444c88d90d30da234146778ceb19c63f3c7e88d552192368c18c8d9f19820d7c9848ccf1b721b1c6bc8dd9203550b6a1686d51d2a4c74728915d20c650b45f792b925624774a108c9d1ee6419c11286370afe3bac62f870f207a2be400a81f31bda37bc72f8ddd26da46148c3930b16e24ba42bf942117623bec16490571f6a21742ed8f2d1986349436190d527414ba66dc8c650d7a3b146aa8bc519d64ba47e74c1fa1364d368e59114a5d33e1c05553a189ce3f429b6ce451a1234646868d151e5a38949b68e72a85b50b49678b7b27414c265cd90b0a7431e9c55e91132742434a7cdceb700293db66be8a0b15163f449858d9f19b15016a02942ca74f3d5c96f942126562b84658924b1c2638ec9d38c071eda365c4ea85eb259e4d3c90d4f6da84232c496f924b1ca2301c9958ae11c76282c3da8f5725724ac472a8bcd1eda50845e68b2716f63f327b6d2cf17de1c3c36a903d15f237b46ec8ddd1b424d6c5c1920d1f9e367c4658db123f24fa47b68cc2a74f39447ab94210e0a10949959157274e365c4ea85eb259e2fbc9f89232a74f50845e692b9256239547ab8cb125be4cac38284251cce47fc9d38c5f141630bc6148f9b259e2fbc38793f1262e30c46348c6d1d764c247c292e920ce4ed4064851d1d221ae475b934d1fd94d3e5f793f0a69b367c72c531797de50846178c2924360bcc7e78fed1b4214746cf93171bb93db69958ae1196228b42ea915918ea3552993cc9b1f123e725a2cb4526b53d5e96f92b9256239547ab931d1ca24814603915d20c6310464b8e7f25764c9c6cb942126d6317c6fb92cf0236486c09b8695269a3db299bd11321354e8667e91849eaf4c9c6cb92df28422f343828425265632c40fe8f571ca24e4c95d93a1167a2cdc97a935b25f6455c8319337273650843828425053a4d3a99bd2cf17de4e149f88cc3042a48ca9d0d2b9256250847288c5f1516365c72a92df179a1c142128e6726562b846588c291c2638ec9d08c5f1516365c96f9421179a30ac6168b7b053a046c6619337180e486c7c78137183e198434a9185208a36c49a65337a6562b8496f8e3b1962384ca108bcd266e455a9d0d2cf1bee2fbc8ff91571f1e4e846d888cd145e4fc49b08b771cae502475d8f8520ce0adc76c8ddf042a326c38f8cc29eaf4c9c0fe815d1b2e4b7ca108bcd196230ac61491e122ba492c902906327364bd460393f3219232747ab8cb124964e6ca109205180e35548ae81fd25ea43249f9906323c2251c6cb928326a208ec9678f3102364d2a7abd2bb1eae310473f8e4d273607f45458d9728422dec14e930d26ba330c66f8db127d2323a7abd2cf17de1b5492c93f1207a486c00a82151d2e330c66f9000a69704dc90d534fa4b64d2c9a74c1fa6562b846588d091a2a345c72b932122b132e668b917aa7e7301c9f95327a5724ac472a92df28422f346588c41264e4b7ca108cb1188232e46038c1f17de37dc95d8e7f2726394462f870f24961b54596939b207a35543c18af903e637b472f8f571bba37049408da117360b2484b90571a0a36c48564c1fa8424b7c65c8c071c6e1ed45e692cf164e2dec7e653278afe) (q (ReplayFast.packedGroup 6 0x4e4497c915d167a4d6c7284e3781263faaa16d421285a301c5fd8e37259e4fd495c92b11caa4b7c6588b2727021ed455e91170afe4c74728915d249629a498c90d31aaa34146778ce3219238442818ee11f594e06a10942d180e2fec71b92cf27ea4ae49588e5525be32c47759381284250b49fa92b92562395498d93f3168a4d84a108c0717f638dc9678b271f1e4b7c6208c5f1f36317c96f9421180e2fec71b92cf164e3e3c6208fcd1f7e06545bc8e571abe3d649ca800d0ef60ee47168dd925d2282c0738b2728424cac5708cb1185e30a4323838b243625cc12685a7211648b46728d5522b239646cf818526064ec2974cf1325024ba42d3908b245a33bc8978d54a5d30604126905712e64ba27cdccc302b206547cd8b792506395c0c080951abe4a04866531ba84250b46038bfb1c6e4b3c9fa92b92562395496f8cb11dd63104728915d24964c6c9cd8a6925ee2de46aa92f519de39cc8648d5f1f5a1dec1dc8dd9225e4a0496f942118be4e549dc8f12a7034c74728924b263629a45bc819518be39cc6af8f59001a3e5c9c08b3b16722c9ca108c2b185a3efc6bd8ee5049a25cc9c19232a703330c0ac94091e264a5a708cc75225e3cb46dc8ad3261150167c98f27252f060477d4ee599d2169c9dacce1213943361dc8f589f373f3496752e98d2a48ca9d8cfd504d23302a16d42125f24fd495c92b11caa32c46e38c41285a508497c92cf164e4fd495c92b11caa4cac65887b52762508497c92cf25be4cb497453b1a40a3e3c9d892df28421c142128e6723fe3e3c90292f9259e1ed47cd8e571abe2cdc7288cb12656282c57090cd1b624eac9bb93b50d723c347f68cc301263b9454c9158a19b317c96f94211f1e481497c92cf0f6a3e6c72b8d5f1f26003471690cd18be1ed4a1092f9259e1c142129297280a0e2c7df8ebb0a1a3842866d35119854ec68ab8e13263629a49d88b7925ea395c864939519862a64772542d8afe325c98e8e7f1ca2481474592cf25be50847758c2b18522f2c62f932d285a1e9c88890cd19860564a048e7316f24e047ce833313023b848838e971f4634dc7db50e7a3761e2a9d3d3a71ff550266af85db28123e4a866d117015601948a19141157a43343a190e716822fc46008e5122ba2c9c6d294211eaa01948a08abd180250846588d3d1a7235547b690c89eab3d546d08449143e36e46aa8b9b13fa17542ab8fd51fce04ec7474f559ca2457496f8cb11dd646ec3bd8f931f46357c8648f55271639caa16d2df265a30047758f9b280a39cc6af942ca72b29a496f8a0b0f6a4b3ca108c2b185a4e547df8d7b24661a541c5904703363b847c98db127561b0c7e852338e0a1094919535182b2176c7ce4e119db2419a974d2e9164e1ed47c79421276238447c787b525be4d445f88c012842191c1c5921b2842394496b8f8f0f6a2c9c96f8fcd1f7e2de458f89731cae09346af85a71f264ccc8455351a85a357c72b8b7927b538469dc942ca5d330043da94211962371c775915d1d164e3c7cd92e91ce54ee60ac8cc2a7634b7c6af8e5716f23f32a16cc5f25be2fc47c98f13001a3234895844925e54cce3bd8cef23754e067758da70bb60fc473993811e593c3636189df1fd94b5e60092d6a7eb50849fa8f0d180e2fec71b92cf266650847868c0717f638dc96793f525be2aaca165333a576310473f92df26a650b2786cc411e1a4aec73f8c9727ea4b7c9a993329e1b4ae49588e5525be3c3498e8e51240a4f149d84f0da7ea4b7c5559332a7eb4fd495c92b11caa4b7c6208f0d28424fd46038bfb1c6e4b3c96f8cb11dd631043da93b91c224b7c55593509c234aec73f93931ca2492c98d939b16f235540ca935318be39cc8b98d5f0ef63c4c70890c49e1b325c73f92bb1e1a115c2b08efaa7eb508497c92cf25be32c46e38eeb18824fd496f8aab27454fd695d8e7f2726325c72887b522ba48147458f9b1ce64d4c6208e7f192e3a0c97453df967a4d6aa16cd97180e4b7ca108c2b185a065408d9173243600343308f970d2a411a786d421180e2fec71b92cf19624c74728924b164a45742bf8c2f18523c3455e8065285a4c648a08d5527be39640918dd90f56403480a89b50a2a4fd477d4f0d99622fec98e8e51249650846038e37259e4b7c775931b16f2065473988a918be45cc6af8f13001a1dec5798ee11df644ac7169133224214cc2658ed5285246fc7ce904b25e64ff42ed85ff182a304c60e905904fe12d478653df9b3e1e7c11d93df1e59384635e8d79237d4d46a108c0717f638dc9678b2701ce1ed496f8c5f26a24fcc7088c5f25be2c9c7c78c07284231047e68b791cae06546af91731e2600341dc8ee1250238b476a8f9d1b3e4ff46d393dd1aa9384666192831f994d4662f92df2842301c5fd8e37259e2c9c3da8cb11dd631046178c291ca24784925931b26a24e6c0ca8b791aaa45cc739877b07723b846af8dd91e26384472c52839f1e2de472b81950bb645cca04cf111f394d865a3935a9c234ff494053b98f6a50846038bfb1c6e4b3c65888a907164aec90d93931ca24ee492553958f6a4b3c9dccb3916764c6c7df8df112e60932965d1bb06814cce6cb942125f24b3c96f8705084a399c9958cb11b8e4ccca1092f9259e4b2c9028e5127264aec5a18d9728424be4967811b2772) (ReplayFast.packedGroup 6 0x410668d8b8d23014ece6a28f30a58b34442d09042a63f2fc469e8a1f23753ec64a285a1255f345c957917aa10f3ffc43d8cc0a26305748c050319afe410aa0ed0391e9a35840068f589e8736e40138f2ca5b714dc65d53eba7d600327b1c5dd17c23ffaa19cebd2823504486353bb9c462f84800542597aa40428bccb371d7a401a588c127052e2c4296ec71b1e614e7e6b082910e363d647858e18a88f2fc469c8d61184e34fc33493450f1637bc758944523762bcc2248f27210146f667a91bca6a3317c9a84de797e221344cc8de69c63049c14b90f8a43b48746d4540f9c2e36a2a0fcdc7282348748ad542f935e19a46515345935e328a803ce171e1d4d7e7068cb4a6c733b4a0ac3bd2115511662c8c53217d32fe54c91e6a86f2afc76b4e7b9a7608ec7fe535d98be0e2c7ce534b83523b12798c38f1ce93c164d78f049d273d7c74953dd82ba422c8c08d8d1b4e400a978c9af0a9219a49788e229fa733b47e953a3a0260cc480a533384d23eea7b6cc9705c23a7c7718d29191d3d5618f90f8995b2e745d090a69f7306a46de4fd3877a33843558d2f1dc54fbe62f8f9c9c031b545f7834d207a377c2998e0127de40326d4d15b195d502e8bd879122f94f4e3e48d65197950e66848d151bfe39ca91cd2391c354b463e48f8319ae40e2995cebd1ed23dfc6e38e0d1c8a456a7bfd2391efd4e4670b9208a41f3af470651f1a3e22b845a18b3d241d4a4e22491baa707310476e8e7f171230ac6148a85219a3fea5abd2b916ae4e0c728929316964e445ab93831ca23b7495c932b25a2394476e92b9128a0404942943925794b468ab9063259e26cc32292bd28724a129c8d39127264b3c4d9864525762f349e292d0a5274ae49958cb125264ae49958ae1166e17349e95293a2ae418c70993c98d824b3aa1ccc41171239fc9f092d096af4ae49958cb11b8e2d5c97c92cf28722d5c97c93c9259d50e6a1c92b9196213444298bcd25764cbc7b99067044a18dc7688e5122ba48148648d391ac24a4aa1cd1571d16432472893932576154c3e68bcd1c26358469c8bf1265a3e4c006877b1c5a46ec32384491e763232916c01124594a4e5f892b909a22f349968f93001a1dec71691bb0c8e112479d8c8ca7934ae49958cb117a22f3c45493c911524ae49958cb117a22f3c59b84d125262f347288aab271e4bec7d1877b1dc214cc7ab90bca793455c86493c91c2611345e68aab1f461dec77085331eae42f25abd2b9265632c46e38c411dba2e2473f8b572872502c5ab5439a57a154c42987cd22ae3a2c70990c91ca24a1469c8bf126a63e8c006877b1c5a46ec32384491e7632326f3cda5112634e46f3540ba5724cac6588dc728162e246208edd1cfe4fdc741932b19622f445e792d125f650e483a540ba81622a495c8b3709a24da4949540ba2ae3a2c8648e51250a113470993c99a724f225abd2b926562b849679063219645748ab8e51167e2cdc5a08b5b16ae38ec69c940b259e418c9958ae122ae2cdc71d8d392791502e95e82f9250a358476e8b89259e418c8ae8e511da218dc112906717e23a0c66984251cce310473f8c9705c220cc95c932b15c22f445e5935318be3e4c006877b1c5a46eca0586470892287c7ce9057191a37047488da910422e6c9bb8d2d1db24c3c64785eb1fa63ee447c83f1103e3b8c7308ced134a32b29c1d2b91962371c8ae8e8b20c6173496753b99f3a369c7eb50cd992e05746d383f12302347464752838bb62a64971541993fa17547eb531790fa4e2e5cc91b6a7af08ec72c541ba836323a9fac337212d4b7e299904aa5732e2495c54218daa357c38f8deb1b9e40ea95cd2b928424b7c9fa8c4117de065436a903d0f0607cc6f18e5f198a3cec0c092809c231b547d68dcf20794a5e5f781950daa40f40f98de31cbe331479d9296a69f351473a542b988239fc6e08c5f26a650aa691cd611f5a3c2c780542d917a4592917cb99245d4ae638793f4a8434fd4a1092b91b2e50b49028e512726348c95d85eb269e48ca9d8ce5b1e01348e691942da85a4fd29accc01168e4d62a16d2df1e7e50b26fccfa306c637e295cd2b9256239549d8931d1ca248149fa92df1e7e50b49fa4f9b8df6349456990d4a7634ec47cd93f517a22f3c6148bef18be3844006877b22563e1485e4e11a7ea2fbc9d88f9b1c22282c96f92b925623954a10932b19624f5c62f93f517de4ec47cd92051ca2508438284251f1e32c49958e111416096496f92b9256239549f8938b284248cc1798c5f27ea2fbc95c92b11caa4b7c3828425185e30a46d893ab262e3f3c7f68c311d763e1428e8d9f0d86032475b8e5ca7173e8c7c9917325f6357c6b185711cae3b449c586370126041c11292ff2832419a9ebd1571c2629a497a92fb1f4636c49d58fd11b3e1b0c9eb53b18e1e4fd2974c6e519294e566168c290892318c44553c7999650f66ab943c9f373e6c9fa5339a6724f1a7cdd2df1e7e50b2708d4211c22481472893931a464aea98dcd1b22fd348e9fa834d17de2f445e78c2918be348c006877b22563e1485e4d23869a2fbc9f892df15562f446208bcf22e63e4c2b88d4f1a463c846188c0d2105384696f93f51e7e50b29c0cd1d0fee4602a16d2df265a45cc7c985711a9a323422493c6a7eb50849fa942d25f2275496752f9a0c6))) (q (ReplayFast.packedGroup 6 0x2cac7b08e83193a3dcc833922d2116472442a927319be425c0b8844d297f51dc7204b6da05a2d848bd50a79b3e1bf47718d2925fd44e672a84149dcf3af46878d151c7e390432e8ee6a4472e9491154b397b63862a5bc02725d951d650f94749d8f1c6c70c4dbb9b762e947634b9d9ec23a0c64e8f7320ce38745898b9d18d63af47b48e0d1c8a456c6e390c724723bd46508b2b19ca39fc64b937d24e652dc5fd84671b5252ec7bf8bef0c8214dc7d9878303e63d347278de32966019c2338a251c82331463e8c7b297241daa59d09710aa422aa5ccbdf145552de12c8f7320ce2c4c70e915b1b8e48e477a8ce519423af47b491791e1e32bc5f894b726be19a42a794b91efe21a429b8fb327522be400a8d091abe356474b8e411c7e3c1c4a285a11b3e3fa25cecf611d0632747b990671c3a2c4c75e8f691c1a39148ad8dc7218e48e477a8ca1173a52cc5fd8da922724df4a5d9273297a3dfaa59cf611d0632747b990671626387475e8e0d1c8a456c6e3923919423bd47b491791e1e32bc5f8913926fa49cca5b935f0cd2153ca5c8f7f10d214dc7d980151bde176c7154b9d9ec23a0c64e8f7320ce2c4c70e8ebd1c1a39148ad8dc724723bd46728cf119421054a588c5918aa314c72a8b9d17422e946dd937d24e652cc5fd84671b522dfc8538d171a36390465a90090cd22db422954bd88ce190429b8bef1f6607cc6f18af90f063dcc8338ebd1c1a39145fd8da919ca2cac916908b19ba363442a92f5144a39046138deb1a9635346a794451c961af48804e4b95f237643c190f32042392c80c54bb99ca2cac360908b10aa425aa5cc54f26fa09643da8ce51656173484592c51b1a2bb471f93731f8235646cf850d22d23bc492f8e350af2127480054b78f6a2fc47b990671626387491c8ef519ca2cac6508ebd1ed248b48458cdd143e34f4a5a8f7f10d2190495a54b596f249ba89ccefb176236ea5b6ce4f078952ce7b99067162638748ad8dc72472328475e91791e1e32bc6b58bf129662fc40ae87b51ee6419c5898e1d24723bd46728b2b19e2328475e8f691a36429c916908b16da3374937917f143e34f47bf8d83234e21a489c8452a9674d7c69f86690a9e42fc3c5855f113e40248b487d51ab245c2a58c76d1cfd52be6af8e20a95b35448dd4f7da63e3df2a55c8e129523f3467d8b2524895296a529056a953214c3e69244a94f18147ce53cb97562e9c9e553af9a724ebaa52cf1122e9528e5f09004a237446c05554a184ee0be4934549f89a21134934549d9b1a422a71ec6951c79526e62f9499893e3ed275acd3b1b0208ec75a54979a024342a4ac8530f9a49a2653ce251c4e43bc7818ca6a92704040459244a923455c5128e12a547216c951548f90b63e92a46cd1f29173fac5099042a91331b46348efb1eea3e7c6378e81171239528aacbad22aa3d7a750cced1d41521e46a900ea90b39cca41cd650cd245a49788eb123fe235490154819d32405aa3fc3ef211551f66cf8f73084a0e4c2ea91531d222a5469d900ea8f72fc44269474a8f319a48b454778a923eb47858e22a8eb34e4a1a91a4a8e73c14a2391fea8e31c142128e6728da32746048c0b1dea48e4a358e6d0c6d51be7368636a47348e45868e1aa8db476c7288ed11cda18daa35cdc728ca2cf459b8ed1193a39446038e8a9d273a8c74951558afe2eac5d38ec318ca4552a34cbef069a41849a3903ca8cb519464e8b431da2519e72891dea8cb3004729924aa8c72fbc1a6945b0f0640f2765d461250e30146018ecaa8c32ffc5fe8ecba4723282804c66928912f666378c3518623764861807f1cb13a366f78e8d23ce2f645ea90089e0f153c7838ecb240150066728f5928021dec750945fa63e3a42a2ecd5f180a300c0ca92391eb2328400686691d625122798cf7507d228b48a98f9f04465152750c3bd1f4a40be88e807aa427419c7b984251cce398490984251cce39848338f731b3e40bc8a99459040e1dec8b984570ac23a82909d02515e2454c2b1902f844617fc81751dfa3be371a817cc0328b640bc2158a0f0fb6402c90985c91b31475e5c08e6723fe2ff498f91d71d222c8c42d8fd2a8af119c7ac8af31ece003489983b90ef6482472290671ee63dd48358f9f28b6454ca2c90251afe2bc471294571e62318c2b084cb1a8e46faa2dc2230bfe43f2a2ccd9f1bb242dc8338f73084a454c74c88e91d22172472e545788ce10041c790fd1dd214548624f2397e23d645798f670ef648247228bad184e3dd4834906b1f3e21344cc91bb1aa23514a2291511ebe3c8c6cf8563204a454c6bf8af11e623892a2ac5ff284550065f88f731eea28b442d8f9f1d22213478c8d3d2801508ea118f189e472fc45d58ba7109a3c8c6ea84571d45514e9c88c9d1c2e3712a28caf31eb14ea65f785370e3e4ea47d9544f9a220edc82154499abe51227aacac91ea951365f785370c8221ec81e906d9ba640026ddcc970afe105473f8dbb20da319c6358ba91d453b1e2bf8ec6a6534ca471e5449a892479aa25d16928930cb48b153c399763cd49e18af8a627317c85f4ca7994e39d405e91a0a67f337471cc4191c714c961398d5f19794dd62ff8fb3268e402aa1fc6691a7e2fbc29b86411f662be400a81f31bde37fc7158d49288a50fa58acb8f230150fe0d5802b1885) (q (ReplayFast.packedGroup 6 0x33945958abd07ae4342a7bc3970bae3bbaa7ac9991126402aa79cd7b0a1a3b641c58e3ca9e3224c80554ef9ac230c46cb89d529de522277fd0671d22399c77f8e60a9df224c76954ed8b9a34845bd8e1f205a173c5b094d91e6d50465898e1d1e3248e477a8b051efe504478c8b131c3a48e477a8ebd2722328475d94e324e653b490e944726be2de4a778b790b4e2cac3d38abd2222434467e86e5230153be9598f0f1c1a3912a76d4df1c8153ae5bd8d21165633c45828d1529ce53a481685cf16c253648bd54e996562de470f94e796f22cac6788b050f4e2af41eb90d11a02472c5cc9114a9cb00ac83f503593aa3f12795ceb11e5638840159136a69b3d640068af31d623cac710802b224d537ea6f8b7b1a420a745958cf1160a3f343d391cb17324452974c5a716562e6497454e39626387478c92391dea3af490e8ebb2722327459594e31a9e3584720940d19ba0044676908d27222c1c582934d09a243b2a71cb131c3a3c6491c8ca11dea3af475d94d71c82537c9a6540d97e234e450f940d1c154d365bd8d2127222cac6788b05269a34845958cf1160a1d0c3d38abd222647147bd8b9b05f6434467e8f3d17122eba9a6cfcd205a2bb42e794d9273e45ec67e934d211d4e7e5b09006a9b305441a491c516e5535e90e81711b224e4464e94d729b22cac6768ce10d5653843978abd02ae423490e81711b2234e49c88d81160e2c14a23939f26be38fc5bc8d0f2302538c0fe89d51a5e0c8481a54e39c3e43b2a6ccbf129b15386595801119da4342a6fc4d11e1e383472254dd912651eaa6dc4d122f5536666e8cdf28e9535e6b08bf10b4e00449398cdd19be05c4a3a4f199d7a507aa08cb051d7a5044a628f7f1d7a3c647068e44a9ab2cac6788b0505f649bc3d391cb2229534e2d38ce0a9973dac7ea8feb04d234448c44f199d7a531c5898e1d298a48e465093911d7632746728b2b1e1e36a49af85cd0cd23c6469f8bf11ad632746728b2b157a019486891411b1a169c00892c524e6337471f854f143e34f46ac91690f1642dc6ec9445218a35e4a664f19a55e2dec7208d5f1e3234fc5f88d6b193a363457685a700223efc9398cdd0a1a402450f8d3d1de21e2c71a8def0af242dc6ec9445093a42147838d7929953c666708671258a38fc1488f190522357c69f8bf11ad640243c58def288a2bcc862818122e93c66939829d1f7e35ec2868ef11e3244cc34a8a2a9e33003478c54d18f1637bca229084a55f19a42e68ce51d7a2cac67892b319f640b493792730b9e35ec5b08b5d211e338495786711c824b1482190091c7e33e41e28291222a393ca67cb6904fd533680c94cba042195474c54c7a00e53265bc8d1b19ca2cac2e694c90b9a2de468d8ce516061d0c3d3806521b644448a094c722fd532681694b516ba33843389042a98f4b148bb54c59d7a507aa61c2fb21a153062a4806708ce35949e986691bfe30741e28e4f21fa3214327521f8f6a2cb484b890f1f994ace593829d1c3d2e767b08e83193a3dcc8338e1d16262e749598ebd1ed23834722915b1b8e48e477a8ca119e22cac6dd921f17f615246d48b7f19d253047bf8bef0f9213b49e98067207232d4a0e87831c82393c87e8b771a2a3214656809119562da45cd90a0a9833d847418c9d1ee6419c7228bfb1b522c4c65094c11de9487e7b08e83193a3dcc8338b131c3a3af47068e4522b6371c91c8ca11ed22e748bc8caf17e2487c9af94c31ec23a0c64e8f7320ce4acc75e921f26be3834722915b22f232bc7878dbb15161ed45898e1d1b8e48e477a8b2b19422e7433494471c1e39041e284d116f6393c92f8ef1052e24445158d890e8a45ec6868e3ea9874f4c7bf525f823614347e2521f9ec23a0c64e8f7320ce4acc75e8e0d1c8a456c8bc8caf17e22e7469c8dbb05c22c4c70e8dc724723bd45958cf119423da490f8e0d1c8a3c3c6dd815d0f6a3d847418c9d1ee6419c5898e1d22b6371c91c8ef5165632845bc94b5245a387c8458cdd1b2e0a7408d8cfd24e6337c778925f230205c417589112002369c06a8c5f2985487e7bf87c91dce39046908b7710d24ad46d08a1f19ba00446768e9f19562e6c696921f2142472c0eb4ee79a723b9c89c4ec79ab63b1a89ccd611e4d3b9e5f8800d0ef63d348dd86471975530e72f8fb4a56736ec5ce8f611d0632747b990671c3a2c4c75e8f691c1a39148ad8dc724723bd465092b317f636a4a608f7f17de530c7b08e83193a3dcc8338ebd1c1a1f245f78467207207cc6f18fad1c824b447228bfb1b5233a45bf8cf11b763b9c6568b772272531469d922d19b953166cf8af90f922fbc6748b7f165633c46dd82e123da35246a58d4f1ad2531459582fb211553168508b69217e1c8c0258c631c964bfc66e8d291026004477154c3a7a632d2959cf611d0632747b990671d7a3834722915b22f232bc5f88b9d1a7235ac7878b131c3a371c91c8ef5165633c46508f691b761ed49598bf11a723d847418c9d1ee6419c5898e1d2472328477a8dbb29862fc469c8b2b1b761ed47b08e83193a2de49168e1f19ba365c14e811b143e49cc66f925f02e20bac800901f0939530e7bf87c910d24ad450f922d19b94ace9af8d3f0cd2511c7078e410f1637bc6909445218a318c224907b25662da47bf8b7b2142173c70f54c199d2) (ReplayFast.packedGroup 6 0x3bec63184491d7d3df672094111626387478c923919423af4434921d1ad62fbc75d8f7d26be09cca778cbd207235343c192b508924402a80c86917de34fc139866904fe157c72790bf0f0626d47d9536f9a2e2ddc8bf4f7d96ee53a26dbcce51b6e53843fa54f197de0d34426903d15f207cc8dd8de31a9a3e4c2b090c49d7f060438793e5207a46bc57c8b7d9aa646eaa74d21d272238347228f0f210e4ba493954ef98aa316469f8669288a157c22954eb9a422cac6788b0529d53ad6334827310d22fbc3878e071bfa3ad43c18e2b05523c7a746c66904e62fbc3878eb51d1a3332972cd21165633c45828f3d0d720e5c88994d90da2173c9724e8d855238aaa75cb9b0bae53aaa28cb2b19e22c1477790ab215242348e782fb16e553aea6c9184a9eb49847cf5143872e175c751526b9a7253cc426926aa69b357c9a64eb59bde005465fc8691f65418661e8ccca51321a481d4ef3833e3564a2550878c82346c5f68ce5193a14dc96d8af9002a4c7c74b8cdd29c2055c3fa91811e82369c6cf88e9210d4fae43493eb28795046a088ef328222cec38284251cce39b431b928920ce3dcca358f7f20c21c142128e671cda18dc8338f731da22cdc7878b3d193a302c604946b247232847289453169632fc75a949f0f9a3cbc70194889d6b18dc7b98ed1167a32745968705084a4ca47728b7914d2204c73994891d2219a44d78eb4997f2cf48338f73193a2cdc38284251cce39b431b946b1da2394461894531e1e2d2c7308cbf293e1f3479794891ac2224c4cc8ed2997f1c142128e671cc22cf48338f73193a31bc6058c092472328461a8c33186239b431b8ed128a633a45969329276a2de45bd8e731e5e19a46b28cbf18be176c0ac8f2b0f1638d44b3861f093a0ccc77f914329ea3c1c7ce881309ce52246cf94eaa0c318dc7688b371e1e2cf464e8c0b181251ac91c8ca11ca22cec7bf8c35186630c4a298e4519d22c0c5968b4b0e0a48fc3609329276a2de45bd8e731e5e19a48308c5f167a32746058c09247232843348b3b1efe1b046378b2d201251442ed81590f1638d4713849d066634447838f9d1b3e2aac7f594890fea29a48695061a4e6169c77290d114d20dfc55e87f511ea1eeca448fbf232622a4a658d9f07d241848a98e8d04a14a268bc94109de745e483394711ee5380e55588a91c0553ae6d88fd09c073d5c7018fa2a7634ec42815143a9c243447488d8d130a3962a73c5a727b6445e8a38064a9e705c44498e22a9ff2f7c5ed827ea8a3357ca248def28a14ca66748b2d276a3f3455e90d110aa434a9dacce9165a07f457693b4a82350448338f7328e250448338f7328a61c142128e67160a39b431b946b1efe4ca45a78b43241247fc8358ed11ad651847288e8b29fe431c69c8bf129e6399c8ff8bf10c6e3b449048b431ca23a2c8638d391ad62e1c5c08b4f02e2340c7398d3f0cd2328c3c594d1089246eaa79ce6129e62de497454f39ce634fc4d7866919461e2ca68844923754ca6a0890671ee61c142128e671cda18dc64e8c01195e3b447288e8b2652419c7b98c9d18161c142128e671cda18dca358c09247232847688dc5186e30cc5828f7f1656514ca7990671ee618dc7688dc5171231a477d8c6f186a30c43828425157a019488b94e729c2450c0558e731d2235944d78669268a1e2c71a8eb11bb20ccc46a8eff0b4e53ac7b98f7520d2395421289d510a651f47eb8da71de6317c24f8fb520a20e2c6d892891db153ae73d9488a9e753cc7b98705084a399c73686371da237147288c0b28d6302491c8ca118de30cc6188c011656514ca7581711b8a3dcc5958705084a3584a7794e91c3e39cc5be90091c6a317c2ed815906663afc7ce8ed915561434a4488531f8153ae797949f16f653ac70f8e731b2e27546b28f2b2912187ca7854f3a4e60a7495994e916f639cc7978d650cd24d141e28def1bca2bcca798fc110a63e4c5559488a653419c7b98c9d180232bc31b8ed11ca23a2c605946b181248e46508dc51c8a30dc6198b051efe2cac67894530e0a109491f8ce50b9a53247398669265233945958abd07ae4342994d4ed1e5e4ca46728b2b1abe40246f794511c4e4b1433883d719c14ca6939829d0b4e3efc6708d7b0a1a19c476c92c507161a547139329145549fe6b0943d24fe3b32a3ad11701563f3c6d893509a0705c45f88d3916563dcc7ba8b7929fa0f5c681817117e23dcc7ba8d6129ba3e7c4ea904128e9340e7978d031b2e275408d85cf1f3e3b64449884d024e46ec1a08fff1b4e3252681cb7907ae3dcc7ba8b2b1f9a41042a98e911f3e50346a794dca0832cac676914715462e642ab54fd96f22cac6788b050e861e9c55e91c507ae43446808b99222953e67508e90a8eb3a444c29474a9ff1c142128e671cda18dc768906b24122e1c5c08b43170a2d3c5958ce529fe2fc46728b0520ce3dcc38284251cce39b431b946b28c235aca2994f929fa33945958f731eea2de4a7d89b31f3e0f5c4cc8b791a3633946788b0521a2451c6708157236641043559181214a369c681905d1d220bac20c8f7ca9fb39cca7e8d3f20121e2c1e28e35288a0ccc9b79100a9ff398414e85a7228e2a8c5cc8556a9fb3cbc3228b7b29f54dbe63185db02b24dbaa7dcb2b160640b47e6811b15da464c86f908ca9f3)))) (q (q (ReplayFast.packedGroup 6 0x2e045c28d9f130a3ebc74853038c1635d480b4f7d9ee6419c8bc8ebd16263874a6292391942487475d8f7d286634e49818bed0f9221a481c92b50f0600547a684491c9e43c466a8ec729ae34e4a5654d7a2e236dc84053039ee6419c8bc8ebd243a3df4a198d391ad62c4c70e94c52472328475d8b052a263dfc5f89303243a4e447b990671d763584a23935f16f2535c9749272a6073904981935f1a7e19a49a292938f164a4ca68530396562dec54587b5260613447878e0d1c89504614e8fcc9c6305c471883c526894c0e68a902d273e45ea7becf7320ce45e475e939116263874a62923919424874582951326fa49cc7be8f7f17da190429b88691f662be498f922d19b94f7668b8ce504b22ddc92a8d9f27b93df66728f7320ce2c4c70e9179298a48e46508ebd243a2cac3da92cd19ba422ca638aed263e4d7c3c590091c8219145bd8fccaa27544c38284251cce2c1473686371efa4c0c5c4941117de3e143e48f7d166e3c3c7228b3d1cd641a438284251cce39b431b8ce9165645e47688e0d20ce3dcc43493d3193a40e47398c31186631a46378ddf22a214cc7af8b950f922fbc4349039002a335459e8e6b20d23dcc64e8c6f22a230cc6188705084a2cac6b09489268e39eca3492731d22367c4098fd2a9131f245f78869207207cc6f18fa31b62358459e8f73193a3d7c00a8cd50f0637946348ce916561c14212948929d629a493985a708da51f4670870f1c7a0ddc7618ed8972b3cbc5ca8ed11ca22cdc7878b4b14d252848a1933727412e56a44834d268e402c9398d9f04763a444098fd2a60745e48338f7328d6542aa89d4711ee6419c5898e1d1e323d5e91c8ef4a743361468a930a9d870c2c7f2884b1d463b0c5cd8d25215d434e86993a09f0b3df459e8705084a399c7368637169633a4a088f85193a45e4a298ed1186230cc728923f17de21a47ab8705084a399c4348bef167a32746748b2b011629a484e94d31cc2190429b8fb315f207cc6ef8ded1cbe54427abd489069a40f457c81f31bbe37b472f85331eae402c6cf8aab1e5e2894a8895129f0b3df47b9906722f13afe6748b7f165633c458285a71dca451c51391b32149478e13986691abe478a7bec705084a399c7368637160a50447be90671ee63dd4a35906928a6542c5c48bef1d7e2d0c5d38bab23fe3a4c76891511ca23d7c74588691d4611247c28bab174e419c7b98f751d2641a48a88f5f1d461124631886917de4c0c1a6903d15f2377c8dd8d53137a46ba981cce517562e9c8338f731eea3a4c83491511ebe3a8c8358e671f3e4c0c672886924122eac5d38b8117062fbc5958e671b164c947398b9508922fbc32092db256a07cc6a68de303023e4a5cace610b4e534c516846d223a0c2c0c3841f0f2a3f947eb8b950fee3fd2981cf2f1a2e05d4981950f1cc2534c5168e089f0b431c3e48d3925693afea088f7d20ce3dcc5f78b050e0a10947338e6d0c6e51aca859453193a30c46198dc51da221a475f87c927a640e47398ddf0a663e149a3834d209649cc5558f2f16ee4ba27c2d411160a3df48338f730e0a10947338e6d0c6e51aca858c9d1b8a2e24768886917de3afc3e4903903e6397c6f180151bde335457c8ded21661e0c7278ddf180232bc7288e8b18de3dd483491511ebe31a45e4945329123e1472894a128713e167978c271ac25074a75870f18be3e1460c8d41188a42fc0d18fb4983341fc6b78ac9093e34ec2298ffd1832098493f54eb90d22fbc3e4903903e6397c57c8ded1bbe14dca88cc6f18be3e14358907f093e1fec7da4ebfa8222c147be90671ee61c142128e671cda18dca35950b193a37147688869180232bc7288e8b186630c45f79453247e339475f8f73193a371438284251cce39b46378b8928a654440808dc50c6e3b446378f731eea41a48a88f5f18d22fbc32092db002a37bca75864117de04046728dc51c8a4fac7129503258953ae7978d1729d62ddc739866925c95446a8892729d7f52241a6903d1bbe14cc8058d9f1d7e33949928e731a36540c7a04ebf9e5e2514a8989451a2e367c6728f730e0a158c8a989151fd23afc3385513a4e6534c3389254a5cb176c71553478f92224c9a34e3d986e30cc71e534781c6402c9a39288a87350e4a758b771ce635946ff54eba9d64b947515511a9a619c467286371da228b47a08d1b1d6a39caa87ce9310d22fbc3208fb30f062be4a86cd1719ca540c8218d7f1eaa2e2c900550b8e0a1094733946123fe32746048c0b2a1348e465055079d6651f2a82cfb329cb00546ef8def1c5606aca7254d399ca2caca69550399ca2cac33883d719c13a4e5d68bab174e41a461e8c671d254c0e6728b2b1b2e14dc73085a7145a447405593029d7f339459583d719c138263388fea9efb50445898e1d1e3248e46508f7d0f922fbc75e8ebb243a34e443492b5207211243c180151c9e43c466a8ec7295a45c48808db798b2315404854ad9c9e358470c8bdf220253c662c8c5508a53df6a1994111626387478c923919423af475d8b9d1efa2e245f78869243a35ac9c88c9d1cd653c4a5681011e1e383472254ada95a2fbc992935f1a3621a46728db719ba34f498f8a1f256a1dec320943d24e638fc70492c4a95b3c3c7068e44a9e353c4830834d109a40f457c94ad288953c6a788bef29ea) (q (ReplayFast.packedGroup 6 0x39ac60381951c2237ac66290c71a1251345558537180e528ca5e9296a31339045bb8cb50cd253c471581ab0056310a746cea71d1a169c5f78ce909da2cac0ca91c9228e3384338945523113a367208b77196a09cc9e990c724f6345ca698ee520c219c46d092552916367c6608e8d069a4dd2a2ace0d23c632d40ca8bef09da4e447358c071a364ec4a2a834d28c640f466081f307d2378c812943d15e238faa2ad4a30e1e4a5a75fd32b2a26531475e8bef296a38347228c05180648e465094531ee62d3475f932b2a26531475e8bef296a3834722915b180a300c91c8ca109da4e44a298b9d0c8214dc7d98783002a07cc7278def28aa30146019239194213b43208bef0a6e3ecc0f98de3002a3a5c57c8dd90f0643cc67493911cd6514c5958c07032a4fac7d68deb1c7e431c684944d227e4cfc71c946319c23374660867111d2532a89fc537180e528ca5e9296a8ab3904a2a84ed0c822fbc29b8fb303e6397c00a8e9719aa2be46ec878321ea36446748e6b16562d3468a913f0a924b4466f8aaf29e63d544098ccd04ee4c648c985311b12461487e8db124ee45b289fd0f319d239ac59590c724f644fca7a933f1c72451c66e8813213d53d668a94f52a0640c47aa54f5a29e3e7aa2accb50cd238aca7881ab0056310a75fcea71d7e478c9748cb49d7f39049748cb527a649ec75f5189a08a431a89fcd1519d22cac5818a692762464c89f91411ef2410ca45936f143a4622a65caf1204951366748b2b2762022c8a091471fd6522c6c68d9f289a33028c9d33722f54186595827714d23b92a51d061294535466a58d5123d94ed607194f319ae4a228f1c19523c54ec60458a69213d52fe8308e811f3d52d6a898ebd17f636a47068e44a08b1f24a0e533f8b4e004499f9272a657544c6028c03298a48e46508ebd28a64e44595932b208a52d467494bb1c1a4724916908b1c8a49cc42a915b212e431c2268cdf02e252faa5ad5131d7a2fec6d48e0d1c894116a8994c51d7a3014601923919424cac5ce90451c1a52d47e98b7916f64ec465a54b5aa263af48228e0d1c8a456c9958ce9180a300ca6292391942119ca298f73272239ac5958b03169a2fec6038b9d296a431c99493b516f22dec65a8e411abe06548c98b0528b9464e75385a729a63b9486886350ce23684534881306fe2af447a8cdd1f82464ca6583e908aa3304111945517124184a7a8efb2756317c6bc93869fa73af470694531ee64ca43e6844d1c823c1465a8fd31f5a2bcc66a83b90a92119c9c88e6b02e253cc7aa914f1f3d3f4e9748ea6a9472e24a7a53b19e0a3902822d5131d7a2fec6d48e0d1c89328e70b915aa527339484554e79656539a9ddc549026e23740b8889329e6049c46a8e5b1d0a14cc800836720154f0e6af8f59284600345ef8eb123cd52d68ad8da90d82431aa89d5131e3351c47b990671626387477a8f19247150465959410aa172e648504f7d9b4e3edaa89c705084a399c736863716562c14a8987131efa514ca358ebd2a1652d49e18f7f0f922fbc9dd8dc51c8a3b4443493d3207239cc00a81f319aa378c94994b5160a3df438284251cce39b431b946b2a164f0c7bf87c92a26514c75e93bb10d22fbc81c81f31cbe2be46f68ddf0a6e5442949ce610b4e47246828cef19ee33f47638e2525d22dc45bb8f2f1ac23d6470c8d891afe3fdc33291b6a7772fbc582946b2a161f248338b2b05c21c142128e67193a2e145c091ff1a7221a481c92b5002a191c1b38a1f19aa3a5c748801119da3ebc8e48d9f277639829e1d4b51efa514c75e9067160a1c142128e671cda18dca35950b1656544c07393c3135e35949498c33186e19a465183c51d62379446a90452a261c142128e671cda18dc7be94531d7a52d49e18b0528d6542c94989af186a30c46b2922d27614116730829d0b4e472467792631ffa2a545ed8be11b3e454c7ea82691db20e2c8225293935e34fc38284251cce32748ff8d6b1a722fc4334929319454f0e582946b2a162cac0ae87b50e0a109473393c320ce1094733920923fe3b447398b79245a3a44a0692e91cc14f0e64e8c01186230d46e28ed11ce62de491693c320ce3a446c8817105d6261477f93b112ce140c6848e851cb646047118da729454f0e73091c9256633a45ca540da63e063c0b8940d1a9e3c02a5acb051efa1c142128e671cda18dca35950b28a63af4a8994b517de479413993c3180231bc7688e51247e21a4334937d2072539473053c3960a51aca8591e504e62fbc38284251cce32748ff91fd1ad64df473088690cd214dc96d94ef27861e0c2249100a3cb2fbc582946b2a162cac12c8705084a399c8f28bef20ce399c8ff91fd26fa398432092db245a517c57c51e5993a30046188c35186e31bc6e28ed11ca239cc91f88691a3633949be922d211639846c686410a6e4b6c3c18af91bda37644458e5d18c2367c90090251afe3d52a82c5372a0952d6582863728d6542ca298b2b04b21ed438284251cce3dfca348c9d180237147228ed11ca248fc672937d297639848458b9524de1734a5a92c516f639cc7128f2f0a9e4792a34ce6723fa4d1e6728b2b07ae422aa5bd2ff1a32461479e94b6a9132b5c4f190c2972b32bc7298e8a9f0b312c7da53b19b22419c74893b11dfd53469949268a95b140c72d900ea9af) (ReplayFast.packedGroup 6 0x511c9af8b7925d1531e78c8f73255e3a9c2d3906716263874a2e94c52472328475e8b2b160e2c148bc8ce529a6434455e94c726be4f6c3348671053a4e442b88d5f21264e4463685cd258a3f0471f8d7b0a1a2d747788f6b12220fa45158cc1119202cc4b78f67204d4f6e7208b7b0c8a4f6a957cf7320ce45e495794e328654abe7b990671d7a4abc7068e44a55f3c3c78c8ce51ee6419c5898e1d28ba531491c8ca11d7a4e4459594c926be4abc33485cd0ae240246af9513078a37bc6bd8bdb052e3c0c5798ef122ea31e408d90271f8238fc032914125894abe7208d2116f6535488b92aeaa2719a42b890091abe0f146f78e4f15e628ac63d9174a8bb5174a89906728e23dcaa89d51318063014a2e8ef524723af4a0f4e499c463924805546b98c635842b084cb1f461dec57991bf19aa4cae6a98e18a8bb5174a898705084a399c73686372656419c7b9946b160a40bc7bf8bef180e32747688e51180a300c91c8ca124122cf47ba945316562d345ce911528ba544c38284251cce39b431b932b20ce3dcca358b05205e3dfc6028c03247232846038c9d1da24824a2994b51ce6119c3208bef0a6e3ecc0f98de30f06393c5bb8f2f032a45cc6db818125014456730911516e22fbc23386371da2394459e8b4d16ee3cbc0ca90450b4e2fbc5d68bab174e2e1c5c08f731eea41a45958c0719ca4b24a69911d23ba3a4c355879522a2523c2ab8f5f1d22365c2368ea318be40f4a5f81811bbe4ff47005045a08a482a88ace7327a6482c9648e931d6952d6233864117de14dc7d980151bde1e0c72781f30cd238aca7881ab0056310aa2ed5130e0a10947338e6d0c6e4cac8338f7328d62c148178f7f17de301460192391942301c64e8ed11ca2482459e8f75169a5174a898705084a399c73686372656419c7b9946b160a40bc7bf8bef180a300c91c8ca108ce301c64e8ed11ca22e0459e8b8516562d34a5a95130e0a10947338e6d0c6e4cac8338f7328d62c148178f7f180a300c91c8ca108ce19045f785371f66005474b878315f2301c64e8ed12412514c7ba8b9d222a50fc67281f31bc61e0c727846724123dcc7ba90691656301c0ca91e31bd636dc7398d4d1a9e34246b1915127ba07cc6c680111d22392c35e8c70a7bb422c847915522220c848c0543f9e5e50fc0ba8b2b27ba3a4ca86543fa87e39ca88acce508ce19045f785371f66005474b8af91bb21e0c8798705084a399c7368c0720ce3dcc64e94531eea2cac6788b05222a3394233864117de14dc7d981f31bc6005474b8af91bb21e0c8798705084a399c7368637180e419c7b98c9d1eea37ac68495031d7e38e4a399456a22b3cbc6908ebf1c723a440089147211e46cc5cc9114a96b482c9688d9f130a3a4400894b4a8bb3984a2e920916564b247498eb525d239caa2ed20b27a64ba47395473a45a3a42817d5130e0a10947338e6d0c6e301c99590671ee632747688e51180a300ca359239194248245c38b81167a514c5958b05169a40bc5b88b7916f639cc797947324163394a2e8d8f1cc140bea898c072656419c7b98c9d24121c142128e671cda18dc7688b9d180a300ca35923919423944a29902f1e5e3a347398b3d169a539c905854921f2544c603932b20ce3dcc64e8f75173a1c142128e671cda18dca3592091da23014601923919423944a29902f1e5e3a34739866908ce2d3459e94e724164d141e28eb111aa38d41998549135e35945c08b83165638c47aa8ef71db2046c666855328ea3cc287cce6121f233bc9314d8f853a169c88e87950aad43e62d3829d08ce152433489af268a0f1487c8d8f1656447420f8fd51b3e4bc2a61cb2b19e22c14a6154e79a422cac6788b0519ca539ca61c7430f4e2af48e294c322293a365d58dbd167a419c5958b4d084a399ca7e94e7241641046768e911e623a342a48467170e2e047b98f75277605c45d394a31f3e36e46bc86bd1c16453c7aa83fe9d1b4ba47304f3193aa154c7e65041a9fa2e1c5c090671ee63dd45a68e6729f6154c75f93bb25d239829ddc54902e253cc9dd88d5031e3b6474290b71bb2046c71c8e9100224102a73cce50c8a53ea817cc05180648e46508705084a399c7368637180e419c7b98c9d1da239449048b81167a2e145a6902f032a301460192391942119c38284251cce39b431b8c0720ce3dcc64e8ed124122e1c5c08f75165633949098e731abe539c582945ca9cf398414e85a72592539c88e91dd20d626cc20f87951e623d64a5f85571fae00345558b751b4e38b49a3502fa4163c14739947725d23982a3bcfad15e633546b08549165605c469194771c323a446cf8cef002240ba9a3c8a91f39484e6728c0720ce3dcc64e8f75169a1c142128e6729fa540ca7d89b31d7e484c68d8ce5180e419c7b98c9d0e0a10947338e6d0c6e4d1ca2b5213a5d23982a2bc9991b22065423392091c8a2eb45d58ba7180e515c6b18d572426389275fcb2b297e47741eb908aa96b33b4817d02f1f5d4cae5959513169a300c6028c07173a3af49c894531cd63dcca62923919424cac27694b519d23834722915b17de3afc7468ebf2656544ca628ebd17de52d47068e4522b630146019239194213b49c89453173a190429b8fb30f0600540f98e4f1bde46246028c0324723284276864117de14dc7d981f31bc6))) (q (ReplayFast.packedGroup 6 0x43f46428a2aa42751746368cc9193a1c142128e6728da39b431b8ed1172a2d1c59e94651ca23b2ca298ebd173a2de49095069972a51746368cc9193a2d1c38284251cce51b459e8e6d0c6e51947688e511d96514c75e9067165631ac7ba906922a223649a68d5f1cc23c9c14e800d0ef62bcc7588cd51c42369ca4492c9242215244d78e191c4634ec6cf94f8a593169c5958ce5259243448aa837f08aa3f5a8fecc6b05923ed447887fb21853c66434866929ca40e25caccc90e0a1094733945d18da3274a368e6d0c6e2d0c59e8b95168e51947688e511d96514c75e9067165648245c08b851e3221a48fe8f1928ba31b46648c9d0e0a1094733946d1cda18dc7689209168e2cf4a328e511d9621a45a18b9517da514c75e906718d654146c08c6d193a18dc7688b47167a51947288ecb10d22d0c5ca8bed20ce2e045c294530e0a10946c291e529a633945958c6b1eea41a48a88b81170a10945eb8e91002233843558faf20ba367c47483031a16454c9609154a9a73cbc5bb8d031d224c7c57c870f2079541673982730cd240e4a828af91cc24c7ca698e910d56523a8fed1fd0f9234e47738f7d256a3cbc7398a1f16ee3454748801119da538467081570d5641aa681cd1b19ca2cac00894e119c2055c355906ba3022e3c82e548395f2326a78cccc90e0a1094733945d18da3274a368e6d0c6e2d0c59e8b95168e51947688e511d96514c75e9067165648247bf8f1923fa520c31b8ed124122cac5c38b811cce05c4a068e91002233b49168ce120d61aac68194d72909520e730948316f24ba2a41ce73135e19a4a4193451b3e1e2c750945eaa0f541c9a24f199992517438284251cce31b464e946d167a39b431b9465168e3dfc5a194531e3251746368cc9193a1c142128e6728da39b431b8ed124122cf4a328b471efe2d0c5ca8e511d96514c75e906716562e742b894010c6e3b442b88bf119ca3604728906716862cf47ba84251cce2de4a7e8d1b2a0653ec4d994691d7e115c42691730ef6475c8dd8e611a9a3c8aa00ce731abe50042b88c6b2699500673092c920d6500278ccf2f16f6539a664d45d19923dcc8338b131c3a3c645a68f6928ba3dcc83394c51d7a2c149578f7f17de42347208d211e32019c5898e1d247232842339391165633c45a68cc918da368ca2e8f7320ce531475e8b05255e3dfc5f7908d1c823c640338b131c3a48e46508467272239ac5958b07169a2ecc6328c6b18da2e746728d1720c233946c08d2127222d345fd8b771c1a39146d4927b165633c45828b8928a22e6c3458c1ea0c3337413986692a0a3a9c96494d30afe19c48498a2520c23b94a45868b198236e4a3194a29b47328c2a487c929824b4481c8cdd0f062ddc72790fd1b461bc452e8c8519823bc40488a2b16d2360c928899702ae437c87494e11ef6464466f85cf03824cca7b4cef524723af455f8f6920ca2ce46548ed6a55f3dcc833908d1c822dec78c8bfb255e36a49078e44a11b51747b99067298a3af45898e1d2472328478c846727222cac5838b05169a2e74846945d1ee6419ca628ebd1e322c4c70e923919422e74a2a8fd300ce419c5898e1d2472328423393911cd62cac63294bb0d8215fc9948b7919ba357ca898ea71dca29a43458db9294614549e14fd399463c1466e8b791fa551567b990671e322fec6d4920f1c8942367bf8bef297240e43e4864119463a9c67285a72592534c8a3908d0ce2515487654b980ce119c3c181f31c9e378c6628c7d18f652e487e53c3a7862f54a1150959c0a3ed2843c2c9012a12b48b9935f9e22415a957c44d265133767068cb49947328c8634f7d97da4f4a803c213200d531e66a8ec6a4bb124c92e4f199e3251747b9906722f23af490e94c5160a531c7bf8bed1626387491c8ca127222cac6358f7d245a337469e8a1f10d24ad4a1992c924e61904957935f0cd2541295acbed0f924ad27becf1928ba3dcc83391791d7a4874a628b05298e3dfc5f68b131c3a48e46508c6b173a3df4a2e8f7320ce3c64a628b05298e3dfc75e8b131c3a48e46509179243a4abc75390871e323dcc9578ea70b4e517483394c5160a531c7bf8ebd1626387491c8ca122f248745958b0718da3394a6991470ce242545bb94e8a12b346c7b990671d7a4e447208bd719ba216c7a09094a10f50cc3e48ee71c822ddc9744f7da6be3df47b98bed20ce2c4c70e94c52472328475e886904e619a4a828ea7264a39042bf93911cd63394a6986710d5632f481c8d4d1ace2be48dd931f1b42213466e8f9910b63cb484392549efb4f4ca19508782ea528a992cbed26492f5e2b8886917da34f450f931f256a157c3bd8bd7145631ec8b952afa8ba3dcc8338f19298a2c14a638f7f1d7a2c4c70e9239194221a48bc921d17da31ac32085371f662be400a8ddf1d2e4abca2e8f7320ce3c64a628b05298e3dfc75e8b131c3a48e46509179243a4e446368d1b210e19044348bed0a6e3ecc0f98de3002a3a5c3c18e4f15f215c4793931f22e6353466e8c7b23765384515836702ae360c5f18f7d2335421e7208b771c1a39148438f0ea55f50cc69c8ee723765034720836719ba2ddc68a94e102ae46046d38fb7063e2e2c83f54c79e3251747b9906722f23af4a639433255e3a9c5898e1d298a48e465093db29be39029edd21d18da) (q (ReplayFast.packedGroup 6 0x4b7c9dd50b38c6e3b447288fab1516391c6e28c07180236c49d58f2f29424e8280ec70f1d024074741945d171239547768fab1d7631b4634914f173242cc6d387fb08f6541497f50b3a8ba3a0c776914f093e42cca2e8e831dda453c8278c5f1f6942ce62f8b8b203a3ed430290b31bda35bc80055059a4e46dca3b8af52a09374e32088691ffe374c7d9504f981630241998981221a3a5c82755059d0e39828aacd6522c953e66768011272d3b267d58c6d18d2277c9bb92eca72f34a44a79396a09f19047c2c31f1ffd407680e8f8517de413c61b8c3518621c3c62f92c91b1a3964764888aa5933a046368c691712395497f8d271f564b246d3938aa5933a0462f870f18da31a4741945d1712395497f8eed229e4b246938e8328ba3bb48a78fab1b8a0ccc71a904127163d7419086371da239cc47282731c554b2624f8fb4a03b3e145f78e8328ba3bb48a78c35186235d423d870f18be40743878bef12ce3d349dd501da02e353480e8e2d293140763c4901d1f124eeaa44ce211ce5457e0ba915ea77740f45e98cba98933c546248ff0a69b4df491f4f859d023a0ca2e8eed229e413c5c48e5518da31a461a8c311816302485d8ca11a6218142d7923912ce4ac472c8e511b1a3b4431b8f5d20824bfc6ba90171a9a407623d870f18be3e1480e50419f56349c43e938aa8ef07349c54e3da4f202c41188de51c79484e3e4903a961b022c934515f9e36301c600827705f247ca5bac2730cd238aa800cc3718622fbc445504fa09e3a0ca2e8eed229e038c8008641063e0bac973504f8a6e3e3c78d945d1d06192c8a68eed1f5609646378c6d18d230d46188c0b1812301c600904f0c8251747418eed229e0c7c3fd8fff093a377c944504fa1763284698906f0f1618142d7851f2472259c72c8d8d142a310c93087fb25623944768904f0c6e4bfc7368d752606399c6a68cef1a764a2c80e92fb1cae13e4a498d1b291639c2827cf8f1f5631b46348daf1a4e127c8298fb5209e2dd48db83211cae357c94552b19b8e301c60093009f573a046368c691df62e2472a5001986a30c46058c091a62259c1758e58a5cf30d461892e71cb14b8e62e90569a47447c75b8e991cb13dfe77c8f7ea893371ca378e4522b5508696a92cea437334473f864aa2f345e475e921ca4532c4c70e8ca124723af4a0f4f4997124af495d93931ec239447a4927324522d5c9028bed1d06365c10a93f1243548a67b08f4924e64cbc97c8d5f1b2e06547ac800d1f2e0a74967932324513d269978f7320ce089431b93931ca245746dd83c71d063d8497c92b91dd639146208e7f196230ac6148d5f1b2e3d249259205032a50847ac92cf001a1b047588e852192512454c8d23053e4b8c8008d551c4a369c4aa8d9f155e323c6608d291a26202c7ef4f499abe309c5fd8b570e3e2fb465d81f31bc63c9c7c98f491eb152c6a588e811f563952740c4151d0230f47ba92b128ba453c7764e819eea4ac4a2e8e811dd94e466038f1b180248ea735cae11e373e3c78d4f759eea3dcc8338e6b240f481c9c84b0b96162c1c55f8b0d22bd38e662f86951c7141a65898e1d1ead3a7618f854f289206ac74e526197124982a86cb3b168247be8f791dea8df38347368f2e9d7f51bc75f5005a00a268c7ff4ebf9d163b447284e39a756529296fcddf25bd340e5968ce923913c6628a93a2a7f336c49a593f92019491617c827724894c465cd9310a69715fc7a18f2d18ca4d2a5cecf2d1a5236e47a18493261134b66969308a82f17ac5058db1282e4eaa7a7cf4f04fd32165f7834d20794b6e5f792daa8a735d493e5417a6ee3fb4a0b8db89cbb367c0838e5ca9232514a4853659ab24d92936c6d520753a7e74f926ca1fb217477d51519a2a510ca32918d22f52e5668c8f3d230a009c77754659a1e24048bf4cc99aea41f290fcb7b165633a4226921ea66b2a2c3da8b7b1a422caca6a933516db2dec2688b6ca9cf2dec6908b2b19e22c1468a94fd1c3e40b42e78b6129b245ea90fd21f211537a66f4900ca677359499d54ed9a4233945958cf1160a2deca6194ed29cd517638284251cce51746368c6b1992327459e8b471cda18dca328ed11ca23b2c5ca91511efe13b45f7806721fa1c142128e6728ba31b46648c9d28da339459e8e6d0c6e51945a391511efe3b449048b9500ce2fbc7288ecb09da514c75e8b2b190a1c142128e6728ba31b46648c9d28da339459e8e6d0c6e51945a391511efe2fbc76892091ca23b2c5ca84ed28a63af48338b81170a3dd46358b9d0c8240fc78c878315f20054a5c8e7321e6376474b8f2f16ee340c7488e391d7e05d4a864c859cc2169c868815705921c3c81e87832972393c7978a2b1b0619a49b78e72a1fb48442a487c920721e0c0f98e4f21fa32145158ac91716310a81fcbef0a6e40fa8a8d45d172a31b46648c9d0e0a1094733946d1cda18dc768920900ce2d1c59e94651ca23b2c23394531d7a2d0c7ba8b9d22a251745ca8c6d1992327438284251cce51b473686371da248245a38b3d28ca394476594531d7a419c5c08b8520d239cc5bc9213242251dc9748e60a2a33cbc5bd94e7242215248a88b7b20ce2cac73394fd20823cc46768e91269a15242338b87170205c44c293bb1c4627247aa8ccca69b4ba473051519ce619a49a283c51c9e) (ReplayFast.packedGroup 6 0x38f460592b11616302470d8ef5259a3eaa71ece870c164df47ae523d98164ac45858c091c363bd47368fab028a48b474352c9a45a3eaa915ce8118da31a45c48e55272e4bfc91592c91e36407491e8ec925be4ac47288ed10c6e39b47d58c07180248b4743860b028a3d749be92faa5933a047c7922b18da31a4741945d171239549cb92ff1b3e40747d580e70c9637146058c091ce6395c76892b10c6e2c2c70d8f7f1cda3bd4800914d13aa4b247ae860b1c7948f67d5815d16f2460296fcfab02ba3dfc5bc9180a593169c7eb522b9f1e48ac7408c6d18d23a0ca2e8b891caa4e5c97f864b2592453429086e51eba18dc7688e5125bd48ae72b92dea5933a047c78f1b18da31a45c48e55272e4bfc80e8fab04b2301c60092c925be3a047c78c6d18d22e2472a939725fe3eac6058c091ca2395c76886371cda399c5c886e51eba182c37e87351d0e39c49158f1b1f5609646038c0129524bec673948aa4572c2c70d8ef5164648aa964cf7f2562394472b8ed10c6e39b47338ec90dca3d7430586fd0e6a3a1c97d8e7119da524ca454ec9a722302c6048abf2083475477a52df9d02302c9588b0b1812386c77a8c6d18d251745c48e55272e4bfc7d58dc5180e300496f8b910dca410296fce731da218dc736922d1d0e182c0a2934da69a3d729cbcf8f203a4e446058c09272e3e3c6cf901d28ba3eac1708e830c96301c60092df1da218dc7368ec919fa347468f8e57247e4ac47bf8b2326c64534a7c8e87130a47247ae4ec99f1e367c96f8ed10c6e3b247408d9f17124b2472a4ec99cae349c740901d25623dfc5918e831cda399c6cf945d171239547d583c705c2192c6368c69180e3004800914d29f24ddc7648e871b72408c7ee8dbd17221be49498e71030a48fa9cbcabf1dea48e48ea92b11cae2de482d4d6f98da31a44ef8ad325d9416e68e8fab02ba0c848c05363964639b47d5889304763d749b18e86a7eb1f349fa50019cda3eac8008fab180e30049be922d247e08ec74350019eba106471ed2cd1d0d4b7e7408b891caa37149648e72a03b3a045c48e551b8a31b46348c0b181240746cf92df1ca24ac45858e1b1dea38f497f90011d06517460592df1ca24ac45858c091c3632847768c6f04e6308c82d84ad1ade1e2c71a8def066600549cb8e831872453a9cbd397218535be741945d1846302c96f8e5125622c2c6048e1b16ea3282800ce73259334747d583c718da31a4693832120463f7c5de8dbd1b722edc1eb91b6a0b73a0ca2e8c2318164b7c72892b11616302470d8ca104e6416c8aa878b1bda317c9644c239dda0aa48a7505b98164b7c72892b11616302470d8ca104e6416c611886916ea37bc00a9038a0b73a046368c691d0651745c48e551c7a4bfc60092df1ca2301c91f8d1f18164ac45858c091c363284139901d1b3e3bb47d583c71a4e453c4728e2b078a3ac471a8def07620ccc00a849f272e41444168db120b63f7423b8dad21fd4b2671e8c0b25be39449588b0b1812386c650870f259236348004b0d98164ac45858c091c363bd46cf8fab04b23a0c3258c071802148437e914d247e339468d8feb1e822c3271ed45d18164b7c72892b11616302470d8ef5203a3eac71e8d6f16de0f5c9c590411a0a472271ece8328ba3bb48a78c0b25be39449588b0b1812386c6508dc50e1e38f4372923d1ce538f65c8945d25be394480e904198164ac45858c091c363bd45958fab1d76301c600904118164ac45858c091c363bd46cf8fab05c23a0c3258c0718022caca4c923f067605148a6904f1d0d4106a4c8e610dfa48faa4ccce5211548f6434847b04e648f471a8def06660054a4c4d6f9d063bb48a78c0b1ca24ac45858c091c3632846e28d6f18164ac45858c091c363bd45958b9907ae32526b7ce7304e6359c47291691bde005464d539790d252667d98c2329314b7e7408ed10c6e4074741945d171239543258c6d18d2302c60492df224a03243878c5f20024e5c8a68d6f0f3e410497f4d6f97de1c3c6048c0b25be44940648c5f200238541ad90bb15f240745c58d6f031632ea9cbce811e363e3c6048c0b25be4494064870f18be40046c68ca124724ac485d860515f241bc76886371cda40746cf8b891caa3eac1e382e118da31a46038c01272e3a0478d8c5f1da218dc7368d9f28ba2e2472a8eed18de301c6008daf2a0a3e747da8db127564a149228e3d1d0e01fc24f8c42a72f4bfc76490411d0e34a49cb8cfd19ce408c97d8c9b064222f472b50419b1a40740b290411eb938f678d8fab141631b46348c0718021474988939b1b72384c6de925722ad38ce28e8e86a5bf1c3c55f8e831da218dc7368e67203a367ca2e8eed1f560b84073864b25be453462f8e332a0a0f5c8278e870c1626fc7ae8e7108da38f464c82691fa9413e1eb8ced0a3a34bc7714e339d022afc5c48e551f560b846368c6925fe53e47438e8118da31a4741945d1712395497f8c5f157e3bb47d58d2707ae4e2c8a792c91b4e0bac320831f200238cc7db55059d06541296fce811da218dc736901d171239546368c6917de317c96f8abf1cda40747d5879f245a3a1a96fd2ff27764b7c57c8db1155637b494290011a3236349648e671b3e3eac1e38c6d18d2158c20c8e711d0e34a49888fdd1b721be46de550588f6453a96fcc331862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c6b2854f26994b9e741945d2592308c60592b11616302470d8ef5164632847368fab180e30048aa8e2b247e2f8c9be9293259a3d746c68e8702b24b9a6e2cc07180217343609268a5933e3c7408c6d18d251745c48e5525924bfc6e291e51ce63b4431b8e6d1816395c9588b0b1812386c77a901d1efe2c8c9cb8eed2a0a535ca558b7b250a317c6b193ab227a49f2a55cf8f29ae4b248f28e5725623a0c6e28e731da218dc736901d1efe4e5ca2e864b29563e3c74094d728ba3bb46368c691712395496492ff1b8a47947398ed10c6e39b4a828c0b1cae4ac45858c091c363bd480e8f7f164632849cb913d161a3e147d587e90536376474b906b293a3aba7c2cf851d0630dc61981272092035c8a74f8582363262a55cf5d29562c347c288e12299535e7c7945d2592479472b92b11b8a39cc76886371cda40747bf93971b2e2c347c78e8118da31a45c48e5525924bfc60591e51cae4ac45858c091c363bd480e8f7f164637147398ed10c6e39b49cb8fab16f64a140ac8d6327563d748e494d71a0a51da586ce811dda31b46348b891caa4bfca828c0b25622c2c6048e1b1dea2c8c7d587b5180e300489e8fcd293e4a146b193ab1fe2372c7c9522b9152453271bcd1f136638daa55cf8f1816479472b92b11616302470d85a71de93e1660592b11616302470d8ef516463eac54587b51862301c6009293211648fc67e8ce9195e3a2c5b692851da7358476952c9a3ca37147398ed10c6e3eac69392c902b23e3c741945d1dda453c60591e51cae4ac45858c091c363bd480e8f7f16464e5c7d58c0718020f5c3fd9293247e3e1462f849f1f694b267ae887d28ed416e5bd94b6a3cb3a0480e8b891caa31b463491e5272e416c1eb92c8a0b73c6c9cb901d1d0651747768fab02ba302c6048c0718022afc77a8ec9217648e45bc8a5f068216bc9588e511da218dc82d8f1b1812302c77a92392562394476886371d062afc85d87ab203a3b245bc945d1f5605743da864b186630c46038c01295630246058ef524722afc6b4945d203a3b249158b0d217616bc302906f1dda31bca828ff11e8a35cc6218c4b18be05647da54ab9eba1b94a559181229a345494287312029416e97d8d371a362c348c0914f1b4e1b947a28f5d189e05647ff51e5a5fe47947648b7920b547967d5905b16e2523a8afc29122e9523e693832107ae46da964d2c9291e457aa56cd69186a30c469d94ad2605457e78d8db1203a3a0ca2e8fab1516192c6038c0106ee23348a6915f1cd640746008b6f16462ca48f291591efd457ea4c92fb247e3dfc7288b79250a34548af9184a91f3eac0ae948f1d024b246d78e8328ba2e2472a864b0dca23348a690b31cda3d745958d691f56302c604908b227a33b48358e8712ce140c6988e5b02e23c02a47d48f19fe4b7c0ae908b1a0a33f48db8b7123014b7e5b79180a91f4e2c7d5505d965647246829476a5934074741945d1dda3aec9648f7f16464174a478d6925be369ca6b8e6129a6453a96fd48f1ad24b2482e901d1efe2c8c5bc8c0b160e302470d8ca11f5605746e28e451d7630d461892df233233f46878d151b06422c6c681ef290a35a4a2e8eed1b8a39140b88ea118de30d461892c09d433a1c736946f0c6e389438d8ea1000e441472d900f1a8a0a4473a4ea19d0638f48a754859eba398431b8e871c4a396469d871b0a06396c80854d79b4e3eac89e8ff10b5e37648358b91211541ae61a8c3119de33b480b8e86a27b3eac6ba8e8719da07bc845548fa592523c80e8f7f16463eac68d929317224b7aa47d05d203a3dfc5918fab18de30d46188c07180248fc7288ed10c6e39b47ae948f16463eac89e8cfd1722422a89ecf1b1b4e3004603923f1ca22c8c7d58a8b0f6a30d46188b91211633bc6748ced19663a1c8ab8d7526062db40919285227a358c7f8548fa5be342467e908b1b1a07bc74392c19aea3964091913d1fe231243ae8c42a0bb40747bf8b231f561b9496f8cfd0efe422a964cf1b28ba3eac6038c012562394476886371cda4b2478d92b11ca2301c600905d1da218dc736945d1dda3eac67291e516de2ddc84592850022541462f81591ac6514c743505da0ba4bea964cf5d25923a1c9608d751d063bb461a8c311ad234ec80b8123227a31248a752c1a6fa4bea82ed45d1dda3a0ca8294d3229d2f5e6b98c5b24f9534e0ac8c5f181630247c29055189631347a287891d0a34c40b88ffe9f0b302c60483331302443474b81711f09479668d8fab02ba46045c88b2b29312c3678d92b11ca22de47418fab1516192c6038c011b620ddc4669285229a49148c2522b9812302c77a9239256239446878d1519964a146048c0b157e42ec2d7906f28ba3bb46379505245538f643786751e8948ae1bb8ff11e8a35cc4378c42a72f3a045c48e5518da31a49cb92ff245638f478d8cfd203a51747d587b51d06192c6038c011a362c347288ed10c6e39b48f292fb0676051437e914d1d0e3d749648ec916f252aa8f2ce6d203a3eac6058c091616386c7bf8ef51646422c0f78e870c161dfc7ae4b0da03a51747d58ebb181630246038c0125622c3491f8b0b1c363dfc0a28ef516463ca48454e3d9d023e3c6368c69171239549cb92ff1b8a39cc72b8ed10c6e302c9588b0b1812386c77a8e6d1f56301c600923d247e) (q (ReplayFast.packedGroup 6 0x40749584c0b93b642fa958cf1b25ce4ae47418edd180e2d5c6588c33186230045f78ddd056e38d47a392fb29264aec9a18aab29222f3280ecc0725ce2d5c618901d17de377462f82b71012377c72f903d193612d41028fb4a03b301c973870f16ad4b9e60092e70c6e3b447288c071f5640749588f7f18162c2c6048e1b1dea391c74e8f2f293e2dec59187b51f9a534467e8aed2115534680e92e70c6e3b4472892b11efe391c74e8f2f16f6301c600949f18162c2c6048e1b1dea2c8c7d58a8b0f6a2db4a684dc596f62c8c3da929315da3f3274ed2e70c6e3b4472892b1203a3dfc741945d0c96301c6008e9d1b8a525491f8e0322993a767408e9d18164b9c31b8ed11ca24ac45858c091c363bd480e8f7f1b2e113ca8892c91abe2c8c6508e8328ba2e2472a8fab0f6a3aec8338c6d18d230d46188c0718023efc7e6922d1be232bc7458c23071614347108c991d4a1e2c7308dd926fa472472c923f1a0a33f46b78ec925fd3a7680e92e70c6e3b4472892b11efe302c5858c091c363bd45918fab180e300474e923f07ae4a4a74ed2c918164b9c31b8ed11ca24ac45858c091c363284741945d1dda19a49a28e3506663a74a4d914e9d3b4b247418c2328b954469648c0b25ce18dc7688e5125622c2c6048e1b19423a0ca2e8eed2a2205643348e9d229d54464d192e70c6e3b4472892b118162c2c6048e1b2592328454f90090f1638d46f683332a213b2661a8c311a7635d40a29016a5cf3a0480e92e71d922cac5c48e551f5631b4634913d25fe416c7408f1b18da31a4741945d1712395489e92ff1cda3eac80e92e71d9248b47438f7f1cce09643258c0718024e4420c89850caa453497d8e7129263394a4653919e364b246059391181240749738ec9160e3d946508e6d1f5648b47438b2b1efe30d46188c0718024d8c80e92e707ae3b229b1d08b19ca4bec6b29363259231bc795536392ce0bac72c505b9eba169c8e48d05262d35be7408e83171239547d583c70c96367c11d914d1ade416a89ecf1b1cda3eac80e92e71d9248b47438b2b18164e446048b071eca32847bf92c918de30d46188c071802359c89e93631e36359c5958fab186a30c46038c0126fa472497d8cef135e0514a5b9016a6c73d74305936312aa182c2a78d67186a30c469d94ad26062f7c8b38966a6c74bec672908b1b1a39647958966a2cf3ac48b354b792ce140c7588e5b201e2f7c9a2505b90fa408a973ce8328ba4b249738e510c96416c8a694b726c636c48058fab151634246af92850aa64612805ce811e363a0ca2e8b8918be192c82d914d25ce4d8c6d892c9184639447368d3f1caa3eac1e382e1169e302c6048c071802402c57992ef2952154c4d987cd10a63be45858e1b250a455c5a48ca11dea309c9d5943d249232cc71094f926ee332c0ac878b1d623a1c8558d1314ca3d748de8d3b0d8641f46858fdca5df3a0ca2e864b20b645344ea8b27296e3eac3da8fcca6c73a0496494b728ba3a0c325905b229a4b9c7288b891caa3eac5458c6d18d24d8c94292ef0aa64614684900b130247ca9b1d2c91abe402c57993bea82f317c82851f3a3e64d447ae54b79d025174741864b20b645349738e511cda4b2469f8b891caa2dec9428c2318be309c6af900b15e626049248159071605dc7ae8c9920f652dc78d8b7b250a2dbc7d583c718da31a46058c09180e30046d893ab26ee1b0c6dc94171b7a52a4a1e8b0b1c36332c77a8d1314ca47246828fdca96f45d40d19050a4934b246af900b13023a0ca2e8c231dda3ed424f914ea0b74b9c72892c91d06517482d924916f64a146118c5f1152357c7ce900b13014926740905b24924b9c72892c9171239547d58a8b18da31a4a5b92c920b649246af900b130247cc9a88f5ca96f4a14a5b8d67201609449b18c3318622a14290904ca6c747cc7ae534798be4d1a8f9c29d1f561ed45938fcca0173a0ca2e92c91846302c6048def1c42449282dce8124924b9c7288b891caa3eac5458c6d18d22aac466905b2509492678d92e71ca24b246058c09180e30049248f1b25ce39446198c31180e30044548c5f20163c6c741945d2592308c6058c09180e30047588e2d1a623e747108aab1aca47ca805c61f2016412c9b18aab23e5492655f8ef5217648e43bd9249250a2aac9df51f3a50a1914268844d23e54b9e9648e8328ba192c6198c31181630246038c0125622c2c70d8ca11dea308c9738dc5247e26bc8aa8eb10c3e52548a693631152402aa4acc0718025252973ce8118023a0c60392e71b3e51743258c0b25622c2c6048e1b1dea40048a689d51e0e48fc5918e6d1cce2e2472a8fab14161ed46368c69247a48b47e68fbf25fe3a1c6f88d6f030a32bc7f68e7109923a2a783cc0b25622c2c6048e1b1dea3eac6038c0129764dcc93452e79d0651749648c2318164ac45858c091c363bd46508fab180e30049738c0b25622c2c6048e1b1dea39b47d58c3518621e2c6ec8f07089e39649168e869e0f5174741864b1e0e38d4199878b1d06517462f92c91846302c9588b0b1812386c77a8e6d1f5622a47da922d1d0e127c5ec4f07a29a275471a8333093a1e2c62f92c91846302c9588b0b1812386c77a8ca11cda3eac3da8c6f180e30047838fb51eba340c7df922d195e3a1c7458bd90a1a035c64c52e79c42) (ReplayFast.packedGroup 6 0x51da96bce8317a22f3c5bb8bcd1f461dec79f930f21794d666588b39167e477a998ccb116762d048ef51c9965647229b3cd1516ee46029c7ccb11b8e394459b8e8b192e36fc9c7815d24b14e3e5e6930f97de384296cd2e706c6310496c930f1ec236ec73f815d180e4e3c7418c411962507c6dd815d1cfe334c2128e6717124fdc95e8f3b250a3cbc728822520ce39849b38e831b76039c6698425181e1fdc236941926623a429b3d24b0dca3a0c59d8b3901ce057466984251882340c2369419049a3a446628c8f0fae21749b38c74a71f2f349978f7320ce089431b8ed124b1331668e86c323362c747ed4f3b9d06334c2128e67257232c468a8b7704ee0be48c091df1ca23b4437293490c6d301e7c78cb125723bac7398e5727e62e2494293f7257a4dfe13b93c585f2477a987ce8125b236c49738363257232c45c48edd1caa4fcc5e68cc31a2a2ddc372918102ba3de498e88a11ca245f45ac91df04ee4dac95d52d99d024b9c1b192d9188252c49118e7ea5b32e2476e8e5527e6330c37293ab25b22ecc9a08d2728ed4b667408b892756395496c86e51a4e51da96cc0951d894d060c08efaa7573a049d58e54a4474d4c0c08095244550ae6208b8928564d4c73f542b9f1e3a047ba8e511712395498e80e71cae30fc76e8cc30dca2aac9d58ccd0d863ea29d2d225274932b665892c32191489695c8cb1011604048ef52e79f1e3bac6588c4125ce2e2476e8e7f1c9a48947398e571da2457431b90c9044a4ce4833928526a632b4a1e8f9322e6332c6a78d091ac615c4647942b1b794ce695c8cb1144a25148ef52259d0631049738edd1b76057473f8b8919a610947338c5f244a3c6c62092e71dba39fc5c48cb126a632b47c991732672346c6208edd1cfe2e249a98e4d1f2645cc6a78d631aae323c9a08ed1199618dc1129067285615c46de53399a9a06542b8933925f548969128d1b28ce4af49fb92d91da24a1431b8b77044a46046d38f9d06421b944c08c8f1cc23a5c2909382a5b33b745c48c411cfe4fdc9de8e511bee4812912ce831cd6310476e8c5f196236ec0ae8e7f1712334c2128e67257243248ae8e511da24a1431b8d1516ee08948c08da706421b945c78b8d191e39849128e831cd63b745c48cb1219245747288ed10c6e08948338bef188239fc6698425257230ac6148605130237b474b8ddd1ff63684290860b257a3a4496c8277261e4e548ac52259f3a36c460787d710ba45645aa9224a8cf32c495c8175011604049429466995b3a0c5f78bd1179e00341dc8f3f1e9a43ec36a903ca8573a0c6208edd1cfe2e249a98bef1c9a36ec1e38cd3084a2e8c5328dc128563c8474892bd060634a4a098fdca6833e4c6a691731ca206542b8933924094b9e95c8cb118824fcc5b392e71b764cbc73f82591ee6419c11286371da239448ae90c91a364d045fd924b16fe2d445128cad179a4d4c5f793c51e9a1b5481e53c5801a06548b953419a363b447288cb11b8e48147458e83257225145e6932d26623cfc6aa8f931712339c6b193411e814b9e95c8cb11b8e4b9c8ae90c9278a32c4973915d21924ae45fd924b011637dc95d53c5a40a3a2c080894525762f349e293bca7e73e3c6588dc71dd639cc72b93f326fe4812973ce811cd63dd47418b891ca2395495c8cb1187e31045f792e7180e2fec9ef86d51bee456481e8ccd15f207cc0ba8de31cbe2f3479d8195218a06046624c079d06334c2128e67180e3a0478d8e8317124c1c72a931d04b24ae4658938f26b24b5c99891571aaa4324673922d049a4f1c7ba92b9187e4cb49e08bcd02ea33329e3ce7d017205d48128bcd076e3cfc9e34c07a3fe32747b99067044a18dc76854919e364ae4a488cb0a5cf3c6c7358cb11a12347468d8d15179a4eac7c98f3f25f64f7c8ac4e839e363a0c9738edd257232c46038c011c063e3c74192e71f56301c60092051dba2d5c5a78de1117a0d8c9588e569c074beca498e03186a4aea7d5cf8f1e364b9c6038c01240a2d5c6588fab1cae302497d88bd1bc1302678d8c0725ce30047418edd257232c4a4992bb1c0630245e64e039e364b9c95c8cb1180e3004a484fab9e364b9c7418edd257232c47d5815d180e3004701901d1d7630ca701d2fb29264aec7d08b77186b30245e64c339d064b9c76e8fab02ba30cc15b91811dc2345461a8bcc9d773dd46cb8e8325ce3b743828425180e2d5c61f8ebb16ee2f345f78e031bc24fc46668363271940767c78f751e363a0c9738edd0e0a109495c8c07180248145ab8cb1187e3eac0738ebb20ce2d3c80e8e571c363334a49924525f62f346188de118660d8c15b80c924e63b8475b94191f463a446d88c6c98633a0460392e716ae3a0c5c48e551dba30ac6148b4f1b4e1b9493984ad06c63edc24e83211dc24eac7d1522f95ea48ba61ace81171239547d5815d1f464eac68e918098d3212c7f24c6d9d024b9c5c48e5518523eac1e38c6d18d230d46188c751a76396481092ff1b3e342c68e90229867301c9738b5718622fbc6ee4e1ba5ce3a0c76e8e1b1f1e301c60092e7240a407472b8d1516ee3a049738b891caa301c5ab8fab02ba31b46348c3318624d0c46692ff0642460270dcbcd18134b9c6038b57186630c45559342a5631b949394de1a5ce301c5ab8c3117de37746f08c9aa03b))) (q (ReplayFast.packedGroup 6 0x4e8c6098e22980f14cc6b08c411332224c76a8c06a0772ce459d824c9e432bcc64ecf6719aa327261dcb5717f64ae4658915d2496418c61d4c9d916e3272660cb5717f64ae46589159219630ee3e692cea883349c8114c079e32420a9c7c9991712310473f8321191e4ffc29093e8993b40446a28c9d1ce94b663878cb125b24e3c60393f328824e3c60393f316ee345496c8c41185a30a461d8cc116ee34546158c291e421b5481d8783002a379474b9323196e3c949198d9f130a2abc9068d549e43394479092d7002a3a5c65b8fb72576369c6dd815d232d330666191311ca23c846608c9b1bea1e0c9408a2f17764f4261dcbef271e301c9f98b771a2a4b6461f8c3b19762be400a912319b632ec00a8e97185630a49c28f331f6e367c4c28aaf1b4e35549f89233241a394479092bb245e36ea66dccc319b6330c5bb8d15257232c47908f1b1ca24b840ae86e52301336e66091311ca2481469c93c1177646ec66d82f525ce3232a20d3391ca251048f88b891caa4c740ae8d1516ee44c495c8c2b185225148ab8fa11b4e3edc24e8ddf24d947c68f893c71ee6419c11286371959510699c8e5127264ae46588c3f219205d45128f751c264f049de53399962457499c90c8a263330c5c48e550dca44c498e4cc1a57636ec0ae86e52301483695c8c3f17124e4c72a8f75263a1e4428e85eb141648347f2893b198137768ab8e12980f310476e8e7f1b762e2496c8c0727ee4bf495e8c8f17de326c57c8ded1bba31dca204c07a71e301c96c8b8918823b7473f913b1746370462e8dbb02ba41d472f8f9d1b4e4d9a89dcb8918823b7473f8e4d1b7605746de92e71b4e4d9a973d0750592397c829532798be4c9a603cc411dba39fc9c78d8b25b232c461f8c3b1cae301c973915d26724af48648bbb20ea4b5c89d8e5f0f06005474b8cb719b63e748298c5d059244029e8d2d9187e30ec5f78c5f19364e1400a81f32246397c9e84bbb9ad20cec96b8bbb002a50d4902538fa5b23bac9c792d9257232c46208c7525b250c263acbcd1dbe2e2476e8e7f1da2507c7288f2f044a419c63a8bed19762be40f98ded1cbe2fb46208edd1cfe36ec5c48c5f1bba4e544268c8d1b824af41649377181e415a63ad20524962d5463a922525b231d45c48c411dba39fc7268dbb141636ac6be8cd3084a30fc61d8daf17de317c83a93f11bee1b5489d8e5f1db24af47c590570bd6504c66d82c91e6636f46cf8c68a44b323c728915d1b5635f46588df70daa4af47c5922507e23cec864538f9ce650c49424c7598823b7473f8dbb17124fdc95e92fd191e4ddc6e08bef193631dc57c8ded25e54bf6726885d0fae4bf2a47cb99291d50c683a8de318e2326a83acbd1179e07cc65d903b17da1b5483a4c719cbe309c5e88c41179e1e0c57c8f4d260a3e4c8b98d4b032a15c48398c7117da317497181a3217d4c165e88c41179e4cb40c08095250243ea96bccbb20762fb436a9204a5cf3bac7398e571e424a1296cd2d925ce0d8c66984251cce3bac62092d71ce6395c9f98b8922ba3b746dd8e7f1da2039c31b822520ce39847b9930528623b746dd80e70d8621f47d45431991e35a479092851f461dec57983b91bb239a4a188c751d2211b44fe922d271e3f549ac8da70a8a454c02c8f451fe2257492c530599a6109473392e706c63bac96b8e7317124fcc76e8ed10c6e08947308c411cfe36ec98292d727e64af49738b8925b235a419d8e0118823b7473f8da7261d380666984251dd639cc9f98edd1da218dc112906725ce4b6472b92bd1c023a449178dbaa60b323c43e8d2728ed49666b89100a71f11b4a0c4f21a5724dfc6584e799cf2333a700c33b1ad234ec63a85031bb2396c3d590112026403460980fb24094e666b4939918e94c3e7268e111b822e8c6de8c830592414a641c9811c5a39a430f8c831e8938466b88c5d24f94b5e96c92e706c6334c2128e6718824b5c5c48edd1cfe384473082251e764af49878321191e0cec66984251cce398411286371da23944700530f9962507c6dd815d26ce4c3c7974f3b9dba334c2128e671c2239841128cb1283e36ec0ae8f3b261e3cba708cedd1b76039c6208e7f17121b94708905d28ee07345cc93591a1634ac94d8dc1163a3c847e4846d257938066208e01275e4812708cedd1ca22fbc6dd815d17a22f3c9b392851f4638443bd8f3f21794d669989359049932766c19198a5af4b9c1b18cc325b24b5c7418dbf193a3dcc83382250c6e3b447288cb1271e492c64b815d24b22f3479f8fa2a5af2e2472a92d7263a39446208e7f257232c461f930f179a4c1495c8cb116964f1473e5305a40a492c6fb82771ee933467418b8919a2324c61e930524354916741921a9e373c6c92254939e36524a91dcf1b24753dd66668f749c033a0c7004c919d062d0c17c8c909aab3a0c6aa52fb9e364bea8eece830e0a324494f914c9d03477474050cb9cd6432a606ce83181941ce7419072a1f73a0c87d51579e36455a72bcf8f1cad31c67418c70a1033a0c84050859d064212841ce83210544067419100a18b3a0c86250759d0641d271dce6b1c7533067418cc0a17b3a0c85e4c019d0633428acce6b22b1395672a8e80a78f3a0c64e4cd39d06334a987ce8317a22f3c7d1930f0ef63cfc85e52d7a5ae1b940ae918119fe) (q (ReplayFast.packedGroup 6 0x4fa66b18f93001a38b462f815926e24fa29a4c51d1fc94d4e62093531cfd4c8e5c48c411cfe4fdc99192d91dd64d2499194191b76334c2128b091da218dc1129067271e10649178e90a71f4e3c99192d927b14d267398e57198a4d2494253d996ae31044cc93d9258e132c30f8f1921014e3e5c48b092646224c6208e7f1c9a50646dd815d25b22d5c4cc903b1dc24e3c449899920763b849b392851ac23c729c7cdbd174637049c78b7727c532766ad8c9c96134c8c6208e7f1712393496c8b571ca245749e4906311264b3c5bc938f1b822e8c6de85152746187c7168f38a71f26646158c290996403430f8e85219a3fea81dcc410a66404c80685150996420a991d4191ede32c496c941f19a610947338e611d4e089431b8ed11ca233149e493231e5d50666208e7f1b763dbc96c8cd3084a399c7758da7283240eca0c8dbb226232c496c8b5717f64ae49c79067044a18dc7688e5124964d645a88b91211540ee7308cc31d4e08945c486371da23944739903b18764f249ac8321257a48b4647833b16114e3e7b092d91ee64f1c5c4938f20763b4496a92bd1876508472b8edf06424eaa9c7cf611ee64f1c5c494191b4e310473f8dbb25b2334c2128eeb271e4afc7b08f73278e2e246d38c411cfe4b647ad8f611ee64f1c5c48da7188239fc96c8c2b185235848f08d611b4e224c9d351e1a57a30ec72b8321191e1bf47c9800d1d0a05647fd4f5b9dbe331472b8321191e35a437e9421257a2a1498752bf9da239447398c3b26b20c8495e8c8f245a224c584538f9712369c6208e7f25b22d5c5fd92b917a237ec5e593c91cae0c84647938f16ae30ac6208c29150a14847fd92bf1132187c3a8878920263d142ff851522023d6c6b88d5d1fe14e3e95e8e8f19814b565c48c4127ee39fa81dcb89188239fc96c8e5118764fdc95e4b09a7323a42747c08b13663a3aa10cb5717f64ae45e88dfb1796154c13b8e8ea833310473f8f6f25b2334c2128e671dd650646d38dbb02ba310473f91311ede4b6466984251cce3bac72292b928422c24a328d9720763dbc96c8b5717f6334c2128e6720c64b5471d915d0c6e08949c78e60a0774b3c1c2811b2076369c6208e7f296232c45ab941f1dd639146158c2923c2310473f8f6119a610947b98ed9278e2e2419092bd191e4ffc2909383026e3a1430f93a2a3c3419c11286371da238947288cc527923cbc6ad92231f2600347428ffb110e3eda81dce61198608945c48321257a18dc64793ff1da238946ae8e5127920cec98754199ce6395c9f98b891da230ec66292bd0c6e3b7c11293e11cc24d2696c8e5718764fcc95e93c916ae2fec9f68c06a74f30ac6148a85274e3e4aa10cf6f25b22d5c5fd8cd3084a399c5e88dfb17962de48ea942120c638ec31b915d271e4d22898d2d916ae2fec95c8bd11bf62f2c5938b531d1f38ec8ea4b099b760574a328c411cfe3dbc96c8b5717f6334c2128e6717a237ec5e58b091ca22e247688ccb064218dc64782251aba419c7308e8f1b760574a328e5119961ed4a588fbd12e62c5c76c925102b20e1c71c92849d1f47549c78e3a96132c245b38dbb096e1ed496c8b5717f64ae4658915d2496418c5bf8b55259e3ef44b98b8d172242842ab91cf0e063a3a9c7ce511712310473f93070642323c97e92b902b24e3c9f492bd0dfa022c660543b98be3e749ae815928753dbe96c8b5717f632c47b792f927e64b3c8988e51249650646dd86e52075506696c91311ca23dbc9f992f9259e2de4a0c8f6f27e64b6497c92cf16ae2fec65891311ca2492c372903b0afe30ec95d91e1278e3dcc83382250c6e33145e68b7f27924cc45bc829d164e2d9c9c0899702ae3de488c8065083e3ef458c91c51f920bec7bd5381971239543728d611dd639149c094651e5a38947138fad06763c82a0cd2e926b140ee5bc829d164e1ed40ae9419207544c67b793f325b24be49678b79053a2c9c6c88b57171244c49b08b451caa33f498e86e523921ed40ae9199049a2c5c7de4f6f9ede3b449aa8edd1b7605743da92d916ae2fec658912d2792395c3728ed525b22d5ca0d92851dba36ec89693c91cae1b940ae82591b222fec6698425257238ec8658b512076346c04592ab28564af458d88a927da409495185331b3e384c7484ed5a59e2c9c14e8b791f7a46048cc8d1b162e40ec8ac4f6f9dba36ec0ae87b525b22d5c5fd92b91dd632c47288e7322ba492c372906316a640ec967829d16f250667de8b172331384e2e4900ca7932d5c5fd92b919624574925906327924322896d12d1c264af2a0dcedd1b76057496c8cc51cae1b949b34cc596ae2fec95c8cb122ba492c831844d259d44b676e8dbb01ce05746208e7f17124b645ab8bfb19a6109461d846d1cae1b949b39285032a35847ac877b1bb244b4372846d1dba36ec073815d188239fc5c48cd3084a3314a0c941aa25b40ec71d92cf16f250649c0941aa0774ae45a891c92075384e76e8dbb02ba3644709915d1cae1b949b393232509384e76e8dbb05c2310473f8b891b2232c496c8b5717f6334c21292b91796418c70992cf16a22d542269285032a4f846b08f5927da00345798533225a33547b78e7b1d223e6476a8c8ea6473b746dd92d916ae334c2128bcb032a35847ac800d15e644b466a8f6f1cf648bc7484ed58676) (ReplayFast.packedGroup 6 0x2fec66984251cce31046b2944125064be476e92bd1cfe3b44a108e4d0c6e3b7c1128fad032a488c9f68e6115e60ccc7b394131f394be661d8e5125b251049418c5f1712395498e80e716ae4ae497c939319864b3c95d8553250a3eb400683b91c5a4c147ce8da704164f1c3618fa8998333047bacf75257a4e4aa20d2d91aca30ec7288b891caa4c741e38b5719a610947338c4102b2510476e92bd1cfe3b44a108e4d0c6e3b7c1128c271f5a06549118e61001a2bcc89a8f67282551060ac92d91aca30ec7288b891caa4c740738b5725724be49c98cc3259e4aec2a99285184e3eb400683b9260a44d46d3820b278e1b0c7d454139b4e082c64786c328263d4c6d694411d1e332aa20c6c3288144d67168eb118be34fc8289163054605dc89a4c3ba5b22d5c5fd92b9196230fc6208c3b279233149258b5116aa52c495c8b5717f632c49258b5516a24b649e48d65198a507c66984251cce31046dd92d9279235945ab8c411f5a1dec1dc8de31ec22654a0c93c916ae3eb46f1899507723d8400691331c5a44ac3bd819525b235946208c5f11523c4c7ce90c5096a132c89892f2a833317c4548f13218a132ca358c13209536ee5e68f2f17123b741128dbb1cfe419c17088a926424fdc73094191a26334c21293cf0c0a37647cc8c2f185217249eb4f999f323a429e7d3f71152393466984251e7236f45d18dc109963e649e7900c9a274c3c64754b19eea2e2495e8dbb296239fc6898bcd01ce0b8462f9223001a1dec7a48e2d26a2330c897838b2466340c3239359134a4fcc6ec8c41185e30a469d8e59256e367c8628fdb0592369c82853f39aaa3e64647820b284e4fcc828512fa5b24d446618dd918be35946208f131f3a43141058c8f1f32355469d912ea7e70b24862530f84160cec9875419a7ee22a462f92b916aa2d4496c8cd3084a310430f87ab1c5a3ce47ce90c50416132c8df8c8f1af23e647485131a096307460a827ea6c339449b04f619882158422b92809edf4b646af81951eb14d8699c8bcc9d1f0a7c45b9026a35f4f948d74cc19d1e3302a49d2b91962524c97d529197de4a42a0ec19517de1b54a0e53a5a74a32c29b4ccb12572519c864915922ba09dc9b44c0794ca3d4a689d3931ca22d5c66293c91f5a2f328aaca9922a9542e679950aa5074b646b29282a883344ca204eeba57a4fdc9de4f8197da4b646b288bd1f02480a96cd2d916ae3bac76e8c071ca24d847b78eeb1dba2e2472a8f61180e39449e392d9187e4eac4668bcd28423dd27b7ceeb1dba2e2472a8f61180e39449e38f6f198644c437e92d916ae301c72894191dd63b749f992f9259e2de45a2946519963e847758edd25b22d5c6038e5127be4be49678bfb257232c46ab8d5b27cd3e867d08da727be3dbc6618bfb257232c48ac864518be05641c38bcd1f3a3c448b75131a8323bac76e93f325b24be49678b79226245fc68492d916ae301c72894191dd63b749f992f9259e2de45a29465199644c49288bcd0cba3e846d38f6f198630ac614916f001a3a140ac8ffaa78f47e476893c726ad4f9e5e6864522b144c67d08da7180e39445a28eeb1712395498e87b51dba4fcc96c92f9259e2de47b78cc3226230ac6148b171f7a365c62f93e69f43301c7288eeb1712395498e8edd1f4248bc6aa4c079ede3bac76e8cc325b22d5c61d8cc527924aec5e68aab1f463b846034b459ec23bac76e92d925f24b3c7b78cc3171239548988b5717f64ae46588bd117964f7c5a2931d1dae12dc9168d551f42369c5c68b91252645644c2935b17022e1c8fc855727320e149e592ba9f433bac76e92d916ae4f7ca0c8f6127e64be49678b791ede330c5c48bfb19624d9c8c08fa1179a343c8ac93ab199626147d1865d193a2bca7b0ceeb25b22e2472a8f6102ba4c747288b5717f632c49258b7f2662055c4cb8edd27e64be49678b7916ce44c45cc91c51ef550667758edd25b22e2472a815d263a39445ab93c9198a2f346b08f6f198630ec95d8893280a4dac5428ee120753d867758edd27e60c8468e92d925f24b3c5bc91809dd73dbc96c8b571dd639146208f611b7639fc0ae9419265e36ec5058c411cfe3dbc96c8b5717f6334c2128e6725722f446fd8bcb1712393499192bd187650847288e571da24a1431b822520ce39849a98e8f198235847d1800d0ef63e5c8668b7927d230ac616807127a94fa69f491d51db2317c0ac8c8f1c7617ac789941316aa36f4862884b1d722c247f250cda5b24c8c95e9421187639449428c41171239fc72693531d1e33047d1800d1c5a334c2128e671ede3b4431b82251cc2419c9f4815924ee323c76c94130bd64b6499192bd28422d5c61d8e51250a31045c48e7f1cae4d4c66984251cce3dbc7688637044a39845fd92b917a237ec5e590cd25b24c8c95e942116ae30ec728928518822e2473f8e4d25724d4c4d98cc11f460034716877b1ac21f3466984251cce3dbc7688637044a39848338dbb14162fec62f815924ee3c4c7ce8ed91b7a43141f8884b1d72323c7489403269143368ea8e3b0116432c7d1800d1c5a317c0ac90cd1f394cbe97c93f319864cbc9ad92cf1ee639445bc9067198a4f241128bcd0c6e460468e8d0f1c4a2e2432e8d61191e501c37e8c9d15e645ba584c94f1d213a3e5ab8bfb25722f446fd8bcb1d1d)))) (q (q (ReplayFast.packedGroup 6 0x453c68a8b77171239547bc88a1230a45ec6d8934b1b1229cc2f69088a6ff45349bf92eaa5e70a0c6b88d69067631229fccbd102ba476455f8b891caa3de4450915d2496477c5ff8bfd224a26049fc8bd117fe476455f8bfd1c2a3bd459f9063128a134460d8f651a722fb442691a8a7f3510c79c8ec4a1732f4464b8e811bee49142128e672a1a3be27abcc0518063d5a6fbcb891caa319c6358efa987f477c58551d996ee2d9c5c48f791a422c148d98b2b214a0bec8ec8b07160a2ddc5b3815d192e3de4740914902ae265c69091b3165642945cd8c3f1dde37dc63384251d06395473390b928ba2f4468a8b771ef2228479e815d128a13ac17c917d229a4d2c45484cb27f2148419d8e61286542e68498ce921a13dd65428c8097af33a486b52bd98ca3b1472a51d996ee4ba273fcd1d01263d025cfc7fb0a9e23949a88beb9c0a38aa5d3cba726ee325c9224d9397022e1c2ab51c199a22eae5d38bab25d933d624f8ac922512d1e6cf894f1d5e0bac743543796f20c8468e9180997f190465f53f598ba06047ce5261a16a37b462b888aa99b259c17394cc9ddb3bb461e92611712323c8fc924499d7204c6758ee2a0ab0e2c06b90549f173d147f884f91a9a52026eecb3d1686377292ecc3d093e431462e818120a12c5667f8b149bab2d2c6ea52978e1e4a5a8f6c7c923d92e965d28ba724b94ed63e493b4a75f36949d74cbd84e632f26d5cd7d1b563e2a6a8c7c91aa13cc65bd8b271e6149de1c59276a4632dec2eb9230a62f349c0e69316964b2c949fa53b1965a338c9d8542d9aca50b27cacf95286d3b2e5a38ecaa35733d48d551d1966647425d0cba1238146d65d091b4a38f2ccc8e34d9997f22f446cc51bd97ee46f262bcc5717d6364a8b0cb85173e45828a7ceed1cfe453a741ce7f0c954db6768936c9c730e2c71c4f099b023c22756cd851d5938463eb8e109ec70fcc7b14f918c4e3e42732c0711cc94c9e3879326a56b34e495a526b97e249aa92fcb2724bd4b766ad92dca5a313b496854479d06511a7d8c2131f614dce2e69372a7eb33ac9fa4dc58c8a3712986c44d261934b62498d2ca0bb1b9482e5223a4461db2949cb23252550a63eb94289837306c8ec525196ee494260dcc1b161548de77c9236a8c33be4a304c8197a21bf442e8c6b1902316c16490530c0a26048618e69257932065e88d690dfa2174635948319022f5c78f52bd8bda3d12640c85d0462076482a8c811e89520e42e8a730bda41547178f44a5731b94a3b4c839906414a9d1c3050676145430f93a29ceb1f3484b534fa69e403a980d3011b8d2fd65fa8bf71ce9493669c844924992f3e600864b1926370461e8e7e987f15fc6dc8e549bef15fc7408eaaa6d350c46d48ed11ce550c659b8ed11ce63c3a620c4251d214cee6d5933a9ddb3bb4a2ecbd128b94b662ed915496af2bcc7348ff0a2b30be413b817522b2432260dd0c916722cfc8acd15917f6455a5e5cbfb22b14ab66ac92ac97a32f445e58d6d18362d5c96c8c41286222f464d87831c9e4a0436a82c900ce0242a18cbcb1ad650c45ab93691bee30fa5e8cbcb1ad62d5c96c8bd1179e4ae485e88bd29052f2ea188b5717962fec95e8bcb17f6317c7ba8b5717de4b646be8d3f17a2359445e8c9b1e6a2be40f98ded217242fc72f829f0daa37dc97982a3237a415c63b918b1a76336421c8ecca57b4da46fb8c3f987e4af49b04bcb9eea2d5c5f792d917a22f3c5e592b91aca22f464d8f350f06005487790fb19aa0a7c69c8f81233e386295cd431257232c49028bcd26723944a3393c12779519e61f946705f2455c8644bcda86231049428bcd1ca22e2476e93a51dd639fa902ccb12862481497d8e5129224a12a18cb5725b22f445e7943125b22d5c79f932d277d50c6a1888bd29263dd45ab8bef18763dd45ab81f31bc631c261dc6d52079524e90294931ca230fc55593bf217a1deaa18cf7528622d5a7bac70f16ad30fe61f8f7496af2d5c96c8c411876394462f8cc1115237ec6b2912b16ae4b6461d8e5118be33044548dfb26b64c844548c4106be17fc1bc8ccf012e1b1c73b8e2d08563ce496789bd21894c866b293211712395462093071cfe3b74661930f278d44ae9428fad032a2aac789800d0ef6378c862912b1c5a44cc4ca84cb25e63e748258c1d182a304c13f84b528d54d6e96c8d651882082c466833b1f3a38443028c8321894c3e76e8b891caa4c3c9ad8edd11522e2472a931d19a630a47688637044a419c7b991531aaa00841708fa69aab35542e4823b1a4609445d58ba72026403428a84cb25d94c3e9e5935aa60f4b646b2932117124c1c9fb930f276e0d7c2ff83791cf24b3a987d3f725b2359498752cf8bfe0de48094dfb998230ec7288b5725722f446fd8bcb259e22a462f92d91882357c7b78aab1e261dec5798de31dc250248629121132a40ec26593fd209650a426f9058a59f4a14967844d144a432c8ea52cf96ae2fec95c8cb11c76456432292cea76f334c2128e6717123b747688637044a39846208e7f191e21f468c90671ee6395498e83c722a600849db93ad19554ede5c48e55263a0f1c66984251cce310476e8e7f1da2393464786371b7a08940d490671cc23dcc43e93b6a75b009c9d64cc19876394461f8cc11876394462f8b891caa4c741e392d916ae) (q (ReplayFast.packedGroup 6 0x39545cb8bb31df626f4a2e815d192e2e2472a8df7172e2ecc77d8e8321ba45342658c6324562f44a2e948916a22ce40ae857f192e2e2472a91d91d0237dc92284251cce39b431b8ed1172e2ecc77d91ef1d0643748a68edb1e5a34649a584cb2292266c0ab8d211a1633cc86b91b514ca3fe47ee88a9161e367c6f4522ba37e18144548f9ca7f73fe47a98d0b1b3e4feaa44d45d17a205742bf8c97171239548ec8e811bee49142128e671cda18dc7688b9717663bec8f78e8321ba453476d8f2d1a324d2c2658c632292266c91c8b4d137a22a47ce83330c0a38b471a91bf0c3e342c6a7900d2912367c449924d204645e443e8e60a1bb0be413b92389db72cbc6b88c630506132ca13878b11c616bc7f98ff10676233c863915b1ce64a2c9568edaa84b2f4469c928d284a480aa44ce5122ba43248638cb322b65224a3050cf9bee325c23d914e973b43247bf523997a2057464b8e811bee49142128e671cda18dc7688e512172265c61f90ec972f51745cb815d192e2e2474089971dde395495e8df7248a1094741857f22322e6c91c9067173a2f44a2e923920ce2e5c0ae8c9717123a044cb8eef1bee49142128e671cda18dc7688e5122ba3a0c0ab90cf21ba48ac6cf92291a5a53dc5da914d0a421e7c7308e9113fa2e946758ced183534b65e8945d02ba325c5c48e81132e3bbc91c9067245648a46cf8b971bee49142128e671cda18dc7688e511d063de443291191a5a3a443cf860b137e45347308c9f08da1bec7f28fd1099209dc9054b9da6963cb45ce8d191a4a3a448589309229a368442a8c8325d6159c8dc52eba8ba057464b8e811bee491421290671d223a0c8a68c8325d6399c8a4899b00aa3984819899905d6367436d8d231ff22604587cda702ba2e2472a8c5f26d63e72641d2eb02ba325c7408df7248a10947338b891caa45244cd9023229e369c43e8e6102b20bac62f936b1f3a2604599ce971a4614247fd52eb82ba325c7408df7248a109473391491336367c20c902310fa3982914d45d02ba37dc64b8e831d0249142128b891caa446419d8145229a3a4474a8d2c96172afc7ab9461248148aea2e815d192e2e2474089971dde39547628df71d06317c695914f216248ac9bf4b2f9ad2359ca60d0c71ce6456a91ccbd102ba2e2474089971dde2e6c7bc90b923662e5c72a8ec523b234845898e1d1d7a507c6518cdd20d248e46788b2b194242943348b7b1c1e3dfc3c594c11efa42f25cbc15d17123a044cb8eef23de34ac0ae8b891d02265c7778f79172e338c3458b2d213d2e5ea2e8bd102ba325c7bc88a11a2e2e2472a8e81132e3bbc7628df71d0642e4922842502ae3484858914d172e45ec8c38b6b26962cbc8768b0b19ce339455f922920ce3a443cf92ea9617055c59791490ce2435c96291b4a3df2f440ae90b9192e3a046fb9245084a399c8a48945144a424c8f78b0a965f2cbc59990d6987f2cfc61f4b979a42055c68b8b971906057485c8e812222265c67990d7165e43b45af8b0f28ba05746fb8c971d062e2474089971dde42c48a68e551d8a4524338904d26963dd46cf93789eeb057464b88a918be37dc9bf914ea09b2f44a2e815d192e2e245a68b03157e48a483389971caa37dc7418e811dde42c48a68ec523b2491421291490ce244646968e911ed62f446cf8c9717122c0c55f922920ce3a046fb9245084a399c73686371caa15fc9b588a90b924bac7968455040e398464f822b209a187c716928d26a24da2587c66d161d2e5e0ae90b91d0245244cb8b33236a084c8764c8399e2339486b50b1973605745c48e5522323a5437d90b0a5d722a462f8df7192e453c9bfc47b290547665e8945d02ba37dc64b8e8321723a0492284251cce2e2472a91490ce23de4450899716ee34548ec8abf1cda18dc7688e51229e4dfc585906928c23d5c975914d1906510c8c2917b1d8a3bbc9a58b971a5611ec7ba923f27f251745e891d926fe48dc55f946102ba325c5c48e811bee49142128e671cda18dc7688e511eae41a474192eb229a39547bc88a11906510c7628d1516ee46149a589971dde2e5c695914f08f63dd491f917b229219c48718b3719c6513c8c653f9a1da2d7c7b58c5f1152367ca414f7582ba325c7408df7248a109473391191eea398437281cd2371320e6418b5316ee2d9c0ae90b91ef2055c69091b317323dea641d45d17a24dfc0ae90b9192e47647ab8b891d0237dc92284251cce39b431b8ed11ca22afca30949f1efe3a0c975914d1616453c8ae8d1516ee39547bc88a1132e43b45ac894522fa306c6d8934b1ad20cec416847b1c223bec5398c82a5d72f448ec937f1eae2afca30815d192e2e247408df7248a10947338e6d0c6e3b447288d1516ee3954a5092eaa6ff2f44a2e815d192e2e247408df7248a10947338e6d0c6e3b447288d1516ee3a0c72a937f17a2371c0ae8c97171237dc8a78e81248a10947338e6d0c6e3b44728915d23b22afc68a8b771caa45244cd8f79114215fc9fc8b371d164a9c2d7908917663cf477d8a2521924bcc9a58f2d22fa349c1908bc31ff142265e8815d192e476455f8dc717123a046fb9245084a399c73686371da239449fc8b371d164a9c6028c031a62457472a9149132e3b147778515172e34ac8448b55144a42bc86493a3269542260ae8df7192e) (ReplayFast.packedGroup 6 0x4dac8ec8d27192e2ea443e8b891caa37dc454900d177a34246e49405001a38b49fa92e3188e453a6e4c87d1a4e2ef48ec8dc9161d40365d484cb1152318c6cf84db21c210945c48e55201a14cc3d58ee119b246fc7488d4f20ce501472051d99a4e325c5d48c6310fa37dc7418b891caa34645de8d9f0d86453ca2e936b1152132c806861f1c5a47627c0c39d1f3943ee7978ca2a1df38d419993609b932afc2d38b2b10fa2e646e453618552127c8284de9973237a2587d0e1084a399ca379449161d2ef68118bbd1fbd3b3659585a721a133666bc893f237d37a669381cd2385453675891e6a9cb2f44a72550d97a254328bccbd122f151265e89448a8df2f44a374ebf97a23afa75acbd11d6953165e894c4a8db2f44a364f0597a23c12a19cbd128654a9e5e892a6a5332f4494c528d97a24a32886cbd1221944965e891249c2b2f4470a545da29a5172736cbd11cd941fe5e8907e9e3f2f4478f50c397a2430a89bcbd1226d449e5e8912698872f44621506f97a241ba698cbd11a613d765e88f5ca1772f4485d4ebd97a23af2720cbd11c812c3e7229119161d471e8e38de8a317318c8df53a3832a45ca844ce0d1c8a3a22860d1bd218146363728d9ca1c71f247bf52379bee325c3fd914ea8f714840b88d6928f54fe64a78fdc9eeb371c7bf88691ee9451645091451a32349c8114f759b8e431c95a8f7ea1cf34e48739344a4a726bc92951ed9ab647b2826cbef27a5348e13982a91bfa37466e88b74a4cb153c71552db8c824b6a87ecb8921fa39526a2cbd121c210947338e6d0c6e3b447228e731c1a1b947308ebca5232f4487084251cce39b431b8ed11b8e53148ad8e610dca39ca8f6c38f070e15245f787c923da4a4296ecbef25a13b1e1c38ec71a8a4b726cecb971b3947b68f687831a8a49926cecd1523013bee1419426a9e71524a794c8197a2433c5c490e1084a399c73686371da239548638b2f0dfa32047088efaa067056464b8df71c5a526c8a752eba2324902641c70f29354c2604989df1a4e408a788c2c9251e3c448284bf797e62fdc86050b1a51638148284ba582b2526a696cbd1254e1dec7d6521597f6358469c943d242948a60f98e5f0a6e325c6fb949b229d37a65e890e1084a399c73686371da239448ae923f2192446258fcbd1163d2c3e8ad92411b8e51828dac44d29ed3b6e0d5914ea9130aa48a750378bda3bea9fdcbd121c210947338e6d0c6e3b44728915d20c63dfc84f8ff9294f30148ea8ca09f1b1c3c5f79226a31f2f445898e1d298a542258fcbff17fa4432598cbd1180a300c88650fd8fae43f27e1cb891caa02549a050eb8f9a214c7444ed38b923b4a86dcb9726cd43866fb90e0a1bf33a413b92f6a6531b0499450e1992e3a0492254bba2b63a246e390c729763dfa872c99702ae47147bd523591b245caa18ce7322b6371ca1894611b51306e8ae90c9218e306c7ab923497af32cc8e3d0c928c12dae59c8b3f29ed39be5e88e5718ce4a1c9b492451cde18da910d22128b92cb65e88e6ca13f4c047bf522b992636fc6004ff998062ff4729ce53260143765e88ebd283e41a25d4cba91766444677d8e54972b2f444548c5f18ce26f426591ad1c5a44dc8eccf9d188e4b8aa18ce732862456c6028c031b8e5422a7bd1df28c232bc7459119980a300ca8451ef90aa2bb47e751b397522e8c6338dc0a4d32afc8ef8f5728c249a2852d1b321492e5ea2e815d192e2e2472a8b9717663bec6318e811bee3a0c4cb91ef223236c4a7b934b229a35c426588a9237e18147ce511997a251748f7911902ba325c5c48e55172e2ecc77d8c631d0237dc92284251cce39b431b91d91d0642e47bc88a10afe055c4cb8d21172a51748f79119172e05746fb8c971d063de4450911121ba45347fc8d0919fa48ac5e8815d171239545d98efb0fae35c46318df7213e191ca1491b10c0a16bc5c590511fe6312c893509f96de05745c48e5517663bec3eb8d711ef221947ce8e110c0a367c8df8da124ae427c91c522ba30613ac91c8b2d24553fe65e8945d02ba37dc64b8e8321ba45345c48e55172e2ecc77d87d71ae247bc88c8c631d0249142128e671cda18dc76891d91ef22194450918709d62f1491c93b114d22cbc7f18fcf1b3e365c93e4b959e5a34645ca8ff9230e2dac5b78b7b09d6179c5e29239238e2f5c59c886521ca438486f90db276229a484f8fe31f9e33a43ab85670bd643ac7e18b311afe12fa7e1cfc3163e35ec3ff4fc39f86360c2784fc3a31e3f0a5ebd14d099626f44548f9d0c0a370c8df8abf1a162f5a7fcd45d23de44640ae8c97171239545cb8bb31df6318c6fb8e832292266c7bc88a11d0244444cb8d19172a461c5b784eb178648e47fc8f8d1a16426c6d08a69229a26f445491bf294d370e76883330c0a38d46e18e451ce64ab4712522b94d2426a86ec15d171239545cb8bb31df61f5c8f78c63099622a4a1486051f3947be88c815d171239545cb914913363de4450857f1b4e433c9a58f2d1a32461c5e18d271ff14466a2e815d192e2e2472a8b9717663bec6318df71d0645244cd8f79114215fc88c8157132e34848f790dd229a132c9158da7137a433c454934b1e5a34649fd8bc314ca45f48e38b7116d6349c8dc90d707ae2bd45a89036a45751740ae8df7192e3a0c86e914d1712))) (q (ReplayFast.packedGroup 6 0x3912698cd3117e63ff2698cf4d1a622f965f28be720713d0e97f8fb91e85507669687c92839454e7f68b551fc93dce0068f929853319c6358dbd1b7141ce5e48bc71ad641ca669c36723153bee8ee8eed1df62f3a98ece6d0c6d47466328dc09e6f317c3878f9c97132e2468b8d2129b2429479b8d0704264742976d2ed1ca94bee97d8e54998f331c72a4bab975639528e0d1c11ca94af65c492bca5fb2e2497e4f439e8639529a5d34b1ca94d069a08e54a7572e249d553cba7963952853d0a71ca947d65c491f4a5ff4bfc72a536da6da3952a02d4051ca94dae9b58e54a7ff2e249ff54079712501a9f0cb8927c13a5674a8e54a7ef2e249fb4dc197123702767cecf1ca936e66dc8e54975f2e245d74e4d97123932762cec51ca951ae5c491d0a1532e2485450ab971242aa777cb891ddd43665c490d8a3ef47dc72a4f2d9e5a3952647cb89191d47e68fc8e5498273b04720538981164e2260acd7118c6132c8d6530f9aae457a9fccd2927f14f1e68c8b7b2309495e35c925711863fb2661c4552045435e5f890be979b2f348284bcb957e2c1c870908b19ca438c72b927504e626bc8ab8bcb1efd438e8ef90e324153bb672a91f91dda324c6004c419a7e41ea74fd1dd1d3e310279ac5371e692f3e5c48bce962b39545958cf1160a2a2c2bf8db91736536272acb891ca945de9108c3d218944465c4911096072cac5819177148e0f5c8684ba19a3633946788b07160634845cb8b7726de45dc5238ba1162a435a81acb2720694c1e59389d51f9954265f48be704fd387650f91a296272c4c70e94c52a113ace4ea8fbea2d33acc8b452cf9c6a12748014ccfa85e3df47588edc96b32d648c251cba3964242990cd69028a3fc29adc49f20a12d665ac917ca0371f5c42e90c4a9033d9465050b79bb242dca408e990a82406a6ebc449231540667f88dd7203144ae5bc89d519f537ee8ad8dc725d751849754cc18d7a462a638c71b24c537e629b8df898772c9c42990349a8f17b41828f44a053351c81454b38f9234e45f68f93001a2bcc7a68cd5296640e2a49cc53229d4bb604a818125d94cb66028c031c293cfe6028c031a6152465f48be5217d4bee6d78b3d1686331c8ab830319653bae2b89172a74b23c47ce4edd978e2f248394dd5909a2fc46ea53c19abe3c429ded3271efd519e915914e998f331c6768ce72549301e69e8d3b1965541e8708b89262e3bb46498e5523f23002914c8a918be359c1058f9d066638d49459228a0832afc6028c032081322e33a9229a4562e2472a914f18ce31ac8e0516997922f1c9018e231b5215245ef8e73217a1e2c8b454db9a1a084ca6d50e797e2213487353b1a76251749048c01084a2fec55f8f0f22b62c8c99a922d2452322c86383d72525322e4268bf11cce39b48dd91a3031e39fc8338e91047650946b28d611e5e33729d8d2091802109455f915b17f63c3c5919335245a48a49d88a1f19163a4494990671cfe431a9d8cbfb157e3c3c42987b513aa3efc5b18bf1266a4824600915b14164ec46d891ef1fda4a4c6cf90c72a0e35848dd91a3031e5092a83c4251cce39b4a8353b1957e2c8c9048c0117f63c3c42987b5266a27547df8b5d084a4ec45f88abf241230042128e671cda456c6038ce528cd301e55f83d721154ec65f88e671cda456c12c8f6b218e4b4c7978cdd0cd24d148dd878a9cff390475e944719b948a66778d3d1916422aa33d0c725a6541e7208f2f20ce398466e86691aca26bca8350d3a1a62d2c7448bf122b6371ca309467161635f43878f75277633941eb8b2b17124af487084251cce39542bf8af9002a48a4a148def1e5a47647308ebd1c1a4a5c65a8e7f21a21fd294bcc5d16e9434e8ad8dc71616519c8698f7f07ae49045c48e55252e2fbc3878da914d233a488c846716564af487084251cce39b46fb857f19c2451c4cd909d276209dc8638eb5207a51bc79791ed25a22be465a8e3f1b3e50a479689df0642301a914d2372451434e6d4915b1b8e2c2c8758ce9165629a484e8ce916560f5c6705467a2b6371c5858b2b17124af46d08c7708921af49208da919d2519c8ad8dc7161633a488c8467165643842128e67171239542bf929721a6456c6e38b0b19d22cac87084250c821f2464590c7228e4ec2869cdfd1b5607cc91b90cf1cbe3cb493b91d913be39847538e411d223b6413b894f0bd6434aa33cf7f21d642741eb8ce0a6730f5c55f50fba1c210947338e6d1aca357c87d4c5d9bee325ca444f9b97363e6a6e6cd5f251e373494550ef98ba43ba858c49f21614fd66bc8c5d02b21af49fa8bcd9c5a46b2984cd1f2611435669290d4a40b398465a8ebd1c192d6e7e88b5b1fc948665c48e551d024af490c90d8996333642d74c3fa1c210947338e6d0c6e3b447288b39187d471e87084251cce39b431b8ed11ca245748e3519fa1c210945c48e550afe342c6ba8d711d2236e424990d4a06f37dc64b9037229d4b8e3c4903786762e2472a92f3206e3d126e4ce5b000d3b1e3c180151e063354763500d8f9221a45f69038a387359c9455481a16e3764a4053af91524eba6cecb771b3942be2bf8b891caa476495e8db91a4a2e6c43e8ad30df63f1c85751d990fa47646f487b0a3b3325c6fb8e83171239548ec8d2710fa1b0c5cc81cd23860dfc7d451d9a8ba) (q (ReplayFast.packedGroup 6 0x1c3ca1950d1a1c2109473390d11d7a39843728ecd02ae4ba2868cca31ac250129b3cabf26ce2cac87084251cce39b47208f2f2892398465185a70dca43440ab8fb325d1423e7708fa2a5d33dfc5bc91812332343c5814fb38e1e1f247d94ce1a1362afc6ef90e1084a399c6728ce126ce4ba42bf8abf07ae2cac672908f19c244745cc83211a4e473288ecf2d1dc2358ca0252e99c82512473092e916f23dfc5f7870f2775338655f8e352136339459583d719c219c488e8df7192e453c770910321c210947338e6d0c6e3b442bf91b921362afc71a90e1084a399ca769341157e53b487084251cce39b431b8ed11c6a339459583d719c2266c6ef8cc3219e490c739915b1b8e3dfc5f7870f2775330e68b857f1e5a4d2c693887d19854d067308ebd298a3dfc94b8cdca37346e47e193411abe317471053419ce632d4706849f15923af49a08e611e1e3e4c6848d631e82115479651b9a1c210947338abf07ae2e642bf8e4128de398465a8c5d24863cb4693887d237150ce6ef8bef2775426e0ac90e1084a399c73686371da2426c6e3915b246e317c7228abf1bbe50cc6f3933719ca38d49328e7326ce51bc7e18f9d13023a5c1188d1b2066259c17394c51b222cac5e48bc7220637dc64b8e8317160f5c78f8ce1093e2b243389341181a3afc7a08d9f1baa3abca2e836705d6366472e514799ca2cac67890b9214a0f5c8a35367965633c485c8d21172e2ddc9b38b8d07ae439265fcbef197d426e6ef943302b23dfc5f78cbe97432e845bb8fb0a66f056487084251cce39b431b8ed11ca245748648f7f17de32fa6f3d43302b22afc7708ddf1c6a43842128e671cda18dc7688e511bee325c74181711bce51747d98f7f1b8e456c722942f266e2d2c8ef909b21c210947338e6d0c6e3b44739857f1a423a549b68b7705f24c2498592bd1629426ea378fc31f454cde71a90e1084a399c73686371da2371c8ad942f157e2cac5e48bc71dc239442bf8c0d24963eb46748a6928923a549b68277266e4c2a7d9cbef10d23ecaa19d43302b248dc55f8b2b19e238d487084251cce39b431b8ed1217215fc84d90330f1248dc55f8df7192e3a0ca7e8b7919022fcca2e8cf5157e53f45f98b791656055c7bc8b972652525c4bf8e1f153a4ce467490d099eb33d487084251cce39b46fb8c971d0615fc68e8d151a363cb4a378f2f21fa391465190eb206e5172640cabf16f253f45958cf11bee325c74190b91f9a4c1c57685cf28ba525c67a8cf919fa439284dd09b28de3484a768b7b1dde4994739915b19023cb49a593c7173253626f3cbc9178e396c9b58de729e63032777cabf29da43842128e671cda18dc7688e5109a211349058e89229350bc7394bf3a1c2109473390eb1e622fca872d147214933d691b936b268e26048198df7192e15fc8c0914f06420c7c67a8f2d182a17b484054978b9e2bb45958cf12172055ca4b90e4a867056491b8ee118be3f0c7ce8e2d28663e4c5bc857f1a12358c7968321230200340ae91490afe3a04870899b084a3bbc7338ba91cda18dc7688e511cde390a777c15d1bee325c741857f02ae265c7628eef1dd61b1422b8f2d1f365172a19ce35246e426c7068ebd20ce50cc7e18ee1274550ce6c89433246e3f0c62f81591f3a08c46f283331bbe38d43028abf19ca2f245e390e1084a399c73686371da230345f89009197e39cc8ad8dc71efe3c3c2e693e51b2a046c9ae8bf11656438421294e121a23a446c68a1f24c14d762868abd1f7d4f9676c8127052e1a5482384d327c950ce7e18d8b18be2f245e390e1084a399c6fb94331cc24d7491b81591b2a3e7419986051c5a3b846068f8717e249842248eeb21014d767e190e1084a399c73686371da2419c7308ed9246e0564093935d0666260474b8f871d5e3edc443854f298150ce8bc8e7f28654ca65bc94c9265248e29a0c467032a28aa84dccb524cb19a49324f8797922f1c6068bf11f860d9c9f2530985f2428e5958c3f21723a0474a90a3144e173c9848ce91f0e426c055911326814c2698490ed0d7213ac7e7911b2305428e74a8d21165633c485c94d9230646142758cfd214629a484c909d238a2dca984c15102264d067e78bc52305428e5958cf1187e42e474090ed2126474c8514b7d88922fc47c991af16fa1dea7e3cee31f8e1aaa819d237206546be6318bf1089246ba737cba918c600346fb8c971d0639bc5d993409cdf3e4c9df8fa322e6353c0ca91ad09961124a2e8e6f247e0c849844e439e5a3dbe6b186511f2550f6946800d2879479e2bf90af1e5950266af8d3f281219a472791e71abe35ac69f878b1d6200349478f6f218a2fc4a2251e7a3ce490c5e98ad713c653c478f5409878a490c4f194091ad631646298bf11c8550261dc914f280e3e4a7b7ceb1001a19447c9528f8d8a4a3a5afca8b04b225148c38b5f1fd137466e88cbe9cf335248b2507b9a7e176c38f907b1c561fc47d952cb8b9a1b047444f639dc23e4aa6dcb7b29b550566768b23282944ae8958f7ea4d705c45f88d3929ba49ac42692cb1ec54bae8ad8dc725d635849018e230a9249029dbcd611f2531c68ad92411b8e34e463894609f4f11347bf4d558ef64efa77acabf1efe41047fc909f23aa2ffc77a51b59a322dec9e38b5923693ee658f8b31213e527c9e34bf3a8de) (ReplayFast.packedGroup 6 0x47749bb8bcf1af244428d2c425234a4c7c3bd8d6127563e4a8d2cdf717e234f450f91a5223e358470e931f031e50940c28e99251a2afc75b8d8b1b36523c98b8eff1cfd44466fb8c011dda47746499377187a2f3c9229223235d434e62e915b218e34e46e38b4b1d12358c5f88f9325a62df4006877b15e6368442686471e9a33549dd9425238245dc7bf8d9f00b2214c4ea8fe70992327a70ecbf11a7a387286bcc5f21ad304e8758d19004e3f72855cced1ed94a3e6818df696ff39348e8d1d11b79406e62f901b20a1503e5bf940ea39f37dc0068b69239e42fc631908117664a3c60990aa961f30f424f8c5f161e414286ecc011da23944943520597fe2ff485d4d93a3b2364a587c7d710ba4202664cdf71ace34fc9bd922d19de3324748524f9ae20a0c7f84b0b9ae23fca8a2cdf7283e328c9498f7ea3cf37dc55f915b218e339484550eb878e37da62eca0b1bed442e3538df698f70b846fb4ec5906637da8ecc4b71bed433e0738df6a15f2a2c6fb4fc38e2637da87ec15d1bed48de12c8df6a8d71ed46fb4d07a8d6341a9b5c537197d426e0e18ac91455325e8ad8dfb1b8e4eec7bf4df79bee325c741857f18be426c199936b28ba48dc87e8f2d1f8642bc86791d91f6a31ec76250afa1c2109473390af1d7a442c73050af9f8637dc64b90af21360ccc66e8c5d2936453a7e1c57f246e43f47968fc31b6237dc64b8e8326d6517487084251cce056438790eb0e1e05642bf923721fa3cb47e18db11bee325c741936b28ba43842128e671cda18dc7688e5122ba418c75e8f2f1cc2479c43e86c30b4e451455f91b51de943aea0f8e0d1efe39148758b0b19e2493c91b90fd1bee325c741936b28ba169c8f3524f9cc239046908d1916f6493c8c25237a46e2c3c6fb8c971d064daca2e90af21c210947338c5d219e4812857cdf7192e3a0c857945d26d722a49b5909b0666317c6fb8c9720ae127c8a750afa1360ccc62f90e1084a399c8579237161e433c7308ebd21ba38343878e4520ae434c1649110a1bb437475e94c51c1a3dfc72294fca19f433c0e691e6961f426c1998c5f1bee325c828849f229d53f65bc90eb29f948de84d833318be48dc0ac8f9ca9fb53f498350af8afe43f47968fc321c21094733910b215e15fc87e8f2d0642436a857d46f1c8251247228e611616169c857510ba1360ccc6fb8c97246e0564a4d914ea13743842128e671cda18dc768857f1c6a426c6fd910b161e2e5c9b691c728622ddc68890fd1e5a0c848cb4d11a1c210947338e6d0c6e3b4484d91c72862442c5878d111bf637dc64b857f2942436c6d38d450642453c81992e31e5952866fb8c971d06517487084251cce39b431b8ed1213637ec71a857f22162c3c9b68e51163e2cc4a5091c71d2a4c2c29894311a22463c8338df7192e436c6a28321229e40cc7968b990f1235a437e919f1891493e298924f21464862927c53102a242e492751c79c6a34446fb8c9718ba3594945914ea21734447708fc31f45344687084251cce39b431b8ed1213637ec7228e0d231e15fc6889431221639846a290db1e5e3f0c8e381571bd23cb46b18f62a38f43842128e671cda426c6fd86371da23444a18910b1a8a471c8838d331a362c7c6ef918116f24fec5f7870f1975442e87084251cce39b431b8ed1213637ec7228e0d22163cbc7e19033238e3444a18918f20ce3b846fb857f280a353c6b18f2d064230fc6938b991f8648dc62f90e1084a4fd48d68e911b42339c57a83031f8d30fe7759080a80b43842128e671cda426c6fd8e451c1a442c7978ee12809442e87084251cce39b431b8ed1213637ec8198789246e471c68894311a363914598910b220a39448ae9063187e42e46fb8c970afe34845cb8b77229e2e648a38f95232e0c8492894651e5a360c71290fd1aba38f443787351fe646848144d11a13643842128e671cda18dc7688b1f1c6a394485c857f18ba34446708b0f1a424f046b38f2d26964af44eb8e2b19e62e6438f93fb1f722c9c5bd94d8a57b37dc64b914ea78338d462e8df7192e4a2c8a74d11a136471c6fd8e4521c210947338e6d0c6e38d462e92ad1c4a3444706918f18be15fc73093c11c6a31746fb8c972386453a9e0cf2d278215fc796934b10fa476422a92bd1b722e6c692902313361ec48a590d503fa21547eb53c1a3b23cbc7628fc32781338662e8e351bee325c6af928b229d426e71a90e1084a399c73686371da239448ae909b19c24d9c94b90e1084a399c73693672136377c71a8fb31d0243842128e671cda18dc76891489d03456c6e38f7f1d0231746b28e209d03337475e8e611d023cbc7e1908ea52f431c65190c922b63af47398e61252e31747108f7f21f63a0655f8b2b19e242e47408d211dde2deca0887430f4e2af4a6191c5222633f47bd8f3d173643629b3cce121362afc6ef936719fa33a4676901f1f664a447e1908ea523361487084251cce4a4487084251cce2de4a7e918d1cc21b94959923923014636a7e8b7921c210946fb8c971d063af47208e0d231a3cc4722945d1b524dac92d93aea5233dfca2492911b39407e55f8ced19d233bc87084251cce39b431b8ed11ca245746518cb31d7a2fc48338e91143e407a9b3cce121362afc7708ddf21c210947338e6d0c6e3b44728915d26ce3f0c84790c921a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c7208e7f1b1609cc66e8b771c2e3ec26c5ce7f17de54047208b131d7a21a46c590390f0607cc8788e5f22f22d3464390af1822305c0338bef10d240e47a6861f03e6397c00a8cd515f2362493393d325a24cac6a88cdd16ee45f4a058db122ee36c41a6833b2096132c7a15177a2ee35b4631918b217e068c3239056990f49ec7068e44a2f345e48b88c7f190e3d3c65192b50096191c82b4cbda2f62ddc66e8cbd1a9253bc75a5177a2ee2be2a80cdf71cfe39048348b131d7a499ca808b691a422cac6ff8c1d19ba2ddca854c1d983a4f4c7a78ca29bff39048348e7f16263af4933950116d237fc62c920719e22ddc75a8cdc99e342bc6fb8b2b19e22c1c5828d2121423cf48c2917b176e289c1098baf273a42426ffce7f1c822c4c75e92672a0230745d0d0fd20d239fc7208b131d7a2e8471f8869207200546f78dff162647b473f4dff994633946ff8cdd16064dba6ffcd591bfd47b6a6391ed22f13d3e4a28a251d12383472252679a1a499c71f5501aa0239fc58988691d7a3d3ca2e917f069a53128bfd0fd1c822c4c75e8d830cd233745bb917ea657353c99554c59afa09fc5f78e4f0f06385c64b4f4f9cfe2c4c4348bef0e1e3d3c5648c929e9f09fc727878320792dfe6148b7f1d053ec63e48ca324f633947d84ba1a1fa09cc3e48cdd19464dbc6728b02a98f1f248068d39298e0052a80cebd1626390473f95011a2e3454651904d19b954066fb8e7f1c8241a486f8ebd162654046b58da91c1a3912a80cdf721be21a4a808cdd16ee502c7068e451d1236a45d08213194638fc806838f1e9d499e68b8d15194633749338ccea81742bca054ba199ca54045d08cdc9c83390473f8b131bd637dc73f906916563af48bc94c519460f5ca4c4deb97de21a43878deb0e1e352c6a484ed17de40f43c18af903e652e4a228de3032a44040c091729bd740f46e78deaa35f00347c98eeb1a9e46bc84054c59dce38347224e7f9cfe41a4a628f7f1a02425c75e9089215e51ac6fb8d0120d253147bf8b7b1a42425c5918ebd162633c4a0f8d3f285e1e2c7588d7b22f241cc5f8931328d641a4589941f285e3ac475e94c51efe2c8c680909716f650443c58d7b20e634fc8bc8bf1288a19a48738e3506663464803939f1f8a40d408d91dd28ba1094741921d25fa082ca1d5007a8d642bc6fb8c7b1a3233f467f90691626507ca178eb119e23af4a628f7f1646340484b8b7b28221e2c8038d9f1af641cc69f917917e2511433490e71aca34845828d81240e460c67c86fd028a3a9c7068e451d1253548e7946b18f631742e78a271f8a3a7c5b18fe6a39f42845b491cf217e517474f8c631d062ee46e05313a2f64e7c7e285cf21422da4989508999ba539c8444e7f9cfe39026bdcbfb1b5238347225007a0d22c4ca0f942f1d6223544d78d65298a3dfc5bd8d01212e3af48038bfb1b5238347225007a15e3af458991791a72403c38d8e3f1a1a401c8bd4cf9a15e45ec8c18d19243a51741cb85d723ed3d469118f9ca86f52247ce4d01a98a3dfc75e8e7f1c8211342688e891c1a391273fcebd1626507c6c58e7f1bee51ac87e9069298a3dfc5918ebd1626507c5bc922d1c1a340472285710522065471f91791e1e343c69c8bf11d32387c9599181084a50dc8d28d9702364eac6d38e911ea2423c9698ea7024e12741b381711f6d3406a358df71ac23d6400691331efe2de45918cf11a0233e467e8d0f211638fc57682fb071e3ef48508d7b299d340687e8f7f16f22c8c8bf8d831bee35847ac8af319aa003489983d721163404677950b16d253fc13f8bd31c3139fe66e8e7f1e0a45e284bcdf7164633a484b88552115507e8348ebd07ae4512834d0691d7a507a90ecc8f243a323c5d8911125fd48767678c671d053aa663d8efd1dc634a48fb4eab967a2d0c8ef501b855245a4922901b1b5e3aac15488e51b0a2afc595950707ae2f2c7ae8e2b1c6a0ccc5d2501b9dda4bf4921878b1d6238d480d4c65a7ee2a14829501b866643bc8408a7320353aae6c28eff8c6e3b44a7ece891ca239cc8ef8f7f10d245a46919466a2d3319c63591c0a8f326bc6b2916928f1472e4ea8abf1646472ca7e8b991b25472e63d8df7157e36c48e5937729f246ac73a8c01179e4a8463b8c731dfe3aac5bc8dbd030231949428ea918f6317455f94f91cea275442992570d723c346cf8757243a39b47ae8e671d0e05c40ac82eb1c1639c44b3887b27994876797921d20fa3372754ce891c8a39cc706946f285e3cbc743878b1d523d72632cc7b18ba3bfc5bc8b7b18e631dc6328c671b622afc73a89d503021f5c9428eed1ca253e48ae8e372416484465190c710a64914797915b1c9a39b47398dbd1d0e495c35c8f0d180e3d740ac82eb299a176c7428b46a3974c5c6fb4e37a46e339471b4effa9fa37dc77f8abf1cea27545918b07160a422c6808b992a16364c8e554fd87ae2afa77fd46b13aa2afc5918e1e9ceb37dc5918a6919d239d28d5d0af0aa64f1a83ecd9b1aca26bc69f8d3917fa35ac46a907d201e1c6c8d54d9b9d6250ba74cd20919a230046338e831ac2488c5be4ee79bf61f247738d61296635f48ad8d391b0240344348f750f0600547a68c771c9e33548408e1917be53c2888cc6b1d05469670e8d61263e063ca12823b028a46946fb92091dda) (q (ReplayFast.packedGroup 6 0x420c6b18bab093e41441998ee11f252c7658e8d63262e3bb258ed50718be2c746cf935fa10645a4a338bab093e3c4482891c1130235c47348c48963b541ca0394811ce63b4431b8e6d1f53317c841916928ce2eac24f8f1120a247043028e2d284e305435e904fa3ba413c743517785221a54a525481a0ba520467f92b8a90345a4a3386e529023b4431b8e6d17563f0ca83922f28ee07346b18e871a1645dc8ee846d1f523f246cf8b1d18924a640035481975639448ae90632902417455f91db16d630049af8c1b1a364c5c776908319261b948c08b791c1e320c7b18332a6bf4d7c67f86e528ed4d7e5d58e5122ba418c82e8abf16d6476c6008c930dca46045bc8e0f18be127c387935f276d52066b193171dd93dce7b98e569c1f383c6028c032901383e84f8bff17fa52026e7cdcf244d3d3e9538ddca96735d43cf8c48995f34aca3b5407a2d2482492293171dda501c8ad8dfb157e4df48638d6118be169c5958dc72106423c1998f511b2e32bc8b49209248a3bb4a038d611bf652cca0e9240995f3dfc9478caf1d12387c5bc8f4f1c1e39fc6fb90cf157e456c863922d02e234e45f88f2725a6423c0068af3143e012c323833319aa3a1ca128e611b3e4ee2707cdfb1b5e4eac6b18bf122b6431c7c98d3925a60034579804b0c8e3ac466a8e1917be383c8338f1321a53d3e8698e40992f456c6e38f7f17de325a85fcf5d0c6d3d0e6768f42973b50549be8b9ca31718dc7688e509e87124c77e54839152317c466908329063d148e085af099650a28bbd16928ce22a462f88cd210635d43cf8c49290616bc66c91c0a10745a423d9466a49f3ac43c48e3522d2493c8418d4728cd34a63eb885d23813ede8b48d75028a3124a334b5788f6317c7ce90510c8e29cca1490c49edf19445ab8f6e9cc7049c93c8e631f6d3f866768d291fc14b468b492d09aa345a43fd9466975745a49118181012a2eac922532b87ae4e2a968c2a928cd44060c08095218945368b481ab28cd3dce3348d5f27c245347b953f99e7a2dfa9e9cabf0a9e3d7431b8ed11ca226bc139914527a6153c8bc8e67084a45a455f82731eba18dc7688e51135e4fe4922922328ce2afc61e8b2b211634149c58da7295e0f146e690ef22014f4e7978b2b24eb2afc8ae89af160e422c67e8ce519d249d45b6920aa81f3484797940e982f153c7aa4be997d22f9c2295237a2d2519c7168ba58ff62e928fecc5f02b2322c7ce4ceb8dca395a856d16928ce30542f691c0a2c70aa48b153f9a4223aac9498f7ea33743f458e919a96bf2d7c6fb54dba15e536aa0ad4151bed44aea35912aa36b42bc8da4fb9a15e3ee28a9cc5d22a5495e62e925696b731745ad53c7a15e4f1a5acd0af16b143ae87593f8a1c343848568db1004e3c447975035a8d640d2a3fd47f1bed4e269c48df6977b43ac5de4eb3a8d63aca983d46b260d52eea5d8df6993f327c72052b9a57237da63dcc7b19d547be62e91eea1bf437c6fb550baa1637da988d3111bed5266a4c8df6a09f31ec82754f998f653e282ed05d1bed4e2e9c58df6a91f523c6fb522fa45e37da98bd3171bed340e6818df6964b2c946fb5465a1fa51925e8cbd123f951dea3b8df696db42bca358b6c9b8b37146fb5335a66a37da9d0d0af2741429e63d90a6a63743f498d5459a8b239fa8e4d1c91bed513e91b944e9e6351ac798525fa8d6497a959d46b25654a4e9498df6a91748dca454cb9a15e32e2962d23725894dee9bd8df6a6fb4df46fb526fa8d649ba951d2372545510e857944299f751ac67d530ba15e4c2a760cec11bed4dde9bb8df6a5ef4bdc6fb530da61a37da9cdd39b1bed4aae87e92aaa6f348dc9bc5373a6e637da966d2cd1bed4c5698a8df6a5eb4bd46fb5251a1fa4942845d08b1bed321e9168df6a36f46dc6fb5231a46237da794cf291cfd3a467488e409e7b42bc79e4fa9a19e3ea276cced91c8145e67308e7ea4ab48dc92a4f41a46e3d027ddd0ad1bed491e73f92471bed387ea358e1e9ee343f47b84efd98f63bf25dfcc5d177d410e91b90429f8743f48cd5199a1fa46628cbd0fd232d461e8579186a30b42bc8c25183a15e460a816d46b2059460687e9180a04b48dc8125023a1d6408a8bed0af22f945ee857917aa3b347642ab4db59f8636d27bbcfc31eed3d4e8758f529fef3f0c7fb4ee398f63b8a7f6cc5d1fd93dae91b8f6a9fd748dc7f54fe9a46e3fa27f3cc5d1fcd3f9662e8fe49fc731747f14fe198f63f827d7cc7b1f5d3f7e8758fde9fbb43ac7ee4fdba19e3f6a7ecd0cf1fb13f5e8678fd69fa331747e84fcf98ba3f3a7e6d46b1f993f2e8678fca9f93433c7e44fbfa8d63efa7ded46b1f793b167628fba9f4b31ec7368f5d1d0e3e9467683bd179e2ee477e4ecb9d563b2a6a9c8d50f123ff46a98c489c2f37dc5a68abf02e2422c6728ce924153ec66298c5b2185362e62a82c9210941a67338c99084a17ac8ee4cbd9cfe49c42f5846d19323982938cdf71cfe51748ee921d084a4c5c93850718a9226bc8384d2390d2348a7c4c159174a3e2465f526798f633fc67e8ee29d7b3cbc66e50178b92405a90fd21f1bed2c4e33a875d188530eea358c3a9c83419c73f55019b4e4c9a5d0cc5f1f3a423c1994e7f9cfe2fbc5d090af1cfe2fbca808d891c822c4c75e926710d232f46c390691d7a) (ReplayFast.packedGroup 6 0x431c6b289af228a224ca6e92f1248145166fd8abf22b6371c8a28f7f164626bc6b28669285e439c7588da911aa33a473d8f29211545168268dfa9efb37ec9be8abea75321a49d44f0f9b1641426e8cdd1299237ec55f915b29da49047878f7d10d24ea4863937d22f13c3ea648dfb0cd253b47878abf1cda456c6e38f7f13aa30ec79791451bf650bc71a900f1b620ccc62f93611925403e6fd94ed248234e44ea8f0f10a62afc5958eb31bf650bc75888d5078a26bc6b288530cd22afc5ae8b6116c647bc7f6908b1b3e33dc67e900f17c21c6c71f8f771b5a324c154849f21fd4516863914526fa38dc9b98d8d22f248746cf854f1ace25540ac8eac97bf2e2c8614c3b90a62dec9188c3b16fe2d841cb9182a3d309cc5f88d651a7247a45ef8bdd23d553b66fd8abf22b6371c5fd8da91cea4e247bf904d218d4ea63348bef27523524139866929ca4daa6e8d4c91cda3744797915b1b8e53b46678d9b22f23dfc7878dfb157e19a49a294ed248247742128dfb157e1e2c966931f1d214d169a28ef3218e38fc67285cd258931c69208d391aca2fc46b58f0f166e361469f8dfb157e31c4a069479237643047488d9f1b42342c6768f1ea14f429c5d98ea89b37333c92091dd084a37ec55f915b1b8e3dfca0a8e9126fa431c6cd8e1c999f49046fd8abf22b6333c863903f0cd22fb41398d6b29ca4daa81fd37d22f1539669f8af9288a5392a76cdfb157e2fec6d48ce91652422c6fd83d7157d3746a648dd129da37445a6915b1b8e37ec55f903f1b3e49ec8268dfaa07f3dfca5d939b207d53b696e94ec9ba3456c6e38dfb1ba2367c67c8d9f24f64e6c81f4cf99efe333c93d4dd1a9da37ec73686371da236147878b3728f14b765fd8da922b6371c6fd8abf243e4b747bf54eda2b6371c6fd8abf218e53b49be8f7f22f22fbc29b85db1ba14e6e22684d11d1140fe6cf8dfb157e4774212903f1d2200447a1915b1b8e4e6c7448da91efa3dfc5bd941522f22dfc37e84eb19f149ee8ad90c71a2e37ec55f8ce51e8249ec92a54c99bf62afca648bfb1b5233a459483d7211540fe4c2814524e13e0e32084ed1f06335c81f54c9a99237ec787915b1b8e2f447bf8fe9256645e40b88f3d248239b431b926b24de456c6e38bd11efe3fa47878e6d278e53246fd8f0f22b6371c5e88f7f157e3fa4959917902e22c8c92086fd28f632d48958e1f23ba324c08d842518be399476c4cb5a9923c3c8ad8dc717a23dfc6fd8fe9256645e437e8d6902e23cf49208d391cda18dc65a946f09a2536c92f8e250e360e3c58853c7a43a3d8c9e38f2f06423372935d26b196a51bc26894db24be38946ad871b071e5374a43526b9bf62afc8ad8dc71efe2c8c8958e1f28ba365c935526fa99237ec787915b1b8e2f447bf8abf1fd24acc8bc817124de3cf49208d391cda18dc64a8cb528de1344a6d925f1c4a356c38d838f29ba43cc8ad8dc717a23dfc7f48f0f1cda36bc6308c2528b943cea43921d0dfa2c4680788d507063a145888b8b200a3b6418f842522d2310aa43d4c91bf63c3c8ad8dc717a23dfc7f492b322f205c49208d3924123004a2e8425184a3b6437e8b11290d3cf68ad8dc717a23dfc7f48f0f1e7a53248ad8dc71e1e2f447bf8fe91b4e37ec55f926f192a32d4736863728de536c7128d5b248205c41f894dd184a5174630921c9e7b4acc8bc4c959bf62afc8ad8dc71efe2c8c5cc8c949fd32dec5bc8fe898c33d8c8ad8dc71efe31849e3c4d1278e3cf4890c02716fd30968ad8dc717a23dfc787912b10a632d4a378b7b19f22d8461d4c619e5e460466e4d419a8231846124e77a2d249127bad08325fa4c9a5e8cdfb29922f4443492411b0235f48ad8f75109a287c0258647201a1e0c7278e77002a44840f98e5f21e6366457c8449298e43c48b890c51bca0b2482b885d18fe31e463e8fef1456295c5f1902a9bcb53249208dfb201a2be46c08d7d22b63dd422494c70f06393c43490f122e243140f98e5f002a33546f2864706ce012c26987c917da388c5f08bdf059228ac82b904718fe43146318c7724c13fa6a378cb497a337ec92085371afa36048ad8869201a3dd4a63878315f207cc224804b1c9e43c472f917117a2431278fc0111dc55326787915b1b8e39b431b8dfb157e431ca648ce51e3e32d4a378d17128a4df443491790c8214dc9b5878315f207cc7278e5f1fd239b4a64915b1b8e431c7878dfb157e4df48bc936b002a3a5c3c190f11c9e2be443493a51bf64dac0f98e5f002a3a5c3c18e4f15f221a48ad8dc7071e53c475e86b1174a48029d2d3a51bf619044348f551bf62f846bf8abf1b6e39fc6cf8b2b26fa52648bc8d8d20d936de6fd8abf19ca39b431b8cb528de38944a292c4a74b45c490086b11d793fa67f48b5f1afe16846d88f551c4a0e3ca78920118c24e928b8cc6b22e236da75ecd9f0a6e37ec320906d20060c7c47890c29e3f39b4a648dfb157e456c8638ce51e1e346c7a08dfb157e4df48bc8dfb0a6e2afc59594991b1a367c434906d197e2f8c18f8783002a393c74b94f11d5e23c478f54c9a2b6431c7878dc71bf62afc7bf94c9266a3af2836c6410a6e41b49b54e7f99ca346c8124f639a3a346475e4b1da9024b445d5916928ce470c6e6878b1c6a0ccc92e5481a2d2520472b8b1d23b649149158c5f2a0e))) (q (ReplayFast.packedGroup 6 0x461c8c2932d16fe2ddc1e285e71cae332c96892ac9e0b418c8ae8e511da218dc7338e6c9a5b488c7d14fad9abe275ca25537b969648ec9bd92851da218dc7368e67084a47749c490cb1f5a34b40068f05246e52047ae537ba0c639448ae531da63a39426fdce531efd52ee84191691fe21e242d78e2d16ae519aa64c9df16fd4b3e9679164a49b511489b4e459c8a4826904924d299252ec6b08dfb157e4dec8ad8dc724823dfc73a8da91a723a244298bd52022367c4ea8eb316c63f9a904cdfb157e49049bd915b1b8e52eca648d611efe39d47448da9249a34e490492eb1c32367c54a89d51fce1ae417984c9193e45a46008e9916fe15c45d38e711db238e472a531da63a3b427f3d4bb299237ec55f937b22b6371c9208f7f1cea36a45f88d391d12214c7f68fe71b623684969524da97653246b08dfb157e4dec8ad8dc724823dfc73a8da92412063c1c18de31f2644e49d5924d263e334421294f91d214906a5d94c924823d546fd900d29914906a0e92409eab5324a5d8d6103e6378c7ac8f551dce49027aac19529754deea6494bb26f607cc7aa8de3276d4dee9bd93bb1bf54deea5d94c91ac2456c6e38dfb157e48247bf937b248250542129169248a3004a0391dd27c23e8c785800d15e645e466a94251b3e08ec743908f1e864a82847d4bb280e45a4904924529923c2c8bc93e11f4600346b08af319aa509411d8e87211e0ccc3bd9467245e369c92e54159cce53248ad8dc71efe4dec92094bb1bf62afca0a94bb2992358466e9247070653b46f191a71f25491ea5d8dfb299205c455f8d611e02491aa0ad179282a46947484f4380223d0a66ed4bb1bf653240b88d61157e063c7809246a14f367c85354eda97653246b083831bc63e4ca769100a6f737ec55f8b2317f636a41eb935a9eeb3a1c8bc54c9a2b6532486353bb97de1c3c9dd4f5595f252ec555910129db30f491051a7955652ea9dac101276953266fd8abf19ca2cac1eb908a9e1737ec0b894bb27c2224c7d18f0b25d552ee8ad8dfb157e52ec8638ce5165653248454fb7a2d2519c7db949aa99337ec1eb8abea97752ec6fd87c9157e53247338425234e47749048c0122d24914a768f55291e3dd490e4f55a9762fbc6fd87c92992399c21291a723ba3d549bd8f5d22d248249228abf19ba40e47978af921be47d46d48e23249a2f3aa76cdfb29da47a492054bba992399c21292091802324c8d391dd1eaa4dec7ae8dfb157e456c6e38f7f29763a2461d912b1e5e33745878da713c6374490e4b0fa85e38d41998eb11cce109462f8b0f26c2472c90e503990d240e28d3d2092992399c2128c011bf62afc8d394b31ad2374490e54b3a34e5324733842522d248249228c0127ee37ec55f8c9307ae4e2c9178d271a563a1c90e8bcf2966318c65851a79bf62afca648e67084a0f5c9048da722d249149fb8b2b26b636a469c8bf1109a4d1c72f91a6a6b733a48454fb787ae369c23d938b1a4e48729bdd4c91cce1094a839169241249149158c5f1bf62afc97e937b210635a47db87891c5a4d6a9bdce8719da4dea7aad4c922b6371c7aa8f7f1bf6399c212916928ce0c7c9048c01157e456c1eb9293218e05c475c921d0cea1bf47fe915b1bf62afc733842507ae4a4c8639209180245a4a338eb9243a49149ff8d529ffb52ec6d49005093a396c7fe4d538dfa35a433a8dfb02e20c7c8028e851aa53ae675c8dfb22b62afc1eb9293218e05c418f92091cce109460091691d2e3ffc7348e971bf605c418f920918022afc44991e7243a19d49798d4719a13ffe8ee81591ffe3df490e4eb9930237ec8ad8abf07ae4a4c86392091cce10948b492451a4e4cac6d38eb9093e319275cce67084a45a46fd8abf241247745d394f923963ae27ffc6750dfa3ffa8f3cd272656369c5428ffe9c472e6469586fb1f754ed68b48ba701262dfc4ef92569eab37ec55f94c91cce10948b4946707ae456c7aa90c716565262827ce67084a367c290860b209d3d567aa8dfb201a07cc72f8ba49eab37ec920854909da19047aa93b51392388a638cce925ed3df68e58ba729f23ae65e78eb91d0d3ff669c8d690dfa3ff29d8d21d060642aa711cdfb22b6371c73384251b5252ec7bf864123ba49049048c01157e4e2486385491c46261437e8e8729f24872a5dd1dd1cea2afa6e8cd2726555326a648dd122b652ec9d890c71efa456ca648dd129764ec48638dc71bf62afc9d48f7f07ae4a4a7becf7d22f14ec6a2e9209180210946c2915b1b8e39b431b8ed11bf62afc8268f7f1cea36a49d891791bf62afc8ad8dc7209a3dfc73a942f0f163a245a68c709e130bac0ac8f08a76337ec6c893b11bed52eea648dfb0cd248246e88c01084a456c6e38abf297645e48f3924124c652ec7be9178a4c7431c82685491efe498ca0a8d3b1d21479e6fd8abf22b6439c9be90c6a97753246fd866922b6371c55f93a91efe2c8ca5d90e707ae479aa5dd4c922b637ec92094bb218e224c97854bba4822d346fd94c927522afc6c094ba9ba353248ad8dfb1ba245146fd8abf29ba53246fd854f1ba2266455f8ce51b0239b48ad8dc7259653246fd854f1ba226646be8c971e6a23946494f3597de3cd46a494e4a5973dfc6e292cb252652ec7978d8d15da4dcc9628d9f1c7e19a42ed8d591d5953769be9178a28b) (q (ReplayFast.packedGroup 6 0x4bf477693cb23ba2e9c5e78c7718e6300455f94f91d0e3edc4b38e0b21923dfc7c494669f6f05647168fb6a4f34e249344b1d98ee31cc63192fd1dda4f2c8ee8bab1b62365c2f58b1d1c8a48248ee85eb22d23bb4a4083331c6a173c57692791dda2bb42e78605066638d471691dd13aa365ca408f531ca23b4494286371a323d749fb8d511efe349c8db83211cae4b6495691591996179c8c34f539c8a482457685cf1bb238d4a408f5322ba418c8ee89d51b2e4fdc5978e451efe45748ee94811c1a2afca7c8e87213e2fec92590df27123cbc8648e0b1eb9427e70e909e9ea739b48bc946f0c6e35447688d27236e0c8473992651f1a3ee293ccc991cda45e4a3786371aa23b44a338e511a4e46dc1908e7313ae4994715871f1f712c7658e92791c8a4824a408e0d1b4e4b446a88f5d0c6e3cbc7b18ed1261639cc2c58b771ea62f0ca054b1da2d2520464c91791aa2526ca334b2f96d6383a9fbcddf17de489a7c6cddf1f194f2e9e593f71ced5206a40846d23ba2cbc9e58b1c965f2cbc8418df6965f2cbc76886371cda520410a8c991b2e45a45ab8c5f1c5a187c3028b41165e3b4431b8e6d2902085464c846d23ba45a466c908112f24aa43cf950696af414c06b94669683520423691dd098645a45a08b2f1da218dc7368e8716ae317c6fb8daf182a2ecc5d18cd11f4a18144c08efb1cd23684a338d2f245e4ae497984e31cae321c9d14fa5965e3b4431b8e6d1d0e2d5c8b48df721062c7462f9481042a326482880d728cd30565978ed10c6e39b47438b57182a30047d28b7e982b2cbc76886371cda3a1c5ab8b2f1da218dc7368e872622520410a8c9908da47748b48c5f163a37dc5e79083182a38b482a946696af52042618b8517022d5c7d78b2b19da51faa40cb2f168252049428ed10c6e39b46c98c01173636445bf90b1177e364c6fb8d91179e35c48588c0116fe2e6c8b49083163a317c5978b4129024a1476886371cda399ca1485af0d7a46faa14d3210d7a50a48d88605223e3adca3381cd20aa3e2c64c8d9f137e212c7388fed22a609a417c8175241633ac7e54bbf9d0e27f42ea851d24ce3ebc5df8fe516b62cd413b8bc501ee45f48b08b7116de16b48ec8b21169136465cd8d91165e3b4431b8e6d17364c447438d93176233448b48df721062c7462f879f28ce29cc6a38e2f20a1364671191dc9737364c73b8b2f1682520494291f521622ec45cd8bb9176a36427d2cbb117362ee45da8d9199a239dc5978b4129024a148fa91dd1bee420c58e8c5f18023b4431b8d91192629cc8288333130239a46a38d9f1f4942c68ee8d93179e2e2c6fb8d71172937de98b8eeca24306a48904b1d9cee4bf498b8eec9b272d5c59585a71732364a5abcb2f1682520494291db248a395a5a0d50722d2519c6948b412a0e45a4a3389e31c6a470a5a0c33316822d5c3c54b4193c6470a597d2091c8a2cbc728915d20c62afc5b58b3b1f2a476c73b8b41163a2e640e68df71682359c62f90b09bef39cc37292b9248a37dc9178d0b28de3b7c4808e871c4a3f646ae923e9bef4a6c6fb523fa5fa52ea9bcd15d20c62afc5b58b3b26f23e527eccd9f165e39448ae9063157e2dac59d8f9516821e7c0a291dd18364de69c4926902024de2597d20918be2d0482e8e7326fa2cbc858d2d122d2519c69490b096834c5c7764b37a2ba2f5c86490c7166e44647454b3b96762d049344fdb9fb6130c7ec4fa58f3e0cec7368f5d1f4a3a1c55f891b1dc62cc458f91b719ce33ac91f53a39dc6339c60d4f1d9e9a3b72787c78b1c6a37bca1483331e1d491637290daa47733b40f78d2f1dc54cb6831932d084a399c782537ba63a4572996d32d26f62d2c91d9063167a45a4922915d1ca24a1476886371cda399c78e8eed2746334446c8515246a00341dc8de31e7e2afc2338f1728b641e48658e711afe2f541038e7f1ee548d659e93a319a245a49228b4b24764dec996906322ba394494293e124694e8e831915d265a39449428b3d169648ec9bd8ed10c6e45a49228c6327c24e8c9538f6f1f26300c831915d265a39449428b3d26f645a492293e11f262bcc66a877b18c62cf45a5923b26f64cb4831915d1ca24a1476886371e3a39b48b4924527c230049538cd9157e3a1c409801129e64ec48654c03801a3d74758948125a238827b7cd4f099646fa9d1c77b27453c768b4924527c2358c58e8f5d1916148478e8cd11ae23dba78ecd631e3a2bcc7708e691fe2351c6b9907ea65b418c9968e67084a45747288ed10c6e45a459e924526f62d2c91d8c031b82334428a8dc72196456c7ae8999112647242a494f302e223547248e8506ce35447574dc7944a4c528adcd03157e47265a5923b26f62cc4199932d1cce109459e8c031e723342601d37b09964cb4733842518c62ec4831915d1ca23b4431b9169167a49146d28b4b24764fdc60183330c0a2cc477d9427157e48aca83948f1eba2e7c72b4c03a6f64cb4733842522d22cf492293f720c645747288ed10c6e2d2c91d8c03157e33a48e49346980b321c74351c99aa247247ae4c03a7ee132c63191691806301479f906f182a46b46bb8c432a0e2e947ae532da0c63c1673686371da239448ae537b969648ec831937b22ba3c1421291dd22d22cf492291f504ee300472892f721be341467e8abf1d82) (ReplayFast.packedGroup 6 0x53dc4a28d7697d352048a692d1175648c49a386051bb20ccc8818e3522f245a45cc8d27245e3744a3391b71d0e2afc4eb928b093e36342e48d4d1a9e2fa48108bf9217548a69148eeca29b48c48a68bab268e381461c914d22d238ac4eb9466987330e471a8333286d30e68b494670e3e153c5d58a9922d230e49278d35240a43bc953914d24624d1c19991092206260430f8d851dda349c4cc928b13ae127c6a78b95218a2ecc64490132096367c20c809b1b4244a476f92fb1b5a304c5e74edf9c8a4a1476f946f1ca2437459b8b7f1d0e2bd46738efc991325e4644916b1455493e71694369b0b493c6c251ff8b9a53da599c9990832172459952fba5f647fa6c2d14d22d2470ca33524fa29a48c46b3924ea86f2eac9a85231a5a22eac9188e3506664d4472291dd21de3834a408f5d1e5e50dc6c285531c8a52047ae86371da239448778e0d1e5e45e48ee92311c6a0ccc9f78eb10f122eac6c28b7b235640d48c191851dda2d846848cfd1a2e334c97b920b1b3e05147198fd0a86f48c471a8333175647748b484e123ea317ca1b8eed0c8e3c3a6c2ce451b0a48c471a833317563cda6c2c6371da239448ae906321de383479791dd246238d419993ef0f162eac6c28f7f1dea3aac86f8e771802388c9258dc116fe112463194271f9d48c672291dd21de36147069481255a48c46be8b75285a362c7ae86371e5e3b447128e511bb634347658c711cee53dc8fa8d76a4634ab48ee90ef290245a49188e511da24a1466586371eba49948aa922b22d2470ca33522b9dda48ac7988f7f22b234345d5937709c2461c2f38b7f1a6a3d3c600522b9c56275ca3352319c8a4ab48ee90ef1c1a520491891dd24ca3a147658e7718023bfc77691c3245548c67ae86371e5e38946869231157e19a45958e2b07ae49d2918d15d20c62cfc7078ecb16f6154c91893f9180135de10991869b1745a438f8e2b13ae519a7a7d2051e9d4fbe5d58d9727dd34d652f860526a234d299ed2a70ef63e4a5fbd20529222fdc85e50efa2d2519c96890eea3ff3a1c8ff524f8a42493a669d16928ce3d147f885ed1ae24702742d15524ca2cda6e5ca2529ed43be5d58dcd1abe4704877928aa477359494553a39a5e48ec9d15279a4f2306a5e6c60b1b3e413c7438c1b1a5e2f3457a8ce71dc5457e6b1886f22be372c7f94bcda1062eac6d08b8111222f3c6318d71179931c69c48c711835313e8b4946719162eac62f815926fe47046b88c4f02b21e242d78e2d1d0a334c8298c4d1ff5313e7a28c4f1896414c302898119a64cf262dcc5b073a3ac471a8def066641447c08d8b1aee191c8d64e3b9c1a3912583cb0722d210947338e6c960f18dc76850bf9672399c2129481217e2c1a59ccb071cda18da583cb3f1da2394259fcb3f160e2ce4934532da65a38ea77ccef90c6e5434733842529023d7277ccb3b1da23942a86d50d1df12cee5828b3a975736c45d593cb1ec634a477691cb1c8a47746ee8d5117022e148b494671fc2349c76892850c6e34647368e87129e3ebc5c890229fc339448ed8ecb1d563f84743946f23563e247bf4fe1929e3f826eecb81170a52048bc8f5d1d0e18dc4a78fe11da239448ed51cba902472c76886371eba35447368e67279647746d88bab250a46ac7b18b8717022d0c59e8b8322d2317c0ac82eb28ce47645d2833313022cc458f8e971bba3dfc7c690691fca367c3ab8ffb0a1239c28eccabf165635445cc83d7291e47645e58e6320d1472e7b18b43167a4f2c8ee8e5123b63b2c8e5948f29f93d8e7b192d11a7e39dc8b492fd1dda4f2c8ee8ba7179e30045bf8b1d18ee31cc6318d6d175636c4a408b6b1ca23b4494286371a3246ac7368f5d02b22f0474382eb23de52047288ed10c6e3d748b482f904ee301c80d9466a3df461c2f38bc519963fb48f78d59255a367c714878b259e52449e990ba96d73d8c9688d851cee45a497e8eed279647745d38bcf18022dfc58e8c77175636c4a408fcf1cda3d745b591cb1f2245a48ee8ba716fe4ed46389389164a3c2460d53b5a9ee4ed492b8b37129e3c2277fd3b5271253da5e0c51d129e43ac5e08fe49e133a1c54c91551aca3c227e7ce451dda383431b8f2f1da234648d58ddb230e13ac5e28fcf14d23bfca7b4ddb85f209dca7e94f69ec7482472291691cee4bf477693cb23ba2e9c5e78c7718022dfc5d58db11c1a3d8c8b48e7725fa3bb49e591dd174e2f3c63b8c7318022dfc5d58db1290239b47ae8ddb1ca2395c9428d1d16ee510c8d5940b16b205d46c485e71786332c8758e8705d6301c55f8f531f6e455c15694cd080235349d94ddba41239dc97e8eed279647745d58db116d6472c8d592851ce63e446ed4f638c6e3cbc7b18ed123564c2c7288e7305f205d413b8b7723be482ca7b940b1efe1f242f3870f10d24a2495a8e251e9a3b1c76e4c0782ea09dc6039157166244642818e0b22b1301e1758c07246e53327c8c7cd10a653da6edcb79260d2daea408f5d1aa245a473b92fd1dda4f2c8ee8c0116d64ed49c491df29ee3dfc7c4946696d752047ae815922ba418c6a88e6d1cee45a497e8eed279647745d38bcf18022dfc58e8c7718e6318c6d88f5316d62cdc70783631bb63a1c28e894f1fca212c7c88c989bb70bac70589851bb6400a7a9d4811eba354473691691cee)))) (q (q (ReplayFast.packedGroup 6 0x377c7ce9057188e324a7abccd11dda374455f4b4d969a3d5c9049231216a39cc76886371cda45a4a338b831aa2056475780d51cbe2e92757cabf1d5e0bac6024f57963e0ccc7ab4b4d969a48c485a8e571eae38b476e8d51175643d4993920921ea2fbc5a69231216a395c9438e771eae38b476e8c011ce63b4431b8e6d19a23bb4693815918be2eac77f8d1f23ba377c9428e971b1a0bac743830319ce3db463d849329ee2dfc0d48b5ea64f2cdc1b193269d2f48247ab89811d2e181491890b51ce63b4431b8e6d22d2519c5c18d5102b2317c6688eed1ff62ccc4b48e8724c22bd41818ce71b423db26efc3331dc2377c3028c271f26352c81e8c0b22e543d69048b4d246242d472b92871eae38b476e8333180239cc6688eed21ea3ee473b8f5706663b846964fb9a50a44847dc50f5a2d2519c24f8b4d246242d472b92871eae38b476e861f046243d44c08e9706664424883910318022e0c6a8815918be33445d58eed166e34dc77f8e65200a400c8ee8c510a124a7464491949eaf45a45d29466969b45a4a338ba513023a5c1998ddf0c0a48c485a8e57170635440ac8b4d254e3d5c8ef8abf1d5e2ca46748d8d21153d5e9538f5725b60c7c7578f7f200a36345918e16a16b45a4a338ba513023a5c19990b51da218dc7368e6719a23bb41908d1d1a4e45a4a338b831aa20564917948f27163a1c94c8d8d15da207c599919b1ff647744b485091f8632647388b1712763b1285ace4519a23bb41908d1d1a4e45a4a338b831aa2056462f8e51174a0ccc3028981216a37b474b922f291e4e2c55f91db1b1a2c7c5988c01232e400c7fd930116ee2de44b48f7f18ae0d8c60d8eff23ba2ccc6f98e87238251bc2b8908697072e2c9048d9f1aa205646688eed246245a4a338d27170639cc72b8ed1174a18dc1998e6d1dc2399c663920924622e0c7398ed10c6e39b47338e571b3e3344776937724ce48246688eed26ee48c45c18e731da218dc736916928ce2e943028e5717560bac4c28bcf1b4a056462f8cd11dda2cf45a18b81170e476c76592111c6e47625e7cd79179d499e743851d29f22bd493391db2746300455794c921d62dfa663d1dd0ac6224c20c8e711d0e2bd466393a31cee30042498f5116fe4a7c37c928503523f726bccd7919812e0e6688eed1a4e367c68e8321291e408c9178b831c8a33447768d2706424e2c42a922f1a3a367c8118bbd1fbe523c5cc8d5118be38342b184191d0e3a44736946d1ce218dc73b8c01101639345bf8e251b7a009c8708d5728dd2e0e8ee94c918022e0c5c2946d1b66399c743919b130a19549528e710ef2442c82f529fa2d23a0c7a8929f19a23bb46938bab19962eac6ab8f929997332c4058fdf1fba2e449d18bb9179e2e546a78f929ea3482462f8cd117563bb49188d091a32347473992851ea20ccc7708f92a99333447768ad3299143ae87586f91ce13346722916928ce334464592851ca252047068f2f1eba51bc7ba91dd189e127c37e8bcc991748247229231290245a45d58d6319163be485f91791eba18dc7688e511ce645748318c5f21063c44a33935f2382127c6cf8d7120a23ea48af83330c0a26047ca8e251dc2509c7348d0f120245d46d086bd1fe636247438dad1b6a34bc57a8cf71dc5322e6458d631756317c0ac937106663b847c94c8b9ac62eac6458cd3000e3b845d58f929eeb39147ba8cd11c1a52048b494831eba3cbc6b1946718be420c454937f1c224702a41cc8b1eea45a4a338bab18be520a7bad209246252046cf833b119e14847ba8ef9217e45e47ae8e670c6e39c47688e511ce64574831940b2902321c7ba540b98363e5468d8ce70ef24092668ccd128160cec856540ba8162ddc5b3930b16763344a4090db17322e3c5c890ad1b3e3dd463d93a3190e023460d926919ce2e22856ccd122d2420c62f8bab28ce520ea4190ad189638b48284f758f3e14847ba540ba41233449189481281639ca985ccd129023944a05ced10c6e3d742908c4e99a345a48419231290247746688e511cae3b445bb8d150c6e502c7368f5d1b1205649859467093e526c1998ca51996313c82794652531329688191051aba1d4c5fa8ca522194c2e55f948119a2394476886371eba39b48278c4e99a347748b49083175652046688abf261647d43c88e7723fa3aac79b948b0f924c9aa45c981242239a467288691b5619047f5948b22f2367c7338f451ce213e4a334eaba3ba4c2c8fa8e771d561e447bf8b7b260d4c2e66891dd21062eac98591dd168632446008bb31c462dfa985d1fd2616154c13b817523be438c9de530ba4122afc8b49083246252048c2930b16f618dc7ae90df23be3e24a3351fda41245a48418bab2462520468a8d0d1ce6332c76886371eba0e3c8fe94671302127c18f886f22513e267c48f7e99a347747658e77180247d46688ecb1cee47d4600915d20c62cfc841938904ee29a459b92f7261a35a46828cfd1c1e3b048c3870f16fe2f3c5e28e111b3e3f8a668d4f719222ecc7118b7e976739dc8fa8bab176613ac92b8cd1230e367c6b88d09297548a6268844d29ed48c65d59231245239148778e0d290245347ae8f2f0c6e4b445d59231268e0ccc71a8ed1255a38946868e5122d22e2c5f494671722275c91d928b1c56353c9e98b951d962cdc5e780271b8e) (q (ReplayFast.packedGroup 6 0x41bc5fc8dab0e3e45e49be93791f2a3a0c1db92a31ed63a446cf9016a5174a2c8a74dab9c561fc46d552959cda18dc7688e511ace50b494a9165255a2e846c1871f1c4a345c6e5917926fa3e541db944f19ee338c99d8ff69973372c65c944f042647ea6e5c9451b9547ee67194f697cb2f948fd906ea677084ca7b52f59b9a4bd46478c67291239b431b8ed11ca22c8c9958e3b1e5e394c5bd8dcd1bf6387c8bc933b26a20ccc598949f1f994bd66e6820b26564cb46fd8e6d164638ec797863725ea39b431b90411da23942820d32b265a37346fd8e6d164638ec7978e0f2676410297ad17925ea3b4472852f59b9a39b431b8e0f16f60a7497a8c5f1b0e4ab46e18f0f0c8e3e7297ace2529b64bd4a7b4e1f96f60a7470f829d16f64bd270fce1f29ed394e9968e6d0c6e3dfc7298ff9294d4bd62268fcca67737347368637023607f476c8c5f26a24cec6e18ba129b6191497a94f6a0832dec736863720822dec956878b254e527c7e650419c4a536ca7b844d1f9937ee9968e6d0c6e2cac59390411bf54cae736863726562e7c682932a973f3b447398abf26f6323c633914f173e19a46d38bc9178e50bc3c58e351d3642f4199846720e23134a0b4b9fa51e2e7c8bc4d059716369c5e48bc71a0a490c3c590bd08ce490c7588789078a393c3c586691ace2afca7890c321360e1c6088067237a305c86291791ada33446648e40a13753c4515909b18962c2c8624d059cda18dc7688e72a6572afc59583d726563414845528fa6fa4a3c6594b23a75639b431b8b231da239446338c8f1af23d748a78cc10dca45e45d283331dc23e8c996815918be2e8498d8e0f17de377a660cb2318ce323c8a7932d1cda18dc7688e511af23d749178e91198246649db877b1bf245e495c8caf1a1533069968e6d0c6e2e84a4c8f9525564c6c4808e0f093e317c7128e270e1e355ca524d0b9a1633047674df997de37e28cccb991c1e2de45939199230233fc8db932b15da3d12591d3ab1ac635e47ae8b231b4e2c5c7c9800d1c5a3cdaa4ccb2b29313fae6cf860b1fd6339c7484b179eba35e45918b171af24cb473686371eba358c99e8e531efe2c8c6d392c317162e3c5c88ed11ca24c6c5d08c7b1ece2c9c5bc8d63184e361ca328f95190e4d6c74894f71aea4c8470f8c211b2e49f27b3cd631c4e38947b391750ea60034716913718aa414258bc6e522f14c6e736863716f22c9c7688e51263652647ca8b1723fe51ac7a551ffa3fe40b2828cc5320a12c8e9968d63164639a45c58b23265a39b431b8d311742346c7e191811b0648bc5f78b6f1d22182ca4c8f951202358c99e8c271c4e3d9c8ba8675077249346a18ca69cd345e482e8f951cd241747ca8d1b2572466c5c98fc917de365c10a8f931b9e3b62734cba1276e1dec5798de319aa39a44ca92b9245e073467f8d0b1d22466c0a28d3b1f923c5462490111b2e11b491090b70eb6404aa4cc3d7293134c66b193b706c61bf40068af319aa34c2591d32d1cda18dc6b1933d1ca63dfc5bc9199230233fc67e8b231f2a2c5c593938b15da3ef2591cb2307ae422a7a2cf95162e3ef27b3cd631c4e38948ba800d0ef62bcc8998f671cd22fd47a290bb17ce3ba29bcd37d145a4de29bdce6726f53c167338f04a63b399c98e924a9c1f2ce47074b2d9cce2cb2852d50d214951267339448a8df399ca378e44a4134e849044ca7994e3912a3ed48128fa39028e9d50d23a53a466688e909ecb2ce47b24e6d9cce39b2739ce7324113b666688ed8a2f3399c8bc4f95aa1a2ce47ca4e259c4a3912849d50d1672424a713ce271c89373673392091cda18dc7688e729af348247338e6d0c6e35e46e68d791eba4eac7338d631cda18dc99e93691b4e470c7d893be9b9b3b4473993ab1abe319c6478da7229e4a2c758800d277d470e69f8d63267a309c61e91c31b9a1e2c8628d7118c62fda7d8cb8b001a1dec71691371f6231548284d79a75648247338f5d1cda18dc6bc8e671cda18dc6b1933d26d2082c6688b8b1ac64cf4613922f1d2235d477693be9af3323c7688e731a7e357c6338d79229e06ac8bc93bf267a309c3bd9477195e342c7678c6317ed3a0e910945d187a3a0a6bccc671abe323c8a78dcd25164bfc3c58cd1245e35e47484c6798ce31ac97f4eed9a7e00343bd8eb117ee470c776524d801a49343bd4ba19cce39b431b8ba1166d4c866ba8d3b264243042d74ba19da239427aecf5d174252ba8d9ce4d18d646cc6de4c7b99a2367c37e860b18f632ca5d0d3ab1cce2afc5958da71cda18dc7688e5120ba0f5c8ae9179293205645d08cb319d2422a6b9cd7526413d167f88f451ae235cc86285ed226d52be7ae8da7295e48247338f5d1b4e39b431b81951da239cc6af8e211d6200347ac54af9cce39b431b8edd26d23ac4a574c7b98f63a427aecabf16560f5c9958d0521152d369258f7e9ddb314c89b4d03a6fa340c6594b399cce2ce2a86d50d1ccf399c668c425290352046688eed169a3d7431b8ed11ca230049188dd123b548c67229209180252045a68f5d0c6e3b446688eed246239cc68e8e0d1eae3cbc5bb9196980348249189481169a3d7431b8ed11ce633441908eec9eaf3d5c9049481169a3d7431b8ed1246239cc6008c5f1ca245748318cd11dda347485f8bab232e2de47078bef0e1e) (ReplayFast.packedGroup 6 0x44da769d1790fee466c7ed870f1b3e1154361927189b62e849388ed31d213b769df948f164537ae434870f157e39b431b8deb1dba4b0c7a6936b2426340c8bc4b799ca64efc55f948f1645394e72993bf16f22c8c68e8321232d4efe6e693bf17162c8c387931717de317c8bc871f0bb62fac88790c3224e2be43c58e7920f5443e69f8c5918aa3ed41998e351cf2443a5f5c5db13ae2fac5d253bf9b9a2c8c9df932d236a36c42708027035247447418c29229e52249328e53093e2dec736863711523e049b2923b174237147ca8ed11c4a394465c5265893e4c5c8bc8a8524ca381482951b5a77e46d45918abf262e37448bc8da7179246cc6e68b8b24ca1e2c71a90c306662e925e4cdcd17924efa8dad1b51ca5474601381a923a1348e1398d231c0e4cac6fe4bc9957e2f245e38e6d0c6e3b447828e510cd24a3c3c583c51c6a42f4727833308ce53c486f8e831f023ce44de9280a1bf2c8c86f91ab16994a3e55f942f251e45e42ed92649f0322a462f878b1c6a0ccc7c0934720ae311c86151b5964639b431b91b51da239429dfcdcd28de2c8c98b9179277e4d44a498c3d1f5a44043c553bf96464c5c8bc93bf24462c8c98b917920123ac47ac52239ca6488c61e8fad22021e2a911ce852446317c0ac85db229e31545838fb51ca20ccc71a9154a77f2c8c98b9351a2f24d441998ee1277d524e38f8d5f2446176c2569493229e459462a90949d0b2aac9118e82a3a34744726515593aa2c8c8aa8e851c6e024c9b992789eb33b740068d5f032a3d62995d0c315f1458e4eb9162a81f53e47484b239cda18dc591940f265649146d88dfb1a2a2ddc9048b591da239448be8abf22ba48748fc8b2b2a16474c8498dd904ee51728becd1516ee45f45ac8b6729ee2d4c5cc950b214a474c6e58b8f232d45769958abf20ba45e48ae86fd21b64dac7c18f1ca1b739b4591940f265637ec9228db11a2a2ddc8be8abf17322cac5b390a52a16474c5ac86372412436c5c78dcb263a424c7bf8dbf1e622334741515d9cda2c8ca07932b1bf649146d88d1516ee45f455f8b2b2a16474c5cc8b67214a18dc7688b69293239448ae92091f4e32cc4348b3d16a232fc2f38b8f1a0d372e59e8b510bce341a6fdcb2328dd49167368b231c763cbc99592451bf6372c7368b231c763cbc99583632a023b6a6fdd2f51bf5491692291789bf74cb473686371da239449958b231c763cbc5bb8d15281e394c6fd92292a16474c0cb90fd2452487ca7394f6a1fb3e545b690fd215e2ddc8a84edb96ee34548cb4dcba65a4bd473686371da239449958b231c763cbc5bb8d151742372c76d944322f6436c9288d891b4e360c98d8f2d1b06369c73686371fd6360c736863726fa3e54a328b1b1c4a4a8c7b58d5d1d22367c7f84feba2f23faca4c90429e5b48746478f2d18ce47dc8a78dbd29321b942eb8f37093e3e548bc945d0c0a2604a328b1b1c4a3dac52594810a1244a2a40d48128b14c6e995932d17424c6c72950439f2a519458d8e25208635746738e911fe335d47f88789000e16bc89991051d3532fe55f905d22f214dc65f87831c9e07cc5c58bef1ee248bc6c18e9129e2114c3058b13188631346e952f59cda4cac97a8b771646503c55f8b2b17922f1c9bd905d2a1645e45b4910302e235a455f5103991e319c8a7849f15922e941999103181a119c2294d699ad2436c6438da71d2235cc6e48f00a6f74dec59583d72932422c6748cb2967b2cf45aa90a91a563eea7d3d32b1cda18dc904937b293232cc8648fa6a5eb2c8ca37532ba65a2c8c99592f51b9a387c7368e3b1e5e36c4a168d671cda38ec79792950f160f147818e4f2a122e8445e8deea85b323c6339489285a38d41998c83229d50b66478c67291250b46338c8f1cda18dc7688e511a2e372c8c39489255a389410985e729ee4c548fb4e1f9cda2c8c97a8e3b1e5e37349958db11ca637ec5bd8e6d0c6e3b4472892291c3e46148c191791a1234346c48e25053e512c3c58be5078950b6a168ba0aa13359c73686371da239446d88d171b96461c6c495091a2e39b431b8ed11ca2372c8c3829f13ae389410985e729ee4c546148b8b21855426a8490bb17ea389410985e729ee4c546148dc29db7345c6e59184a52b028c94a4be59e06393c74dcbf52a1242ea6f7ceb11bde3a6c46a801517c94bd699592f51db62c8c72f946f191e3c146338abf10d241349d4917926fa32cc86f8e83190a00546f7948916e93b6e5918e5f28de39b431b8ed11ca2323c7828c671e5a2afc5958bc9178e19a476d878b078a3ac471a90bd1e06393c87b88d50666119c93a8c67174a2f7a93ad1790b4e4a3c93a8d650a92494c83b838714564d3c813849f0592467283bce2520ee2dec7bf924b21be376474150779a1a36c48be8d890bce41dc63e8dbc9bb328bc4de92fe9db72afca17928f22f23b6c9324e5f978e2f246b3937b1cbe1e2c85e8467078a393c33494f11b871f5c42e90c49cbf19a455f942f28964a3c8bc52f59cda18dc7688e72a6572c8c9968e6d265638ec6e68f2f25ea397c105932d1cda2c8c71d8f2f252a38d41998f369cbf323c63394891cda18dc7688e5118ce323c72f8e3506663cda72fcdcd1a7e39b431b942d1742345c6e58bef1e6e317c19986051cbe370c6ec928b1a9235346a7910f2922))) (q (q (ReplayFast.packedGroup 5 0x35847c98db11ac644e469c912517f62fc470e91a31d2211244269311210a4bfc6e08c29160e34747418bc11e0a39444ea90631c1d50f6a1e8f0520c550f69df946f251a518470e8e91287a2df47ca8ba11cda18dc5a593bf19ce2fec68d8d6328de51849468ed11c4a3944a2783b729ee04048128e850606319c8d74d63a77e51bc946800d28c2358c6d78f9296fb4efca37928d190e3874748546fa8de2fec55f8b7d20ba45e26d7cdaf27552df69df8abf16fa4dac6768daf275634f2676cced157e523c5a58c871d220bac7368637258648747688e5129322e943fd90c9241626048958b3328b934f69df8b7d0cea358c55f8c871d22287c69e82eb0c1635d480c4b7d957e2df40ac8c5f229e358c1bb83f10c16514a8a7d48f229d2df66438e9099db05c4a068e9119da00445be93ab29f23a125bed3bf1ac234e45f88f9316fa1dec57991bb19aa36848539202a6d74efc55f936b1bc62be49d58e85263e503a6f1cd6b277e2fc49b58de315f207cc6a594449bc74efc9b58af903e6378c7c98eeb1a9e375c8624bfb97f63734a3093bf1abe48143c5916317fa2ffc9df912520de2c7c6a08c59171641faa30d3bf289251826a5cde31a963e4a5fdd46f277e2fec55f8e6d0c6e3104a23900922f24df48638e8b277e2afc595900922f2169c9928e6d0c6e4b0ca23937d21923dfc8458cfd19ee2e747489409262e355414e8d5f10a63efc5b0850d16c62d7476c92770d864ddc7eb8c5d1e193f5e7eb8fed25da317c1c5917709ea3ddc71252779abe4eac93b8e0522c53556742931f1aa94c5e98b914e9d173a2c7688e50a0134efc6b58bf11a7e40243c58e35288a0ccc5d28b8b2185453e6338c8f229d310673686371da239ca6a0d3bf1ad62fc46a08c4118a641fa855d3bf191e368450f8e9109b60ef48554bfb97f64efa5a5cb4b277d2ff65fe93be9ad735ac9df4bff97fe4efe9df932d16ee2c8c68e8321232d4cb659193bf1a3a36bc9968e6d16f2394c6f58e3b1e5e355c7ca919b265a355c7ca8e531bd639b471d8f2f16f236c49df8b230c6e12b45f78df91742349c190938b245e4aac6c68e911202389a8cdd1790fee466c7ed870f1b3e232c22a92709aaf4efca478b229c4f317c7128e271aae4c3c8bb94a51e261dec9308c550d7a43126f5d46f1bd6394e72993bf157e523c5914b7996464efc68e8daf265a39b45bc8edd16f237aca374edd9c763cbc76e8f951da64efc59190231ac20d8c64d8015064248bc66a8f011d21408e76e8ba118be12b49968f9516464efc68e8e6d0c6e2e2c693832120464aac04989011d0a38947138d57261e52940068c55093e) (ReplayFast.packedGroup 4 0x35ac4348bed29de348a99ad3351b9a2ffc5a5946f1cda18dc8318ca11e0a2cb47688bd716f6394468b94f719f6251c5b6506397fe2ff45a5946f277e39b431b8d65240a1e2c6508f051da2418c72891d529ee2deca6d8e25053e512c8bc829d19f5462e736918b29ed2cb65fe8b2d1eca18dc9619062a66b4cd473686371da239cc33489af17d64cd473686371da239cca178eb11ad64efc69f8bf10f16511455f8d3918be38d497e90ab23752fae5f591789d634efc6b58b4b28de4cd4739942f1d62235469f8bf10f16511433490e7135e35947288e8308da51f46908b7b18be3dfc8ef82f91c6a36c46e192571fda3f445b286fb230e34648fb4d21a66a39cca178abf0f162cac6b593bf1a4234fc86b8b692a1538d671a833326c2316c83f4beba77e2fc462f8beb0bb60564715910f1c6a2e2c83f5335969651bc55f8e6d0c6e4b0c7688e511ce64cd45a5946f277e2afc73686371da239446438e911b8a4df46728f7f22f2477c4a292c51c4a3bcc98f878aa66b432490593351efd3486690946f97fa2ffc9df946f28c250f46b08d39240a2be4946800d11aa19dc8928bfb242a44e46b18f931b622fc470e8b0723463a441b184490c8e2134988908525fe489c6e08c291a3a32f45e08e82960f2ff45ff93bf28de4a340069461287a)) (q (ReplayFast.packedGroup 3 0x321c748905d281a45e25a5cb4b1a2a51bc5958e6d0c6e4b0ca4c920b21922db47bf4b77a66a2ddca374d15a66a3454a375335a66a373499a8e6d0c6e53bc7688e729b9b37349df946f1aca2e8468b92050c0a2c7c8c5894517fa51bc8d98e4d18be1c3c8c3946f1b62474479b820b191d461e8c384eb1b7a0b247da839d055241fa5fecbff17fa4efc6b5928d1c2a481457c8d651742462c70e878b224a2fb473686371da23944741937922f214dc62f907a9c3b51bc9df8d1717da0d344268e1d197646a4748871f19de3d0442d9178a3172d2c8c54d65a77e48143c5928d11aa19dc6b28f47117a0a7c90b54efa77e) (ReplayFast.packedGroup 2 0xb2d1cda2d646d893351b4e4812596ce6d165a2c9ca378d1516d939b6736918a965b2cb46505205a40a3cda5acd46f1a2a2ddc5ac5335a66a2ddc68a9196a40b48143024ca19cda2ffc65052059cda48149df4e6d9cda4efc55f93bb15f24c7c6438e909cdb4cd49df8abf1cda18dc7688e511696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180050000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180050000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  exact peel_all [8,34,46,58,66,77,101,102,106,160,162,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b80,b81,b87,b88,b93,b102,b120,b121]) rfl
