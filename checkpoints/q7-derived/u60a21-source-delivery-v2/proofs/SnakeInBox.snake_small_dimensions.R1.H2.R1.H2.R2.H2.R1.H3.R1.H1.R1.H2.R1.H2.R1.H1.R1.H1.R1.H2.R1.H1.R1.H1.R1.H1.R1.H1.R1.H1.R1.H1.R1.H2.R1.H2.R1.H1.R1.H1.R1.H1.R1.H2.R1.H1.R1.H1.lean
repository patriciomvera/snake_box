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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 96216999387271)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4440533) (leaf 120406926254107)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 66524279136309)) (leaf 51944013910)) (.fork (leaf 53332555767837) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 43891023967)) (leaf 124808194449539)) (.fork (.fork (leaf 4276505) (leaf 140204577906811)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 99509359386645)) (leaf 103915996749877)) (.fork (leaf 55073325) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 135805324288227)) (leaf 54494462076)) (.fork (.fork (leaf 4243837) (leaf 1105924)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4292893) (leaf 130306155323469)) (leaf 66526426882133)) (.fork (leaf 76425118900227) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 40266702889)) (leaf 127008023060679)) (.fork (leaf 99516339658901) (leaf 4276579))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1064700371882249584611597336622)) (leaf 53582199)) (.fork (leaf 4555253) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4407683)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 120407060602907) (leaf 118207768879239)) (leaf 4506063))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 141303956299993)) (leaf 4342043)) (.fork (leaf 4588027) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 451026428647)) (leaf 123710025179351)) (.fork (leaf 99515801968661) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 97318389293101)) (leaf 871577492225609516479488393296)) (.fork (leaf 138003407855771) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1188499817268455151218130681952)) (leaf 4587977)) (.fork (.fork (leaf 141304224751841) (leaf 871577492225609516479219892256)) (leaf 172))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 445120127705)) (leaf 1109271653573455062324326301760)) (.fork (leaf 16079734143533146123) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 123710025179345)) (leaf 136904835801289)) (.fork (leaf 4325729) (leaf 4555183))) (.fork (.fork (.fork (leaf 57056031) (leaf 66528037642313)) (leaf 732911280207620468745741565960)) (.fork (leaf 106114751783085) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 118210990497927)) (leaf 35736342732817)) (.fork (.fork (leaf 53565813) (leaf 737863646672391243276268879882)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4243741)) (leaf 67627683438675)) (.fork (leaf 4243811) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4473305)) (leaf 52822711)) (.fork (leaf 57662313) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 990414902064898750246649167888)) (leaf 4227333)) (.fork (leaf 140204713140347) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1025081454921766890906921844766)) (leaf 4506061)) (.fork (.fork (leaf 92918464454791) (leaf 7129)) (leaf 56859399))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 16084304263614980227)) (leaf 134705544077493)) (.fork (leaf 62127843385361) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4243717)) (leaf 439079592649)) (.fork (leaf 4571549) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4538769) (leaf 4366867)) (leaf 1129071441495734758279361364040)) (.fork (leaf 35737953558581) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 127008962797667)) (leaf 4407759)) (.fork (.fork (leaf 54663675) (leaf 57432909)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4555237)) (leaf 1188499817268446144018875940960)) (.fork (leaf 121509793800269) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 119311441764563)) (leaf 1143928535060736335292688089166)) (.fork (leaf 58384725) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 34638307581975)) (leaf 74225826193411)) (.fork (leaf 70926889525345) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 140204578824415)) (leaf 137997233119347)) (.fork (.fork (leaf 106115691372719) (leaf 138003542139035)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4407727) (leaf 15971647750865510403)) (leaf 139105067163771)) (.fork (leaf 583) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1257824460501553204927940493436)) (leaf 114912724066449)) (.fork (leaf 127007083520135) (leaf 4571545))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 69827109511223)) (leaf 4268551)) (.fork (leaf 80814775779332) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 475188568873)) (leaf 615)) (.fork (.fork (leaf 55614063) (leaf 47380054034)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 67626072694811)) (leaf 629)) (.fork (leaf 4456905) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 1238016210762704572061983604852)) (leaf 55253571)) (.fork (leaf 4522423) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4522395)) (leaf 18144022437905)) (.fork (leaf 58384761) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 92919001391241)) (leaf 645)) (.fork (.fork (leaf 453979579121) (leaf 732911281978543932467369508872)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4227393) (leaf 106115691323567)) (leaf 4210959)) (.fork (leaf 4538777) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 911196409186092210183895384112)) (leaf 639)) (.fork (leaf 53008689) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 812149115899509319876720754696)) (leaf 67626341195803)) (.fork (leaf 69827243729007) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 29139004497941)) (leaf 5014110)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 713101823203226734181224775704)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4358445)) (leaf 461765157637)) (.fork (leaf 118208171548823) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 26)) (leaf 45501833335)) (.fork (leaf 4292907) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 125908377215173)) (leaf 1143928535577245169356555534414)) (.fork (leaf 57039645) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4456951)) (leaf 4391267)) (.fork (.fork (leaf 4473321) (leaf 122609439694991)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58219437)) (leaf 4456953)) (.fork (leaf 53959077) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 140204444672215)) (leaf 46843117578)) (.fork (leaf 136905775308983) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 140202699514015)) (leaf 72018749874179)) (.fork (leaf 1129071441495703231432567619656) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66524816023605)) (leaf 66526426767385)) (.fork (.fork (leaf 107211712913411) (leaf 130304812884013)) (leaf 56351433))) (.fork (.fork (.fork (leaf 475054334761) (leaf 46574649350)) (leaf 39035280089091)) (.fork (leaf 123709085556881) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 466060649233)) (leaf 4522397)) (.fork (leaf 4530727) (leaf 4522493))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1247920940039705221737177874552)) (leaf 85218258313243)) (.fork (leaf 4473315) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 138004750229731)) (leaf 99509627953173)) (.fork (.fork (leaf 469013799703) (leaf 70926889590881)) (leaf 55024167))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 673482905652448238364382052364)) (leaf 52231030431771)) (.fork (leaf 140204578824383) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 16408554645524209763)) (leaf 4456961)) (.fork (leaf 141304358969569) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 58039191)) (leaf 46440415236)) (.fork (leaf 121509793341517) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4555259)) (leaf 105015105904807)) (.fork (.fork (leaf 58384665) (leaf 1129071441495734758279226654792)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 767577834835439091427274276902)) (leaf 931005867666333555936184696888)) (.fork (leaf 57416523) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4588003)) (leaf 4555181)) (.fork (leaf 4522451) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4424185) (leaf 35736342732825)) (leaf 1084509830362490931463398277174)) (.fork (leaf 871577492225609516479488393248) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 16084238292916330507)) (leaf 58384717)) (.fork (.fork (leaf 44535388905489) (leaf 47832447000599)) (leaf 53002939))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 649)) (leaf 4596271)) (.fork (leaf 30238247673863) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 118209782145159)) (leaf 4522491)) (.fork (leaf 31339638497305) (leaf 133))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 99509896421429)) (leaf 41877512257)) (.fork (leaf 732911281978543928618877485064) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1143923699357457876775989264462)) (leaf 55401045)) (.fork (.fork (leaf 135805190037703) (leaf 29139004465157)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 467537224469) (leaf 438945358537)) (leaf 87421443301511)) (.fork (leaf 136904298930329) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 441898509007)) (leaf 134705812644067)) (.fork (.fork (leaf 4473239) (leaf 4555257)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4563499)) (leaf 123709890928845)) (.fork (leaf 4497955) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 42280214599)) (leaf 457066963705)) (.fork (.fork (leaf 51407077454) (leaf 4407695)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 56679153) (leaf 469148033815)) (leaf 85214231765019)) (.fork (leaf 4260169) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 52642485)) (leaf 43432789811215)) (.fork (leaf 53332689936415) (leaf 4358465))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 86322064891931)) (leaf 470758843163)) (.fork (leaf 1059748007188411278803332268172) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4424137)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4374801) (leaf 110512261243017)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 103915728511021)) (leaf 138004616012003)) (.fork (leaf 52212482138) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1049828770395719859609753681960)) (leaf 56171187)) (.fork (leaf 127008828317795) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 68727732084829)) (leaf 69823350956087)) (.fork (leaf 1223161534459014884902752075886) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 931005867666333557035696324664)) (leaf 464718308107)) (.fork (.fork (leaf 4210971) (leaf 33538661785629)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1242968575382764907675556167798)) (leaf 990414901474535384244131266576)) (.fork (leaf 655) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1143928535577249675704961974350)) (leaf 45631544647683)) (.fork (leaf 443643552467) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 643)) (leaf 141303956300009)) (.fork (leaf 123709622493385) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1084492905179650891422031331382)) (leaf 468879565591)) (.fork (.fork (leaf 67626206978075) (leaf 836910939368709853920291733522)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 87421577420827)) (leaf 122608365592731)) (.fork (leaf 129207986053219) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 51132727140421)) (leaf 121509793849421)) (.fork (leaf 575) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4358443)) (leaf 1163737994057491022557568221270)) (.fork (leaf 47830836371463) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 70926620958809)) (leaf 4407731)) (.fork (.fork (leaf 53330676293661) (leaf 105015105872015)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4424089)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1163730740281207899548793618518)) (leaf 106114751766673)) (.fork (leaf 4374789) (leaf 42414448713))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 443777786579)) (leaf 87421577486363)) (.fork (leaf 970605443289509498214958530568) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 137997233135739)) (leaf 99517413531813)) (.fork (.fork (leaf 4276601) (leaf 119311441666201)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53598585) (leaf 42334217674757)) (leaf 445254361817)) (.fork (leaf 4227405) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 124807791796355)) (leaf 136905775440087)) (.fork (leaf 140204578660475) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4374827) (leaf 4505991)) (leaf 4473301)) (.fork (leaf 101715094462601) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85214097530899)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 113811198697607) (leaf 112705378295877)) (leaf 5021748))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4538775)) (leaf 1153833264669796396540917596242)) (.fork (leaf 83022322917507) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53286355050)) (leaf 58384685)) (.fork (leaf 1005271995260933923337441165334) (leaf 4227345))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 53332555702301)) (leaf 55433817)) (.fork (leaf 4424161) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4465183)) (leaf 139103053652125)) (.fork (.fork (leaf 31339772813353) (leaf 125909316690019)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 119311307448473)) (leaf 436126442177)) (.fork (leaf 464449839883) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 39058595863)) (leaf 139103322218701)) (.fork (leaf 4587981) (leaf 4342113))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1109271653573455062323789299776)) (leaf 112707257376845)) (.fork (leaf 4555177) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 67627683438643)) (leaf 53778831)) (.fork (.fork (leaf 623) (leaf 931005867666333557036501762104)) (leaf 4538755))) (.fork (.fork (.fork (leaf 54696447) (leaf 136903762043093)) (leaf 653)) (.fork (leaf 1188499817268455153417153937504) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4440477)) (leaf 140202833862815)) (.fork (leaf 911196409186092210184164016208) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481320742936)) (leaf 136903762026697)) (.fork (leaf 100615985488007) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4211043)) (leaf 96217938911367)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 66528305913909)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 114912724066501)) (leaf 140200686117039)) (.fork (leaf 110511187435657) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 139105067032699)) (leaf 87420906365063)) (.fork (leaf 1247920940039705221736103870584) (leaf 4424073))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4440501)) (leaf 140204444672231)) (.fork (leaf 48934106505241) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 478275953455)) (leaf 54876693)) (.fork (.fork (leaf 461496689413) (leaf 103916265447477)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53332287348821)) (leaf 250)) (.fork (leaf 473577759523) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 76424849481731)) (leaf 4588001)) (.fork (leaf 4235779) (leaf 4276553))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 53762445)) (leaf 4407803)) (.fork (leaf 86322065793051) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 57596769)) (leaf 35737416605737)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1158785629363652716749034913876)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4227369)) (leaf 141304224555201)) (.fork (leaf 136905641238745) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1109252612881106658073752371264)) (leaf 4309253)) (.fork (leaf 4440475) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 58384737)) (leaf 56138415)) (.fork (leaf 101716973494325) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 673482904471784551806394269704)) (leaf 4497955)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 136904835899561)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4588005) (leaf 2163392811492445440261135065858036871672676356)) (leaf 56892171)) (.fork (leaf 85214097530891) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 136904835670185)) (leaf 955748349207967563039883952259)) (.fork (leaf 68727060930605) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4407791) (leaf 4555261)) (leaf 4522465)) (.fork (leaf 4342093) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4391293)) (leaf 4227353)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 56515293)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53221707)) (leaf 4407799)) (.fork (leaf 4227417) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 55237185)) (leaf 4587989)) (.fork (leaf 117111747322053) (leaf 56711925))) (.fork (.fork (.fork (leaf 122) (leaf 112707257475149)) (leaf 123710025162911)) (.fork (leaf 123710025212113) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 101717107974297)) (leaf 95111849811981)) (.fork (.fork (leaf 58203051) (leaf 4407779)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 56367819) (leaf 139104664461493)) (leaf 4571537)) (.fork (leaf 48856629288) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 43431850270727)) (leaf 4358525)) (.fork (leaf 123709890896077) (leaf 54483429))) (.fork (.fork (.fork (leaf 4424109) (leaf 18144022454287)) (leaf 110510650499207)) (.fork (leaf 72019286728707) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 54155709)) (leaf 4424165)) (.fork (.fork (leaf 53017886822) (leaf 464584073995)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4489629) (leaf 140202833862863)) (leaf 47833655336967)) (.fork (leaf 99509359501333) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 95118293082253)) (leaf 44535388905541)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 841863304062557166928214392852)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 54352341) (leaf 141303956119769)) (leaf 599)) (.fork (leaf 935920755438411884356153589818) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 100615985504407)) (leaf 4407703)) (.fork (.fork (leaf 4276503) (leaf 1188490447982663666200514658400)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 67627817787491)) (leaf 70927023743073)) (.fork (leaf 18143888236565) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 109411541508227)) (leaf 1005271996146377638875499642902)) (.fork (leaf 1079557465668652625655670014100) (leaf 47245819920))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53332287234073)) (leaf 4260129)) (.fork (leaf 473846227747) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4342045)) (leaf 4424169)) (.fork (.fork (leaf 56548065) (leaf 633)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 72019286745091)) (leaf 66527500640329)) (.fork (leaf 1158785629363652716749034520660) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4473337)) (leaf 1208304440598833875861399470184)) (.fork (leaf 48051224604) (leaf 55777923))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4587987)) (leaf 671)) (.fork (leaf 91818818592899) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 123709085573325)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 62125695672361) (leaf 657)) (leaf 4325717))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53331750395921)) (leaf 42336097181701)) (.fork (leaf 136901614297269) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 443375084243)) (leaf 120407194820635)) (.fork (leaf 45636067449) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 119311441272983)) (leaf 4301323)) (.fork (leaf 4243763) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 455858856691)) (leaf 114912724033613)) (.fork (.fork (leaf 57465681) (leaf 137997098901595)) (leaf 4243739))) (.fork (.fork (.fork (leaf 54139323) (leaf 16516702610843853027)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325697) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 78624276406403)) (leaf 35736342749201)) (.fork (leaf 4473267) (leaf 4210983))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 55040553)) (leaf 53332287332425)) (.fork (leaf 95111849844781) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4489647)) (leaf 57645927)) (.fork (.fork (leaf 53205321) (leaf 11545744547843)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 58384681) (leaf 53332287299657)) (leaf 473443525411)) (.fork (leaf 100617059360903) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 66526963769429)) (leaf 4530727)) (.fork (leaf 57105189) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55220799) (leaf 46173003905)) (leaf 139104127393965)) (.fork (leaf 123710025162959) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 54712833)) (leaf 53331750395977)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 99517815234611)) (leaf 4522391))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 454113813233)) (leaf 985462536780692576485103419406)) (.fork (leaf 68727597867061) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 688339999733990172990103502854)) (leaf 70926621139049)) (.fork (leaf 44) (leaf 4555265))) (.fork (.fork (.fork (leaf 450892194535) (leaf 121510330736797)) (leaf 4440493)) (.fork (leaf 85214231748619) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 70927023743041)) (leaf 48934106603603)) (.fork (.fork (leaf 70927023349823) (leaf 109410601984131)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 136904835915945)) (leaf 95115071070253)) (.fork (leaf 101716972740661) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4522453)) (leaf 141303956283625)) (.fork (leaf 53823291506) (leaf 56498907))) (.fork (.fork (.fork (leaf 44964896879) (leaf 57629541)) (leaf 4506085)) (.fork (leaf 792339658304644129070137081888) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 846815668756404478836625522758)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 17043571204103) (leaf 4374849)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1267728283084220674327277469824)) (leaf 110512261111943)) (.fork (leaf 120406926319643) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 57809787)) (leaf 53332690001951)) (.fork (leaf 647) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 476933612333) (leaf 56875785)) (leaf 911196409186092209084383756336)) (.fork (leaf 130) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53385567)) (leaf 4505993)) (.fork (.fork (leaf 42334217707533) (leaf 123709085573321)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 4563499) (leaf 62126769446957)) (leaf 101717107974313)) (.fork (leaf 105015642808479) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 112705378295821)) (leaf 35737953542169)) (.fork (leaf 53330676293663) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571585) (leaf 1208304440598833875863278780520)) (leaf 1267728283084220674327277207680)) (.fork (leaf 52883652708) (leaf 4243755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4456895)) (leaf 787387293610801321311109234718)) (.fork (.fork (leaf 7194383321030331514884) (leaf 112713163448397)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4292989)) (leaf 673482905652376172523805573128)) (.fork (leaf 631) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 841863304062557166928214507588)) (leaf 69823350956063)) (.fork (leaf 137997233119323) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 117110136348821)) (leaf 53331750412365)) (.fork (leaf 37934560485379) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 127004935774343)) (leaf 129208120270947)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 473711993635)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 105015105904783)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4211023) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 57990033)) (leaf 4260161)) (.fork (leaf 58022805) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4456841)) (leaf 97318390243373)) (.fork (leaf 4391241) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1138976170883411369896697168012)) (leaf 141304358772929)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304224768237)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4506029) (leaf 4538849)) (leaf 4456879)) (.fork (leaf 137997098901619) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 47830836387863)) (leaf 57088803)) (.fork (leaf 34636696870935) (leaf 4235779))) (.fork (.fork (.fork (leaf 53926305) (leaf 1049843277800703140339202981928)) (leaf 119309428007063)) (.fork (leaf 4506001) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4522393)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 21441483431939) (leaf 85218258296859)) (leaf 4309291))) (.fork (.fork (.fork (leaf 51809779796) (leaf 140200686117047)) (leaf 4571547)) (.fork (leaf 70927023611969) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 57730333745221)) (leaf 136904298930377)) (.fork (leaf 4407767) (leaf 53401953))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4268551)) (leaf 792339655980340863884071403552)) (.fork (leaf 68727329169461) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1158785629216065251710269030484)) (leaf 141304358985975)) (.fork (.fork (leaf 130303739125805) (leaf 87421711769627)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 4424193) (leaf 92919001325703)) (leaf 62128917192777)) (.fork (leaf 4506031) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 85222151577731)) (leaf 4440573)) (.fork (leaf 70926889607261) (leaf 4473289))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4260209)) (leaf 31339772813337)) (.fork (leaf 665) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 55974555)) (leaf 98)) (.fork (.fork (leaf 100617059377319) (leaf 4489665)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4456857) (leaf 85221748859011)) (leaf 4555235)) (.fork (leaf 4424129) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 55630449)) (leaf 1158785629363639204299945443412)) (.fork (leaf 128106594902153) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4588021) (leaf 4465183)) (leaf 767577834835439091427274276886)) (.fork (leaf 141303956300021) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136905775440055)) (leaf 24740152582149)) (.fork (.fork (leaf 118208171532423) (leaf 4309347)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4276485) (leaf 97318390276241)) (leaf 454248047345)) (.fork (leaf 4432411) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 30239321546759)) (leaf 98416693764227)) (.fork (.fork (leaf 457201197817) (leaf 4473257)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 34636696870927)) (leaf 91819355463811)) (.fork (leaf 4424105) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4260151)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 47834058006599) (leaf 54499815)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 21442020302851)) (leaf 55958169)) (.fork (leaf 138004481728715) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 35736342749209)) (leaf 1084509830362490931464203714614)) (.fork (leaf 139103322218653) (leaf 58384695))) (.fork (.fork (.fork (leaf 4292987) (leaf 16516641038191779955)) (leaf 106114751766697)) (.fork (leaf 4424149) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 56695539)) (leaf 139100905971885)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 437468783299)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4440571)) (leaf 4473241)) (.fork (leaf 128108608643271) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 58384753)) (leaf 4260193)) (.fork (leaf 990414902064898750246514917392) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4538779) (leaf 48934106112023)) (leaf 727958917284696619459446849542)) (.fork (leaf 121506572230797) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53331750363153)) (leaf 46732801122309)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 53975463)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 127005338443943)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 62127843434573)) (leaf 4407743)) (.fork (leaf 1143928535577249675705230868558) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66524279119897)) (leaf 58384669)) (.fork (leaf 80823433846787) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 42951385169)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 123709622493337) (leaf 58384705)) (leaf 4506089))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 14844950634499)) (leaf 469282267927)) (.fork (leaf 4358441) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 140203773255855)) (leaf 911196408632676376074215096368)) (.fork (leaf 99509896388629) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4407775) (leaf 137996964618331)) (leaf 70926889394241)) (.fork (leaf 4555201) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 136904298930391)) (leaf 68725718556749)) (.fork (.fork (leaf 105014032031895) (leaf 53332287348761)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4489723) (leaf 461630923525)) (leaf 4596271)) (.fork (leaf 53332287348809) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 70926621089889)) (leaf 53332555767885)) (.fork (leaf 66526426865689) (leaf 4325687))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4260135)) (leaf 14844816416771)) (.fork (leaf 437603017411) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 72019286777859)) (leaf 58186665)) (.fork (.fork (leaf 136905775554777) (leaf 51129505521691)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 470893077275) (leaf 625)) (leaf 114912858317001)) (.fork (leaf 4407711) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 50064736314)) (leaf 58006419)) (.fork (leaf 95115071037453) (leaf 4440451))) (.fork (.fork (.fork (leaf 4342099) (leaf 53025075)) (leaf 455590388467)) (.fork (leaf 101716973658265) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 119311441666247)) (leaf 128104447402121)) (.fork (.fork (leaf 444985893593) (leaf 56924943)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4325659) (leaf 4571575)) (leaf 4325755)) (.fork (leaf 56908557) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 127008828350631)) (leaf 130304007577645)) (.fork (leaf 641) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 4588033)) (leaf 24740957888517)) (.fork (leaf 54532587) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 693292364427837482149534138376)) (leaf 434515632827)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 54843921)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 107212249784323)) (leaf 53330676293649)) (.fork (leaf 29138736029701) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 762606125262424593148619816980)) (leaf 965653078595662189055595044870)) (.fork (leaf 136905641205941) (leaf 681))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 46734412161093)) (leaf 4424093)) (.fork (leaf 841863304062539150880236142612) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53332555735117)) (leaf 29140078370853)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 127005338427527)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4260137) (leaf 4292891)) (leaf 53942691)) (.fork (leaf 931005867408065628105368862776) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 57072417)) (leaf 114912455172233)) (.fork (leaf 112707257344069) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4506083) (leaf 106115557138605)) (leaf 4227357)) (.fork (leaf 455456154355) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374799) (leaf 4292929)) (leaf 54303183)) (.fork (.fork (leaf 4489697) (leaf 4292941)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42817151055) (leaf 43435608825863)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 437334549187) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 95110776004621)) (leaf 443509318355)) (.fork (leaf 1049843277800734667185862017064) (leaf 53746059))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 5021876)) (leaf 473980461859)) (.fork (leaf 4432411) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 48934106603545)) (leaf 4210987)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 585)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 57285435) (leaf 4342041)) (leaf 841863303177095435342177665044)) (.fork (leaf 99517816021045) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4489645)) (leaf 4276521)) (.fork (leaf 693292364427837485998026178580) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4440525)) (leaf 4309293)) (.fork (leaf 56531679) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 123709622395033)) (leaf 68726792233005)) (.fork (.fork (leaf 130307497500845) (leaf 135805726941411)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4538837) (leaf 123709085556937)) (leaf 123709622509769)) (.fork (leaf 58384693) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 990405230067978467210733617168)) (leaf 66526426865737)) (.fork (leaf 464852542219) (leaf 4506087))) (.fork (.fork (.fork (leaf 4571523) (leaf 72018481422339)) (leaf 136901614280857)) (.fork (leaf 4276533) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 140200686117023)) (leaf 52229017165851)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 106115288703129)) (leaf 58384727))) (.fork (.fork (.fork (leaf 55450203) (leaf 4260159)) (leaf 30238650343447)) (.fork (leaf 70926621089897) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 56154801)) (leaf 4325661)) (.fork (leaf 56187573) (leaf 470356140827))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 693292363247137775041065943048)) (leaf 54680061)) (.fork (leaf 57449295) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 48930482233367)) (leaf 62129453998121)) (.fork (.fork (leaf 4292909) (leaf 4260113)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53328528744465)) (leaf 58383297)) (.fork (leaf 123709622509721) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 134702859460661)) (leaf 693292364427837485998026178568)) (.fork (leaf 50601672770) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4571561) (leaf 57219891)) (leaf 970605442699177659059233914888)) (.fork (leaf 122609439662223) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 70925010280481)) (leaf 4440531)) (.fork (.fork (leaf 141304358985951) (leaf 4456849)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 577)) (leaf 452368769771)) (.fork (leaf 46734143692805) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 1084509830141125496230477217846)) (leaf 121510330736837)) (.fork (leaf 57613155) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4506057)) (leaf 435857973953)) (.fork (leaf 138004481663099) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1bb85af09360a4409b8c6e98e30bac01e8291026e312e1e58c4b040531be28b820298d7233c5eb8c6a98db233c635c9450405319e6138a51166a2cc413e818b0e1230ba634cc5115922b1c5608c69158e2b0462f82a316f62dfc633865498d328245be8b830546195438f80c898cf30f438f825318cb27b4631c5c1144d318649e840e98bf31441b480c90f621c7c2e08655144e2e141298c3c98bb25fc32382a6987b26dc61e8a8915162464274808f092130f661288c501fa1f9c0478919151e13a262dcc5718a2316c2a789ed0b8222140648c35144e094c0478c3d09d22aec5bf82a2987b1abc2a789ed0b8203244428c3c98b7314462b88850a9e032455f8ac518b30a8c5bd865498af1abc628c21118ab212c12989b718a631545458a8f18a1315662a82c90ef2212c19782531412023c5a784e898ab03f424888c5184a2a2448c8b49169613a45048679065e1de2629ca8d152231465208c251232313e3f388c4989b0bac1e184529897145c3f84c49889a0da40898795148e177c06e899301e622da623c44d170e2e046234c3f919e181c4a287f1187d311e533803b0c7e311632a8abb0545310e20784e8988305bc24d867d0a2e30fe1e58bcf040530f632a8c35170a289c2748253011d30ee12a8068986f26bc61b4c398cea30de3c98428986b30d455d8ac305462df45044c358caa2dec5c182a3157a2822619c441165a1ea2618cb2f166630be2208c010f5130b61798b2f11ea300c2204c2b93b230a64b48c2794a20d52612c6f90bb1308e385856c98430d642b64c1f90e215b260ec18d0ad9306e314856c983309fc2b64c178f4215b260ac43b0ad9304e020856c9823286c2b64c0f8d9615b2606c23d0ad9302e2b683ff037930262b682b50379301e2b687d3037930162b688ad0379300e2b68571037930062b6839103792ffe2e9866097fb087c3304bfb8ea219825fcc7d10dde15b25fbc7d1068e15b25fac7d110b215b25f9c7d10a4a15b25f8c8f70fa12fbe10287d097db01243e84beb943e1f425f4c6d10fa12f9e19387d097cb21043e84be38cd61f425f0c7db0fa12f7e24287d097bb03bc3e84bdb8e661f425ecc7d1035e11ea5ebc7d1054a11ea5eac7d108d611ea5e9c7d1141a11ea5e8c7d1062a11ea5e7c7d1106211ea5e6c56d03b2039a5e5c56d0742039a5e4c56d0036039a5e3c56d14e2039a5e2c7d10fae0e2a5e1c7d109020e2a5e0c7d101da0e2a5dfc7d1116a0e2a5dec9cf0cc12eee26a86609773241c3304bb78b8e19825dac7490cc12ece1f086609763015c3304baf878a19825d6c661007e0aca5d5c66114320aca5d4c6610d920aca5d3c66109ee0aca5d2c66102aa0aca5d1c661124a0aca5d0c6610bd60aca5cfc66104760aca5cec6610ec60aca5cdc66100ee0aca5ccc51501cd2e5e30280e6972b095c0734b938efe039a5c8c3a701cd2e3e00f80e6971b118c0734b8b81ce28044544b8981ce0c2c4544b8781ce138c4544b8581ce24544544b8381ce17544544b8181ce08844544b7f81ce0fb44544b7d81ce017c4544b7b81ce28ec4544b7981ce1f741c54b7781ce121c1c54b7581ce03c41c54b7381ce22ec1c54b718e3a19825b7c3670cc12db6441866096d70e2c0cc80e696d30e2c4bd80e696cf0e2c31e80e696cb03ec1c54b6391860e2a5b0c58707152d7e1d1838a96bb00741c54b5b94e60e2a5acc72b07152d5e1ba838a96ab224c1c54b538716243c0004b51871608640004b4f87160f9c0004b4d8716016c0004b4b87161ba40004b4987160d040004b47824206f25a2c3c903792d0e36781bc968326940de4b3f857606f259ec1bd150215b259dc1bd0e7215b259cc38303792cde0de89970ad92cd60de82ab0ad92cce0de84710ad92cc60de8a130ad92cbe0de831b0ad92cb60de88350ad92cae0de884d08f52ca60de851108f52c9e0de816d08f52c960de894308f52c8e20f82b296431a1c1594b1f85ba0aca58ec22908f52c6e0de813911512c660de890911512c5e0de85c911512c560de821511512c4e53282b2962305cc1594b0f92960aca586c60f05652c2e13182b296131e1c1594b07883a0aca582c2b300f61982581c2b313421982580c66505652bfe15982b70cc12bf6159847d0cc12bee15988af0cc12be615985730cc12bde15981c30cc12bd615983930cc12bce15980090cc12bc615980df0cc12bbe22782b295db15644544aeb834222a2574c98711512b9e32788a895cb0a6c4544ae38f8622a2570c45f11512b7e06888a895bb27f44544adb8d7222a256cca3711512b5e37588a895ab0d0c4544ad391521e2c0734ad19152027c0734acf915227140734acd8d0a22a2565c8a90ff6039a564c8a9021a039a563c8a90b32039a562c8a90766039a561c8a90052039a560c8a914b6039a55fc8a906ba039a55ec8a910ea039a55dc8a90a8a039a55cc8a909ca000255bc8a9122e000255ac8a90bae0002559c16105652ac649a82b2955f17dc1594aad84960aca555c76f05652aa620382b2954f000433888a8954b14640004aa3928e0002550c60900012a7e12d8000953b1e0c0004a9b8756000254cca5300012a5e00088ed07152a5600085b107152a4e000883707152a46000892307152a3e00085e907152a3600083fd07152a2e000807507152a26000899f0715) (ReplayFast.packedGroup 6 0xb6a701c2e5029a01b430f4e01829a01b44b04c399a4630e26ffcd37023930de5018a3c9873102c3ba8c39027a30da6fecd3703fd37ee53b8df985a630ae0b78c2d985a30ac1484deb818621ec6f588de9bef186409584a51beb1c4c3d54df3889a0da41728ddf9bbe187a6f8c71307de37be30c84a498db31b444c80469bdb0a1c0404c29878630a405f4deb8c32255c252815b0e26379414382bd010137a667c82ae9bcf155c3784de5943a33b43664de38f9220ca6f0c9ed0a9e12bc4b08ddf80da22dc0a687df0ace11b26eec46d029a01b26edc3af02e137666028c0b0882313647a8c27189a17126cbcd9704ed375e5bc8bc5179607126eac1051315374e4c98dd18f2a03742ef8a469b9f1fc42ae4c2d842604dc61684529b9b19546e088b69b9707f45d74db9810628e46dc87689b932fd41d24dc78cb2371650782310dfa10bc62b4dc3948224626e0cd4d095e1e5452385df01ba264c079876d041216dc2fa84890fbe0e042b387c908da20cc0a683f700da060c30f89d505ca00ec38f844d13da04d42e08c35127a310c5048a2704a6362415f4dbf82b602044ab84451b7b237c43d4dbb8aae06fa6dcc80d061136de66b81ba9b6b052c08f4db384e236c645b81cd0fbe22826d2cda5151224642488c5b095e1e5452385df01ba264c07988b69b5f2cec2004dad91922be41664dab99b22f4c1bd8731060e27ec41085b319922d9c5b58bae98bf314462f871f14122e0c32a4da98ad62d641574da7955234641a88add82fe2b741374da5984a231407e8c5b095e1e5452385df01ba264c07988b69b4735745044da193da153c2578d9f8f2a22dc52380f30bbe264c06e4d9d969213a26cdc5c10f620a8a6ccc2771b2f291c2ef80dd1326365607988b69ad735ac5434d939a6a0af44868cd102b136461c68d870361363e1cb814b1235314e67f88a498872a4c6218c529b1b32fc16587f907e530d61b486db07ae17044f687b10e3e30d26bfcd27176a35fa6c5c625114936265a68b511879361e4c281d09aef2dbc18c8d851aee26426c2cb6f17fe123418c881a9b070e145434d81901a27ba6bfc181113935f60ef88cd13f61d642984d7b875e10c26bcc985072d35de4f7880d14fd35d62ab857c9ae720341004d71840220342b44d6f8eb2246c4fd8985119a0e5c0ef8ce30ca535b635d8d6b870a00526b4c39b09a6003a6b3ca871acb0e1453d4c6196a62d445048a931586314c2748c61081e30d449e871f1ac21b6a6b1ca271411319655d8abd0caa282438f8c649ac327b42e04d5f98a2153c25781ac9abb289c1294c57835a238c0cd8c569ab72f4c5eb83cb040625140824c2d91ea300c6038c2d1a9e1ea45968b331ab130b639084b704fa189c17583c31859356622082f3184e355e17583c29aab353c3d44c4b97a62f5c6254d5384fa0bac1e1845307be17144f988f514d6300c6a8c4b70c4e11026a7ca510e11309e613818a985330a405b4d4d910a315a628c0c918a131564828c549a971be44ae4d49815a274a6a3c68f05c535163ff84a89a87168c0f94d41877600d269fca630e3134f61b288809a7715340ca4d3992f218e269bc28b0f5d34d622480c69a6727943534d3185ee205a697c4c9025d34b651186d49a570cac4224d298a12058a693c9370bf1349612687729a4710240454d2181ee230268fc58303ad347653787249a370dc44464d1992fe191a68bc2950f7934562a88c369a27067461b4d1192fa30da687c643186d34361478c369a171edc61b4d098df21d9a683cc37084e1982682cc37015219825decbbd186d340e2cf8c369a0307bc61b4cff876e30da67ec031186d33ee52f8c3699f31c5461b4cf786c630da67ac87d186d33ce2a58c3699e3064c61b4cef858630da676cc370fc230e2675cc3701ea30e2674cc37117e30e2673cc370b0230e2672cc3703aa30e2671cc37073a30e2670cc37002e30e266fcc3714da30e266ecc370e4630e266dcc3706de30e266ccc370f36198266bcc37086a198266ac6f90109334e4d58c3699a319b461b4ccf858230da666c6f90b7d332e37c83d499931be426e838a998f0f6c61c4cc5945a30e2661c3331871330661c803705652c4e5898c38997f30e438d82b2997b279c61c4cbb8d5230e265cc2f9187132de40c8c38996b132c61c4cb3826230e2658c901187132be2dd8c38995b083461c4cab87a230e2654cc370e4e30e2653cc3706e630e2652c88f1871328e61c8555186d328661c8981186d327e61c8649186d327661c8297186d326e61c87bf186d326661b84591871325e61c80cd186d325661c89f9186d324e61c8303186d324661c8a33186d323e61c87b305652bbe5778c38991b30e41508c369917119c61c4c8981ae30e2643ca051871321635f8c3899070c3c61c4c81905230e263fc6f903c531f661b8c390d1e11642aa82e30f6a1c0263dc6a30a8e16743c8826d11be056c43d890d088a0202624cc49026931e640982be98ef10042204c75802a31ce1c28526985730ac6138a51007a16bc17582f304fa062c3848c3098771fe461c8b13161e30ea630c36916a62d445a68c5f0f6228242e08a9318a61b6c63084e898df315c628854f110a27b406485c1144e30d2638cbd911ea1af42ae8bd717a631c46138a5118562f5c13e818b18ce1c241928c3108ca)) (q (ReplayFast.packedGroup 6 0x1bcc5c08eeb064a0c345ec8c4b1132011c2ae8a03147a1e4446f887b018608242fa826d1316356c25b8c0d0bda0c1c1e3858f1a0a2dec5678d89178a2efc5a98b510d62213c26b844102b6189c6f28cd30a7e353c69c899d0f5222dc0d68df31b8204d432a8ec10ce629843f481df16da1b0a776c59301013bae5bd8b310882318c3b6804d0d46151c2ce80a70de62cd445b87a91dd6353c4c58627096e356a775cb8116fe2df4413830d147a0c943c88ac7035a237c32a887b01863702774cd2f0b513b9e69a8bc5177e04fc687883a9dcb2db45c08b7f16fa335c68c8ee31dca10e452a889f0e6a29fc18389fb104217b42d98cc9175e2f646088c0c9dcb348466b8e9d114a3aac39e896b13f616cc4a08bae9dc720043128eab9a42335c68c8eab113d3b86337838095ff320c57f8b37191e31fc2c882ed105a2c7275ecb37166a2cc475e4c459a4624e2628cc51054535365b48b6b0c15368668e826a9b2f2d3415f85b70eda34740d68d971b4224ec1be4d5f835a2e1c5c084af1abe35346224dc581e637126ebcd331162375a76fcacf04353b766608b3b0e1a330c63b4edb8f1e338c4e64ed98f2a291c2ef80dd132603cc2fa89330fbe1f642b38cb31c013b5e58d8b151642158c2894d63944e17fa62fca8b15262a5c55f8ac51482316461e8c5f0b82094c5be8d6298bf2afc5628c5f05453b564ed876516013b4e0498ed18bc613ba767cd230bf53b364138a3c9d971e4446f4ec995de08ca614cc2905e53b1e37c820e9d7334146678b710fc6077a6dec0c30f2236f2634c6bd07de186425287130f56302454a82bf025606b42fa8da50eda16dc061887b11be1e4451e8a03064a31a475c88b69d8b12fc64c869c9d5334847544ec3957e2b1462c81130f2a291c2ef80dd132603cc45b4ec1809e14340b48c4307ae2822635c60709360ddc06a822302fa0b7c016863511f6204c3d582bf0e2631ac252855d0c321af41f74ebf81fa124446289191512309275ecd53186331346aa4c2d986230b275dc5b704913ae63ef82e51d6f159c6eecddd0c3d2d6e6968a3916b6174270cc4410f5221b470c4c5986d227b43d8871f18b13ad65de8d271139355e5e18bbf17fe19dc40d4c67966e319c6ab82f29d6708242fa4c63969a36940d64c65977a349c4c64c3597162e245c38b8106d230d4632893d0546310c3d88c63141130ce0378c9b10c9309e13e8c271a9e30ca6e9c0f31ba53ac66e388b69d5f376c39a4ead89a60e6a755cd6b11493aa64248c529d4f11d467289989d4b349c65f8ae115da176a751caef154a1782750cd2110923a7274fc80f0cce048a74eccd7114a3a6e6b58c5c9d333a346b68c5c9b0f0e5c6c38c5c9d2f34740914d999a6a2f145df8de5148636641004e9592661f62749c27d0d2d3a460c8886b13353a3e5de8653028e2272746cbbf17820872745c91f1b1d3a26683848d17fe23c2743c30714fa2f6a742c18313a937c66938bbd113931e61c288a29bf70c946fd822302fa0b7c016863511f631e43d58c711be131366008c07088231341794e83875e0cda740cbb30302397273fc4af1a9a195273ecc7314f539ee01586691471363e6938bbd0a3a12346c74e3f9c7e2cb46a94e79976e2e0c5c281811cba0dec53d830708ba20845438cc90c4a314a720c1911c81383660588f50b8a38342294e0188da38041be4e77875e0312706cc091c1939d6668890d0d1538367068b2d165e1ea41798d4f1bb30f0c13e82ea9c1b38346ec4e73921a37aa738ccc7150539b629f8e6c9cdf12dc21b8e6d8c4e21b46194d5b97b223d439084530b8a356a735c81f139939a63a382589ccf1e440884c3f987e1572732c2ed00162ce2731c8cf0ab93986693889c9cbb2ef472e4e5f97ea2fe43054e5d9a4e227272dcbbf17821d3a71fcc2d08a60f7c2e289f311ea38fc1794e599a6a0e3a6dcc6691b71395e62083770d7a11942ae83251c1a30fa72acd351505394e58e8b390d82178c0e34e518aae072a727c5070fb13936635855c9bef37dc15f4e4b9a8a1e62724c6190ffa0912704ce0911e9363e2988d8f0ca5391e45b87df0acd391605f8441184e1a5a6dccd0d0e2236e2721c77119dd3906178805c9c7f29ac60384b70f5238f64368436985b14fc13e82eb07860bca711cd351c45371e2bf8dc69b8b06cc6e24df99bf2008262bc27718ad31066168c409bf737ec14f4c2b985619f271dcc2d0a2d38e635d8385045d389e71388ea989730b46254de193e629ac1794d97841217d424483810f9220cc1fb85351b2e3784172876d0b8216dc15f8d891aba318271bc2bf1c6b16dc3b64e33870a16d2718c85b1c5f134c0014e2d9c3a37aa715cd490b9537de1f78df69c5321ec2224e278f523896436879c9c472c9459480049c43034c70fc14b071938766998dd69b2f365c62b4e1b870a1aea706cb33180a302460584410f52383447a4e198f3a27cc475888a986314fc21b862710da30c2617c4b7086e189c4368c2e9c2f28c412c82029c2b0a6434c4db999b236e26a9cd5305e5384e172871e9bb337641794e118a5212926ccc80d0eb137b63898dec9b43315c6d08c551b321f1a707c29913fd38366a785c50c4e114c25b87209c171d1c3c04e0988a617126cacd951325381e68388f09b33314c6cc837c98a7335c6294e05875e) (ReplayFast.packedGroup 6 0x3b0e7368ec30b8139b67368d5d152e2a2c6ad4e6d95263bac5044d5b948230f2775ceeb1ab6039c4a8838a9ab7356c454887901cd356e000897107153bae7758d5b000218bc1c54d5b91520d840734eeb81ce05e41c54c4b9a8e0ab2621cd8904a62d4c5a886db144e24f46218a08984f2f646138c4b0aba318c3b6804d0d46151c2ce80a70de636241298b81181a17b41838eeb064a0c344c58d5b096e1a5c5018a3d0f2209b446f887b0186111410485f51cda3bbc76088b70fbe159c236814d00da187c0d682e518c2289c6f984d1041217d445b87df0ace11b40a6806d0c3e06b41728b7b16a22d4c6e0865518be2e444b08795148e177c06e88a1071208e41e3837b1a0a37a47768bb31a922b0c6938239178a2efc77a898d19c6339467c8cfb0d4a33f4692837d0f8e073405f855f1dba08ac641880f1a720b5c41d815a9bd322dc5c88d2706f634146f48cfd0dc63bd44a481aa9bd3163c1bd82090bea1f7c2b3846d029a01b44b08795148e177c06e88a11dda108c1e383870d5a02fc6f4858f159e3ae26f4c7c71bd22f145df8ef9198a0b5c05e85389df3056c07c8de519a613ec69c83e5195214e43d380809bd30df466b8bb71bd22dec5a98b511df20b5c642880f02462b6c32a8dc103593be66828acf178a2efc5a6815b01f2379466983e503be2db46664de99bd22f5c5e98bc5177e35044e58ef902b603e41f28de49d833bbc631876d009a1a8c2a3859d014e1bcc5c08eeb064a0c344c58d5b096e39b439f8389142e2f646138c4b0aba280c51e879111be21ec0618209126617d4222826d0d2e30342f68307078e163c4aa8b7b169a3afc62d8d8904a62d4c5a887d9197e3b04631820912661f646ad84b71a9e189c2208cbf178a2efc0f58b1f1de63bdc5a0845702b631dc6f280bf1a720f9465b853913c20202760c7a9116e1f7c2b3846d029a06b403684af1be6370430f81350caa0b9476084ab18c2289c2688dcd18c624cc43987d89b9b37346538ed9196a32dc3e380bf199e0c143458b0f10920fcc24986c29b9b12ac65f8acf0eae231c75c87c69dbb2bbc3638153110e0fe42598c3897232d3475f8c5b095e06b277cccc505ae14e2730cd4113953bb66828ca71dda1b8c05f8cbb19620df40e68bb704e23982776cca71a4e341477a894903553bce69d80f91b5e331c0ad4eef98c61db402686a30a8e167405386f317023bac192830d1316356c25b8e6d0e7e285c625855d140628f43c888df10f6030c104893311322dec5a98b51008e3bbc69d8ef31dda2e04631876d009a1a8c2a3859d014e1bcc7758325061a262c6ad84b7189615745018a3d0f22237c43d80c3041239b42fa8d8916a62d4477c8ec1026a37cc0d64ef99a0a2f645c08c0d0bda0c1c1bd8c630eda013435185470b3a029c3798eeb064a0c344c58d5b096e309c34b8c4b0aba280c51e879111be21ec0618899008e3be47778ef317222dec5a98b51142e267439f8edd0882189c6a787a9035a37345a68ebf18b612bc69d80c3041217d46c4825316a62b0c50488b7144e19cc6f98efb09a21fa45c78bbb0d853bee69d862300653bb63ec8cbf1dda318c10489330fb22d4c5a888b7161e06b46e0865509563632776c7a91a9e189c22088b7163e2c3c0d68daf1b82326c32a82cb00d139b673684369dbb349c69d8d05165a1ea46a78627163e3b7405f8cfd1dea25240d54ef185962c341f98aed1de12e3e3398b8f1dea33ec67e87c7017e03fc04d83b8971f19cc63180c3041224cc3b6804d088a1f6465f82cb09560fcc1dc80330eae2c3469c89531a623b6436180810db23a6277acd270ca53bbe631876d009a1a8c2a3859d014e1bcc5c08eeb064a0c346258899008e262c6ad84b71dde3bce2a187a91a9e189c1d884409ddf318c3b6804d0d46151c2ce80a70de62e047758325061a2f646258899008e15745018a3d0f22237c43d80c304da262c6ad84b7181a17b418383c70b1e3bbc77b8ef30f513bde6a78ef70c4e2c7c2204ef99a923be469d8eee9df3318c3b6804d0d46151c2ce80a70de62e047758325061a2f6447a8c2705d6262c6ad84b717ae2f4c77c8ef5171e2f645c08c0d0bda0c1c09d8d490e96242c67e8c630eda013435185470b3a029c3798eeb064a0c346258899008e15745018a3d0f22237c43d80c3041217d4222826d1316356c25b83c712aa2dec6c4825316a62d445968441116e189c3ef853f0ace2674236814d035a01b46f98dc10c3e04d432a82e51d8219cc6308a2709a2188c77885a100661b0c69c80bb0f8e3b9c345815b065a3bb277cc7a91a9e189c2208b2f05e60f0c22985c5079604144a2820298ef2f145df815b19a6343c27d4ef59a92318c3b6804d0d46151c2ce80a70de62e047758325061a2f646258899008e15745018a3d0f22237c43d80c304da262c6ad84b7086e30342f68307078e163c5e28bbf1de61ea46a7886d0c4e1cfc2208cc116463bd463b4ef7886e2f145df8d4f10da189c39f8441198236bc77acca9198e056c66984fa9de708242fa8d5b096e34145bd8acf1b12094c5a98b51165a110445b86270fbe14fc2b3899d08da188c0a681ad00da37cc6e0861f026a19541728ec10ce6318477885a10066289c36180bb09a22db40ef8ccf0f8d3bc63f4896300653bbe631876d009a1a8c2a3859d014e))) (q (q (ReplayFast.packedGroup 6 0x1f04664503f89a6185a81ec4d3008940ee269833aa073134c3ad503789a6112a81ac4d308a140ce1c2839917b533be1c2808719dd40c61c280cf199140be1c28268a05b0e14448502b870a1f52814c3850509409e06d82d518fd409606d8a0aa047036c112502181b600ba80fc9d101b22c7280ec9d112522c026d7c9d109fa36ba80dc9d10d8940664e883169ed315e43a28f68971b15e42ad8b8ca02f15e40cf8cc8a02b15e44bb5013875e17b46065011875e0cdc7b4500f875e1f145c6500d875e1f9454a500b875e14f2804c3af03b9401e1d78196a00b0ebc0745003875e1c3a800c3af09cd3ffe1d784429ffb0ebc5224ffb8d3620b458e4acd8d3609945664ff98d360daa7fbc69b0a913fd634d87cc9fe71a6c3494ff18be20c4458e4fef8be200646524fed8be2184c5664feb8be209046d74edf8be2244476f4fe98be2234463f4fe78f8e11342684fe58f8e27b462a4d9d94121b0c1eb81689ac728243618d631b393f8e406892718193f86406801317b53f7e40689ad19dd3f7640685b3175d3f6e406829d17193f6640686b719913f5e406847e9fab20f46d74fd3925636ba7e8c73f1b5d2ce60758b389f9f15dc59c4fcd88d22c727e5c31f19493f2611f8b009f8f13d45804fc582823b7a7e1c4df1dbd3f064118ede9f7f173c76f4fbd8bce3b7a7ddc94f15993ee60bb8acc9f6f14845664fb58fe631fa7d9c59118fd3ec60398c7e9f5f055c6064fad864230327d5c4f918193ea606081269f4f22e45ed4fa591de2eba7d1c0531ed13e860d38b8c9f3f26245c64f9d8c9a33227cdc88b13e53e6651887809f2f07844c54f9590f6030a7c9c8bd0acd3e46226813498af291c62b4c4f8a1a313a7c7c93d189f103c6274d359a321aec22e80150ac936d669a8db49d3334b474c4e8b9a7e3a2a6c7cd3f1b1d35de68c8d769dbb348476e4d999a7e366273dcd2d1cf539ae68e8e6a9b7334b45fe8db89d3f347474f4add9a322b727c6cd23196a07d42af85fa9f1734fc5214e759a3a39d2738cd351ce134de69b880a9f1334d40024f879a72116a7c2cd3f06993e0e69782e69f0334bc2584f7f9a5e20127becd2f11c93dee68e89de9ef335042514f779a3215927bacd1913213dce68c86569ee3346444f4f6f9a821a227b6cd3904bd3dae691812c9ed32b444284f679a3221727b2cd3700493d8e69188fe9ec3348c2dc4f5f9a3a203a7aecd470a713d6e69a84fa9eb334140ef4f579a8e1f3a7aacd3510753d4e69a81589ea334d41914f4f9a7e1bea7a6cd3f10c13d2e68e84249e9334740524f479a7e14c27a2cd3f14853d0e69b88d49e8334dc2ca4f3f9a6e07a279ecd2d07d13cee6968a389e7334b410e4f379a5a017279acd1d0d153cce69685d0952b2a542474f319a8e2932797cd23049d3cb669181649e57351c32e4f299a8e038a793cd390c953c9669f8a609e4734740914f219a3a0bba78fcd3f03e13c7669f85a09e3734d40e04f199a8e0d3a78bcd470e013c5669680a29e2734b42104f119a5a2722787cd2d04cd3c3665488889e1735244854f099a7e1c5a783cd3f00653c1668c826e9e0734b430a4f019a5a1e3277fcd1912b13bf668c852a971f346430d4efb9a3205fa76ccd2f0c81373666c808298ef34b43a74e839a3206c261accbf18693a06568850519f610b40c08e8110a23a0c1bd4ef5977a3bd2751cd211d4531965dd8c649dbf2c4c76f4ec99a423b2272eccfb1cb9396e6968e5a9d1b34b47464e8f9a4e3a3a629cd2118a530ee6938c3a9bcb34d46f24ea79a8e3a9a5a0cd1d1db533565b98cd498ff323c63f4daf998236ba619cd4718653b1668e8ec49def34d44558ca30add369e5888da69aff2ef46bf4ea997723aa2779ccfb1d013bae77583f09a9f353c77987d1122615b2779cef3037a271c2b64ef388f6043c3e84d4f9a9e3bcc23d88d90fa13bce0de80a10ad9353e3e881430ad93be669a8b1516320dfc645856e9d732ef467d8ef49dbb2bbc65c8a489d6f34645e18bbf0d2235da70ac15b12ae237a744cb3b17862efc6c28e891c2a1142701c4d30c4130d6693806904e6176a773ccd11dcd36d65e28bbf19f6397466883971b6a13ea62ccc430b82316417281ac988f348c40a4c259a46131a6e9cdd30eda22dc10485b70bea309462387df04a604d42b38c3508da380c0d64d8b99ae34841288d8a9acb35944514c47916e311c3ef8eb710053bb653d8de9870a1eb262fc26105b2309a6e0c50111be1d4c3c84ebf81fe04240914dc396fa2dfc62e8e990e6a2a3e66483af1041367633c82c9092236745478a8b1b8536766ce8ebe9d0b1f2441983f71d09310611180d518820dda6e3cdc7116d31be1bb84649ba722dc6e98d5e9be737cc5ea833918de10541014df39be61b7c47a4df3937e31ba630c6f31d83029c6fdc59d1d63151c3518e359c6a10147584c6b82be3bbe7778c6b1d7a37ea777ce0d18d531be1d48651028a1bcc053859d0a8e1a8c0d68e35080a074c4c980dd0bbe291c3ca84af18de094c61288b71b8e0f3c2024e35809a1db41e78e349b4b36943b685b716a60afa62dc1ad1696316a6d2c1ad1696369271acc63057d30b63908c2d096d30966c482be952f2a5c71a8c24952f2d4415f4d5d835a2d2462dcebf095e316a612c1ad16923692627cc4f1849395e5978b371cad) (ReplayFast.packedGroup 6 0x2b727b6ce551f123db4239833d1fea2ae27b6ce551f1211cc7b65155999e1f8c5b88da122a731cc85d51519c2631428a7c585123e0af479c8de5102238726dfd06b1cfe2dec6284e359c6a00442b18dbe98f731ec71a514d8da6062449d8cff176245241a58c5319b60e1c8a5ce77188d45265d8862519fe24ec83f91479c623682885d06d221545167658e67024a38a28a1ccb51e4545066599096a27f434c04a8ed4a27b2dc48644f939ac23e4c6ee913b16f6384a89dd06d1b3544e65908fc6a26f15a462551359f2a44cc8908e14a2673e540088e14a25741b48955131976244be6808da8a25b39fc8358abb18a144ae62a91251fc944a65468a91224f290483b51259576384a630cecd18c23b2c891cf951ba536be3228daea2432ac46458fb0a23f02c47ba4e6f8a7e39ba88ed05d1ba9446e71d905aa2333e2473884731571445e6ca8dd0a22b3e548825025942e14fc8128d511d26009c6618fd4a227333c5bd8da121d644027a1c8111e853e668718b37166a2cc47cc8e0b20ce300c6038e26a1c7438c59b8de0a22341b45638ac12215443e68a807f0b0a3d4a886cb15162e3c7c3a08f1ca2173f9462a8b7b1c25442658d8b151642144a883cac71cfe2b045bd906b18a144161048e370bea440e6ef8c58a203333c79a50ff98863f8287acac118a243d456390651b36310c6fa8e130bea377a87ed0f5158e41947f28fe71c26310c879cddd1bea43ca87dcb7316ea368287ccb35166243de7498e45180235525a7ceef1c8e37745638ac11ac243968728e129ac7358c5a786c30db605a25a7cb4b169e30f287acee11d0943ce2fa8e46a1e312b42828f7118ea3682877cccf17722dc46298ea10e7a180c86450ed99f241fa875c9e3216943a667c8bb104f609c4873d07f1ace3ad262ccac715823162872d06d16f6366a564cacb15923bac6a5c22b1a95438e59a8b310a7e30ba870d0e115922b1c560906d1c262e145c18b7b1ab6366c6d150e195922b046b08c5121bf2dfc5be8da31ab543765638ac91ac6384c6b04d7d959e34146be4ef19a4e34fc7784d6f9a4e2ef46b74d4b9482019c6a54e9d9772348474e4e799a4233e473c4f8f80ce13a448c8a0907ae3e3a627c06709d22464361804f189d3a865dc8cff1d4139062858d2d1c81436e578877d0cb62842703cb3b029627747034f0d82960f0478650d995e2036c0da8a10a1af2bc44e8899514213d66567857905a23d6286ac3af08aa032a869caf10d3611bc50850d1992217c41f186e4a19f2bc42f887cb1421433659d880d0976381a865c80d0f72032a864cacf101a23347ac50c795e20aa450850c5967602e470350c396761a6470350c183f63c3285fcacf0b1e3d6285ecacf0fde3d6285dcacf02063d6285ccacf09323d6276dcd1d0eee141476d4ed78f2e2ac476b4d91977234846808b6f19ae346436c84f111ba36441574e9199ae34842858e90a16f2dd468d82f4a16b2dd468d8128a1672dd468d86a0a16335140c350af9a562f0414150ad9a562f043d250ab95de34841fc50a995de34843ae50a795de34845244d8d961e349c6c650a5954e345c22350a3954e345c31b50a19a4a02ba84fcd2508552ade68d8ab71165427665f8d2700d1426e65f8d2707e542665778d211491425e5778d210bc1425665f8d270459424e65f8d270bb542466a28964a11f2dd468d84c2a11b347c2d34d339a662f2c2ba508b9a4e2ef42b050899a4e2ef44c650879a4a089a842cd27177a06aa6e4cd431b91420e69e8bc90c75420668b8b690a6541fe66b8d21114936de6908db6a0fb335c690899a9b53348466b8da8a0f7348466b82aea0f3348466b856a957334cc55c8a14a0ef019c27489190db63e3a66acc8d101a1dac66a4d099a522efc6844dcd829624c46e6507589a617cc6e65073901a1da46e6507188063732837c15d1b9931ae45b81cd18d619bc39b4dc5916e37140e64ee1916e31ac7704de386fa378c1fb853498af0df462b80dd0bbd384e0d68e130ca939fe73f81ac9d0b3a140d6506d835a0b941b4506b835a12bc2a7506985461f1c31f84d098ab0a8c3e387b118a937ce151863f026938961798441017e1ea47128df30232154a6f9c81d1be537666ec82f2a0cf0bcc1b682fe98df0f2c02387f1113130ae1e58325185631ba6e3c3cb008e30ac3964dcf9b9e0f2a6eacdd507953b0619285011d82280c0304df9864a011c6fc846498830c9424d8c6e986f30dc1924c6198c20c341924eb182b609147588957022137ee6fd826d02b538460ad8c411c21399e1228e671d613aee15f87d91d76371a6fac2bf1bea04aa832c03b0ca9418e22080bf0c4e2022713ce27088138f605f87a91c7a2022749ce93017d41863a985009c5302047148e349cd323d473482029c17382c47a505f91ea015404b505d928a080a71dce3b0405416e023849b0e59393e02388cf11313bbe7778e4e963b1df45038b1c96031df42f78b0098ff1df424e8c7ea0b3178c3608b1c994b178c1cf8ca4a0af178c0838c7ea0ab178c11a50538bc61bb2828c5e30165413e2f18280a09b178c1214c0d829620e46064bdb829615ec5ed4e438296390a5d7c14b09722eba825c14b0d6541260a58a84a08f052c370504589a61a7c093504389a6073c5ed504189a6046c5d74a9589a626d454a4cc989a6)) (q (ReplayFast.packedGroup 6 0x4a049199285233548e663184db1d323d1c6be86d9045e338c6768de318f248e479452858fea4a0e4c78ef6a50334e442b8ec50e5e4182908cb0f16f6310c6b08c5920da384c7f39211196a427461a81eb021643da93fc3190fc62dc45e18bbf219242e43ac903523cf3e146c291e6a4fb333c0728b71170246dc5e18bbf0fc60c6486490b91afa1d6481a8d39103e085c19f8f851b0a318c8cd8c27131e240c88a8f0f2242091c4978ac91d8149ee0f588731cc949e60c28aad1e0949de40f8f38a4eb38c46295273a412384a91dd25d2335318e35e83ef1bde318c6f69105157148463f1831916da2e048db8c4317b249c47f38cb5242249746be8f472336338c6768c8d123648ec7918e89181a23a44378ec0a42334e49085271999e0c146be526f960e32cc61a526da31e2f5c5e98e3b18dd49ae67190c89b3709c475a51cf9bb21a0c30691cea3bf310c7c891df1b35465e3419196a4d3310c836913b1f22477a933c677231949967568f70a4c731cc8804d579a26355c33b9035218549862e68f32a4bf40441bd525d99a626cc92c9252a4b7381c85e52599eb212f292bcd79217949562068c26a4a31ac45918a5924a1494e5e28bbf19a6343c7aa5247a48e3762928ccc31fa1493e5908645247b330c91e524d976a1a442668f751e9a492e6ba84eca3bf3624588818523bd49266898e06a44b310c7f38c812449491e16c8261239d49167738c28a41b2acc9065243a3be3622920c4771e5548fe6628b2108ae48f63868fd09ce3263c738523b9afa3d1c676822f18f2312a91ccd411db948de05e858a99df316c67752359ade3d1a919ccd301f235f2918c81f065a3a62913d2271bb148be2468faca45b0c14614522b9ca23d646718ef4a4532ecc77a5227883614748e75225997a3c8a911caad04f23c12618c62b0e1a30c2910cbd717a646728fbcb0f23ed487e81a90b8a43b486c5d98f4721120b1c2968c26a437106c28e8c26a43333e477a52179ca23bd290ace470bea08247ca8ecb186e301460491bca24744547249122a3f32b1456192071d8a320c8fc5213958a2b0c11c91fd240208aa908cac5158647f41158c832285483e8368fe6a22b1af41f78c631cce392488a520d99121eec7de51cd89ae3952904cb8124112c5e58b8b151e3d47ee3b0823923f52d3e6218c5922762e0461b4eef98c6310c7778e95169e08247ca8ecb186e2e048e651f1a3c647c4723520ba3c2299c7c88df320da2e045bd8ddd20ca482656391f2a40f32e47915205990246fa8d7d08b1ace460272dd1af1cb5480e83d8e2118ed3bb67768f60a403320c8ffcab1231547f60d48ec4a3f72e3c5718ec4a3f306a411551f7996e30d484e8d55004e31328facb8723e730dc72391f19d9617d47ca8208a3df34ec2c28fbd191237ea8d4cf911c8e46a28f5cb9117822efc79c8f33144a35048f551d3942e2c3455591d3213947b60588e829d6746648db91e31d963aca8f5ce01196642628f4cc991f61479e4818c26a3cb33b479451e39d7a383461b51e19dc23a1257bc5430762235c87b4b8f971e2bdc77e4e4da31e46145ec8c2d21c638247238e4d0bea08247ca8ecb186e30146048e6ea3bf2aac78251dd88ae476e6638fd0a3b332045598fbca3af2c8c7e851d5990608aa8e9cc991f79474684e8b071c8e38028e7d1c71ab1440e62191cb1ac147368e68b87220630da8e6cc431ac2391c6ee91cb9c262aec89d51c99c8a3a4c8e3cb2d1aa9471653390691fce470e55d9064a3832c2c2c551bf956627d47de51bd9aaa35428ddc7f91b1a2bb478351b9a31e2f5c5e98e3b18dd46de5eb8bd3233946d65e08bbf1e7a133c799513f955a2b72778cac5155a2c3465f8ef1158a2b0c5568b0d197e2ba4575820b213608ac0a483132036323c8698b010d1a46ca778ceff0dea1d5451f9023203602ac84e8ef1192e26f489f51b3937a3c1a8d8cb17162a3c1a8d7ce2120f546b66168e08a3572e045ec8c2d1c12391c7268dbd8bea30dc6de8208a353377483651a796f6310c6b08e131c8e37726c4cb531b122d34627cd9d151a2a445498c4ea34b004489051a39906462a8d0d06d1c8e37728cfce3b18dd35965d98cfd11d21a0c6258d6522cd467671d8dce9d673e547598e46a33731c41f78c631bf6385488ad115186d46668c78bd717a644728cbc60d184d46568c78bd720ba393a8c9cb0b087e162a8c8cc4317223774700906d161610fc76e8fe6a31f318c7668c611d9644528c6cbc5177e344c7ad518b8ac63ec286acc9121a946268648a7f1ee1461e66b8d0516de212486490b921de29fc820879f1ee146167cb8bd717b239a28c1cf7b209e20ba8c0c27b20f145fe5fe807f20e945f665c90aaa2f72e145c18fd8a2f32f3c6e75177990a3d7a72bce57189a181a8bacebd0c0d45ce5858b0f22be380289bcd0b0cee25348669136a2e329040338eeb202d45be35885971fa145b66809078a2d73d6489d51698d223dc28b3c52d211545965bf8b7d1991437e7f390df18a9458e4b39078a2c32b045638e1318a1457e7778e469837305c60f8f849847308c60d8f84a2bb2e1c8094c5b99220e1414980ca9abb2e446ae8c5b1fb1456e8358e7f1fca2dec4dc8c50a2b321cc0f58c30a2af094449d8fe71ac52ae67148ecb0d7a30dc1f78dd31bde37b27facaa914ea) (ReplayFast.packedGroup 6 0x494c8cd527f99761e9c84c5225a36e489493f920b12c63622905cf912416470c8368ac123ea37726f9c09b1e4549fe8db927f170e2dec6f98d89244a463c8c28de124f6310c55691a70ec228fc811853f1c9a3774836913b13ea35dc76f919b194632346408fe71faa12f47288ef2a34f46dc93f8b8716f637cc6c48aad16223c127eacee724ce3a4c6a88a591fa9325e6438563242331fc7e151f79e1e091c760527fa36e470c6c4918f230a37846218d6124fe46dc8e191f71b1149fe7268ddd1c2640e47fd86f4a493432439e51efa3de3cca732c5430762399281ccb11227d3bc68fc8e00a2471af41f79122a3ef1d845568b111e0949a62c9919aa44b46dc9129269170e2dec6f981851b1149a691291b7238606146c44e8d97822f5c5df8bd31c1e40fc7998e8d05f63dba912d225231e46146f0927b17b249a48fb9224a4d330b4704919524d2106c28e8e6ea44b46dc8e18d89244a463c8c28de124f6310c6b08ef11c9a37748818e13243640e47fd86f4a44b46545568bd91c1230b43b08b111e09490e56091f4a4d346dc5c38b7b1be636246218e4d1bba44ec555906d0a7e2f145df9269147e018c9218d77209e466c9128de5023e35cc3ac8f471e9e250426692491cdd49a65bd8e4d1bba49a2912cd390e9a085c9128e92a3ef46dc5c38b7b1be63624556876116223c1293cd0c9061143be92b8eb89de31d848db91c31b122c445568f04a0732e048db91c31b1240e48db88631de140e63f18b71159e49ec5e18bbf169a2ecc9158d6f051a206c7c28b9f17fe309c29689031836422400790392076420404c4ef1a22a13145c751b9a3723b128e9c2471e1d470e8f08f912386482a8f7ce0f001d476e61691db1ab1490e8db8d3b0b0a3b7c644919a9c732f1c5e48f84a4f749ec8db8eef231e310c5eb8bd917a646647598e3b1c123774616913b142e38e45ec91991c1230b43b0927b1d6637748818c43227641b48db8e0d1be63bbc921919917b23824616927b1d6637748f79102a487490c6c48d31161a09e408a8c6323a6445271ccc6f237e326461d51eba1ae40727eacb231fa93f0680d8fc0a3a72e1c8db920d2336054c62183e50266366469d91d323b235247f38f4d1c7247aa6d7c6451566326c64c8daf1f81497665a9092a3e72e1c8f951bb86322e1c5ec8bc517862efc6f28d9911e638cc26690351b0a3eba6bbc7bb19123b7a8f9cc5923e547be18c8b6f236e310c5ec8bc3177e377462c913b176a1a4455991ef1aee3dd439a8a7f1aea376c8ae8d8109da0194553c81b18362e7c04c527797822efc93b4d6b9ad641fa6dec41918c546a66f384bc9be747845338df323522b046de52439b122c3492151ef978e30dc8f751b991363b0293dcb7b170246dc7778c431ac22f6493d8d4923722c3c3118aa7165e2ccc8cc8eb31c1237743908c2d1c26285c4ce909d213646ec5b88cb715da135c87b8f25233634e492e4aa7a36e2b3c9058b7b231e46146f08aa71b123bc48778ffb029145be591916ea37349ec8db8eef161e46e46a4918f17ae2f645e98b2f1666466471d8e0918de1c846168c5f142e49e487b51b9a372317c8fb918f17ae2f4c82e8dd4a3ef2f647048c2d1bb230a450b91f6a4f332dc84e527b96f62e048db8eef188635845ec927b165e2ccc8cc8eb31c1237743908c2d20da384c50b899d161e49e43fc86232376427426b8b71196e32d48cd90f71fce04fc92e5279a4f646645ec8e09185a0ac45eb8e3b236e2b3c9058b81231e2f4c637927911ce061488a8d8903b629d493f8c8d19a6388c8cd527997ae38ec8c78bd318de46645ec8e09185a285c11c87211d6637748db8eef24f249f49085279a36e3bbc8cc8bd9161e38246168761159e482c93c8d88a4f746dc567920b16f63bbc8c791851bc249ec5538d891de243bc7fd8148a4f746dc7778b21231e46146f08b81188649ec64b88e703b644548d38ccf24fe46e28d3d1b9234e49fc29f90e3235633b46698ddd1d12466c8368d511fce331c0f58feb196a13ac6174c97a31e46146f08c43192e49c493e91b8a4e3469c8dc4c97a1c646ac6ee906d192e2f646168e09232a0c643f1853f16e22c3c5908b81236e2f0c5df8ccf24e242e46be8e93206a085c65b810b1b0a466c84e902508ae354264bcfe7196a30bc7fd8148a4f746dc7778b0f16422b3c9058b7b197e463c8c28c431ac2362455692790ec21bd43aa8a3f21c646ac80d8ddd1c262b1493d909d21a6325c76a50ef970246dc8c7918521c630dc7658f95041217d462191ab1bba41b45c88dd1185e32ac6598cb51b6238047f3827b109243ba778c6230ff22c3c590918f230a37848db8a17133a229c84e909b0202326c5a3916f1de237748d892149de32c8458787f9142e427464d916f0c46229c080909b168e325c4ce8cbf1886358462c8e1316722b148dd90d9012a3f1a553c6230ff22c845bd918f230a310c6b08aad154e438c8d58ddd1de2384a553cb0f197e1d8450b88a71dfe427484d8101154e325c6558ae9168e3f1c85090cf12bd30be29f8b0f213a30d40f58c2ea34f285c0a9823916e22c3c8c791851bc23b845bd91b723c2310c3f18319176a48446ee920920ca469c7f385f5196a082484e8c351f2a07ac0858ecb242a43dc91c8b1516320ac423c8239170246dc35e8ed71592)))) (q (q (q (ReplayFast.packedGroup 6 0x310c5a78b7b1bba44ec93d922517762e445ec8b6f06321a447799195001e1cc47048ead1ae63dc44248e011616491292dc84920f53bc68c78bd717a64472922cb4f170e46dc6168153241a49fc922919aa4a7003c3988ead1ae6317492986d91de149a66f38e74969f2d3c8818ddd236e47c491dd18f17ae2f4c88e4b4f969e188c9128b6d169e34c493d8bbb231e46146f091b7188635845ec8bc3177e48ec9128b6d169e34c493d8bbb236e49a46ee91f1232a486c473912324b6003c75680b11ee949a60a98239244a2db45a78d3124f62eec8db8c431ac22e445e08bbf20da384c904879718c6465c7f39269001e3ab47078c5d0db238048fc8d391e6635045858edca4d346dc63192090472489493d8bbb172249a469c91f91c0233e46358ef4a4d349ec9128bbb24d246dc631920902a62db45c88bd9169a370c74686d90bba380490e919521c6382291dc53f185a39347048ddd232a41b4709921b2476361c7f388e72466448c77a800f1ca21f8c81a84ed23cd48ee8db879718c5465e5b6927b1776333c67d832d1b0e317490d919714fe07448648d79209648ea6c3cbbb1d720cb46c34b4f969e2f646168e092165494e69c92531d1931ae5dd8bbd19f21b648e0ceb51d1e3b9291dce8f18263c2a929cb811a7204249295269a4f633f48cb8ef4a167463c5eb8bd320ba3752919d27b24362e048db8b9119f233f47008e93161602f476e901912de47e469c82d724652d3e8db8b4f220637748f8918f17ae2f4c88e51c59c2a3e52660ccc11f8d40a68148e890e623f9c66790c8a0532e044ce927b236e310c6b0906d1c260b147448fe7199e33ec75c8f591d1e352425e9028969f46dc5a791f1231e2f5c5e9911c969f48945b68b81169e267411c927b177646dc6218d6117222d346ee906d1c2647147b2800f0e623ab481b8f7518ba02c489182c5216638049348fe7199647e469c810924763a3292dd27b1dea42246718ce50a5a309c2068bff24b5355e65c8b0b087e426290fd27b243e3ae26cdccf11b3549a65b68b81236e333c19690c918c634ec4d992691e3d42ce8db90b318853d966ee906d16da2e0411c927b177646dc6218b91178a2efc7b28e011aae465c90f8fe71d1247e46318d3902123a348cd88f3136637926abcb8124f646dc6218eb921123f9c29691f9184e04245ff8d572335487e93d8bc3177e333c67d8e8f184e3044609921f10353d9693d8bbb177a46dc6218cf91dea3ad47478ee52167212436c90b2a38b3774836922516da2e044ce927b177646dc62186030dfe13c48918c63058a3a247f38ccf19f643247ac8731097a3ae47478d492053309c792926724d142ce7f38e8918c547567628caf06f247547914e899386484a5a7d1b7169e440c6ee91f1232a3b84453927b244a2eec8c791851bc247846218bc3177e2dbc18c8b211d12003c3988e511d5a40d42768c5d1b0a42cc6a486e3083640a48e491c51eca318c36c91c0a1670c645a98b511c723f6a744d1b72206463c8c2922506322dbc35e83ef1bde43d47708c4323c2229c0a9927b177637847448d490dc6106c28e91c9216637748db8ee10712229c93d8bbb19f63ad41388e4718d617d465882091f2a3b2c61b8bc7179240a462e8a7f002a35d46b98e1b09da49f493b8f8b198a318c69c89e11eb942ce8e28cbd216649ec5dd8ead1c5e40fc7ba8c5d242a49ec5dd8bd717a633e436c8eb51cc2295483c5215a16e378a859d0b31d6a33e48e04e899bba46dc770927b244a2eec8c791851bc2422477a852d19ca33e467e8e891bc6472458580bd0b1618ac38692149ecb32f41c4823913c210647ae8ca31e45424665c9096a38347046f150b38e0a177404e8633188647848e28cbd220637741c4823924f646dc35e8bc116a62f5c5e28b51169a09c47cf8c6b216642445e38bc91ba63d947c58f951a723b2c8308a7918fa3c8285bcb0b017a4262814c32d1092318c8c98de2a4fb1af41f78bc5177e3b2c70a8c37042e2f1c6f24b4fa44a46dc5a78ddd23e2465493d921b23c246dc904906516da2b3c11c8bbb18862f0c5df8b4d06321f8c93e9235245635bc7c28fe71a720a342508d85184e308c60e90890e6229ec86490291bd2338c6468cdb216e3c8c7b58caf18d52d3e56791b71886358462c906d1c262d3c7658f95041217d48db9209158a2b0c9128b81047249ec6218bd92356003c3988e511d5a35cc27691c316da2e04072927b177646dc5c88ccf219226cc301919b1eea3174058832d109244546318e01087e263c8d38f00a3873f9c8e18e09232a0c6490d87e31e8e3e1469c84a1237146ae93d922517762f648d591b72412489445381530472310c5c8919124f648945dd8b91199e33ec75c8e8f1a92465c6138c291822304c8c38b21238238028c8cfe7232249ec9128bbb177a46dc5c88dd119f23ad477a8e8f1b663b948cb855f0db230a46de8ec4a32338048fc8d3921c613c48c88c62a35738248ca921b21123bd429691aaa3873ab48db9209244a2db40a9823924f62eec5c891c318c613c462e86d91c0247e469c90e2a35733947448c269fab486c7ea50e3a44a2db4567927b1776463c5eb8bd316163b7405e8e3b185231bc62f8fd58fc648d28e0c0bd238148ce919919aa34f24bc890822aa3872e048db92131a7210643fa8c2924a7) (ReplayFast.packedGroup 6 0x2a52919c6d323bd48966459224a1c72ecc67d82710da63ad490ece7d1b4132465b88ccf176633ec5de8cd70c4a393439e8d831c5e3ccc8648a7b081a3a3c7d550cb9922432a6becb710fc6247c6be4dc3824a09d48065117a22e3d92635cd9f1ec93b766b09055a22e41aa6d7cbb11fa724ec3128c529c9b24ec62952439b3e39fa8f0cd9518ad481e1bf8fb09e672fe45f98fdca3f329047c74c5999a2085c79a522586fe3fa28efc353188d39e649d8e789c2f419c70b528382a63ec484c8d291a823cea93ac93b176214143129275168148be645922e9e9f3d3417e8f4e9db3091c76c521f9c9e181c82e8bcf18dd3f56178900ca4a72c945958fcaa32f063c6aa522f86fe31fc7d986631c463fea926c69116de2ed418c8f751aea13b4926922f1e8d3d968358c509b6b424c3a09094a0a71ddc5da8cff1dc547de5da8ca71966362c7005129a252368a763c7771db631d47b84ba79c6e3b0c5e28d611b2a37448354bc5a252358a8b5cd9f220d467e71b8d94a35333448d4518fa31e2f5c5e9919ea413463c5eb8bd3233d46566678b710fc6486c877527b881a4322746ce8d232a49ea744c67b1b1146567598ddc9d1b310c6b091b72416362474691b7188635848ca91b71d12482c6c48b4f09263bbc55d8ac7155a310c5e18bbf169a2e049048b710fc6486c6ee906d1fce33ec667916b21920a3425e89eb02f61cc45e28ef523362c0c5d38bb7103634c448f886318c63b1c8918add131e44040318d39067e414c8fb4e89a2063acc6ee51959c2637748f8918f17ae2f4c88e4e8d9d1a2ab45a78bd90fd246547048c2d0ec22c440c28adc9d1b3a34709512180224482746cddd23e23c0a62fc7e316e2333c85c891f103e35f462f8e8c9afb34fc40f8ccf1af949ee5a78c431ac241b47098f910b1236228ddccbb1851485e5d99216a073263c2c98f10978b2f145df80f9042e37928d4cbc5177e085c79a91a91bc940a61808fbc969f310c5a78eb31bba40a45bd913b207246645ec8e09185a039483687211c1a2f5c71d8b33165e46dc8c78bd3241a466c8dd903924f640a47448b6f235946ee7f38c8123b246fc69d81db0fda31bc8dd8d390e9a0f9487b8c6313c23c42744cb4f233238348db8bd91c1230b46218eb31bba40a45bd913b241a466c668927b19f640e45dd83890e422f5c71d8b33165e2c9c592918f17a60c64278860318de318c8df8c991d123b9c09f8d0f097a36d46f38f649d1343dc57b86811e2d3d965ca8f4aa4270dfc72c50299d6637746218d611c26440c81c919917b238246168bd71c76463c5e99029242631bc7b28bd71c76463c5e9921318de46dc7448c6318863acc6ee906d220640a48cb8fe720722db46b08e1324f62eec5ec91991c1230b411c92531721484e8db8e8918c6310c5a78eb31bba41b48819029232e3f9c81c8b6d159e3584709927b17762f648cc8e09185a197c7068b27166e2ca490d87e31ade3d1c7c28d390a3e34f4760889b1bfd3a266218eb31bba41b48819029232e3f9c81c8b6d159e3584709927b17762f648cc8e09185a2f5c71d918f17a63a249098c6f1a723f528cbd03916da49ec5dd8bd9169e46647048c2d056238345eb8e3b165246dc8c78bd3199e465c90f8c630e62432469d87e3136631bc941919aa05340e47598ddd22062db46218d611c2649ec5dd906d17b246647048c2d17ae38ec8db918f17a634c418c86ff09e2180c63791232052318a81cd19917b2382461687611d66377483691b72416362481c8b7b23bd40e67598ddd18863584709919917b238246168761030a40e2941c593250548ee69d90cc969f46dc5a791f124752d3e5a792250d22316493d8bbb23f22dbc7ba4d698d222eec67c86d91afe35a47b94f03a31e2f5c5e9911ca3f32d3c8db8ddd18862dec89d91f920da3f9c6408ab3157e2c4c7818c6316423164912927b17222f045eb8bbf17a600540e88e1b205e35e46bf8cf919fa38047b78aef16163ccc69c920712de435c80e4f03a4f62d3c77091b71e0647cc62191f916f64784533924320d2463c8c28de11c9a054c6ab8de319f231649128bbb0d2235fc0078ead16de3dd2781cc4323f237748368fe70f2e2c8462c8b4f24f648945dd8b9103021a445b78f7503a235e46bf908919f235247008d571da6464a8fccc59169e49ec9128b6f235b2eec3488ef31ad23dd28eaccdb188d316691291b718b213c4631524599f63bcc73e8e7498b346dc62c91f1216531666988b4f16f6310c6ee8c5920da44ec55992451fce32048ea89f513863b7c7df84a71cca3c228eacc431bba41b49228fe7244a2f6418c91d5235a46528eacb4f24f606046218b7b1bba44ec6408abd157e2e1c8db8c59186e3b2c7ca82090bea2acc696922517762e446e88bd7178a2efc5e9823902a648347de8d57233634ec7008cf91afe003c3988a7b1c5e40fc6b98de91bca34e476291d51a3636c413d91811ec20544730524598862d3c5bd8ddd22762acc55f8abd164234c45c3927b244a2eec8c791851bc246dc5c88bc5177e49144fa8b6f0dfe180c0c086911de6448c00787311d5a35cc7b88849192e3804115843f161624bc8fc853f1e06466c6688db524ce3b9c6f28ca91aa22bdc7498d391fa636bc82a8f5c9e072acc4c785931aee0d1478151f982a646fc64c9098a48b)) (q (ReplayFast.packedGroup 6 0x39ee5ae8da0a4c726cc9314e3f8da636826a9cd53165e38fa7e5cebd1c1a30dc7658f951b4a2a5c7e58c071c6e3b0c6ca8dd120d635847f291291ab630f45588c831c1230b49008ab9259e2dec2168f6525a62f145da8b6f0bfa13c4741873503a23ab46ed8d791cf62ed4032842d13723aec6328c19182e4b447d14e7b9f7a1fb47d852d196c22702967c2391d963e5454b8da520d635848948d5b190630f471b8ec323ce39fc6288b71259e47845d886250a164b445e2880109e23a0c6b58a7f002a329c67c8cf31c363aec6e28e7b118e157c69c8f209f973af47068c371d963e546d28a971c6e3b0c6ca8dd120d635847f291291ab630f47e592d516f63d94965920125a62ae48ec8bc4a5ab3af47068c371d963e5454b8da51c6e36546e8906b1ac244a461e8d5b1d86479c73f8c512596285c9008ab9259e47845d8862525a22f144008d6b19f233cc75d8dc5118e07d4587925c9f973af47068c371d963e5454b8da51c6e36546e8906b1ac244a46ad8c83191e30f41ef92c517f22fd45f98de1164a2cac5978d5324022ae49648b7b085a3d945898fcb196a32e475d8c5717664a643129047082d476621685fd176a13c45b78e8303a235e453f87351d963e5471b8d951ba22dec7b28c83156244847d88dfb1a521fb48ec89b91d762ef46bf8ce119c633947998dd70cee404a6ebca7f1ae61cd48028f5b1bae3d4a969cc83156219ec7d887ed1f794b46285920104721d846418ab10b123ec46de8d2914ea37148fd8efd19e634e4262907f1cce45146dd853708c23ce2967c76116e23b2c7ca8a971b4a44a46ad8c83156230f471b8ec322423ec46fd89b319a64b345e28bb5100217f48c452cd96123fd2965ce6f1676354a823cddb070d4b267658f95152e36948358d61225230f471b91e71cfe31446828b7125922dc40a987611d963e5454b8da52252356c6418ab1191e30f471b8ec319723f2c8908fb115ea32fc6fd8ff5212e3aec4d98cd3178a347c5d990bd1002411c20b52c9a3c2335c5d886250a163f7439e851b10564a6483f878519e6421a963cbb919f23a3a962c7211c114b0e67c8da8a5832d8c79e52bf84aa0b2c8a85295892610448a84e698fd21dec7f64e19981630246028b2f166638647344e03801e380c7bf52339766357c6e88db11b66366c8718a7b19b637a49194e699f2e39a47059294a57b2ffc7ee51778fea45da77cc7f51df14aee79189a71ef54ae65d98cfb1b6236cc6cd92b794f631cc6f48f4b19b648ca95acecd23c6487a71ecb371c7a419a959cb3724fe3fec48e528d99164a32958c85b1e914abe7008cff1762189483f92751c5e43d442d9100a55b38747a852ab9a723b2c1f783570b26418470a8a2119a23d22954cb3706fe322c7fd8fb2a54f2dc43f19262a54b189483f4e7d8a0a3bcc73e8b40a4c7333c93190baa54739e464890f4a5431af41f78def21c230dc5c48b8b1ab644a48318df50be944a68948a931b4543868708ddd1c8e37d42fa50639ac24a7c5608abb1c8e30dc6ee8b871c25385e7138e169c7b14fc59a8b311c7a30048315271976a49c294fd29f186e2b1c7238ddd21c94a7e5c08ddf22754a6e5b78319251e1cd47ba5161a53a45845c28b8325354a765bf8b7d253744a461e52998c4a46c294bcdbd1d8a36c468d82e91ec14a565e78dd49cf7142c73d8e4121fd4a266418eb525121cc49469293a3223852712ccf917662e145c1818122523ad461e800f0c4a38bc8d8528d86fe3be47b4d02700f13d0e7ca8ecb07de37bc6f68f4307de37bc6f68f951d9634e47b49061251a079c3989089083614747124f439ebe29e4830851f1ed3081c2de8f68a1cb43946b04f6997064a3c7b483f513461e247a28f430b0a34ca948c51d2189437658a8def21ea2df48c890dd1c2a2aa4917528b885a2ecc75a8a7b1bd2003c81d837b0e62441c6e88f951d963b347cc8e4f251e41849468f5f1a3629e46d8928b23be2ffc28e848d19ba4332947c2070b7a4042946cd391ae63f5c7ca8ecb07de418470e886f1c2a16146f5528b885a0f341a990111cbe13347f14e8b96e22ecc75a8a7b1bd21cc48838dd1166e2ef47668f971f32393c3f1891f219233ac66d8f3320be419c7458d390a3e3d7c8308d1b14f2477c6d8528996e23b2c76689c30fea393c70a87e31be2334c92b525fa4be37c2745cb71166a2cc43f18e8b246a106c7135287a2d630dc6cf8d5ea50b29ec75a5281964a2cac7f74d6b96de13c436c8d6b1d052b2665783791ef546c667c91b09fab293c7ea523996de13c42fe88111eea3e6e6b68f389aa730b429f83df1c12354c7cd8c03180e2ccc71350cf94ba36a46dd906e9c7f14fc71f4ca5964a2cac65251b1a36243b2850d07f23630bec83c526b98ba3a749358a7ea04b37ec8a7c3e5229d49c61288cf91dc530be3128cd716de2ed427885fd1d0629fc00a81d11b06362c6db8cdf1e6606440158bda9fd732e484c88db1d3d36f6657855f1ef546465b88cd3136643228dcc8c70abe460e65a91832125469e79b88111d8146ae8d58f70a22b2dbc18c8c5ca3872dbc7b591ab9d5a33ec0078eb49d2735440138e929ed713c462e5265a4ca003a6e6cbfd0cd2373263ec59b16c63cda90ace3720ab41547f24f8b96822d8c79c527d96ae3d2a8f3cabb1c6e490a54ac12504ea) (ReplayFast.packedGroup 6 0x30345d6851d1c0d4c167fd86f4a607247c40f8f449ce73e5470a8def1ce637b282aca971b4a4b848948d5b15162f1482a92e1152e36948948d5b1c6e45ac61e8dd31f964bdc55c930304f2445c8b58c371a3a2ac46938cfb176632448f08b09260a28845ab8ec1204634fc56692a6a0472c2413c8c6115622a345458d951ba239fc8c38a3f204648940558dfb243e4644734835709161cc47928d491d714c16584911719f6349c13c8b71199e347455893051a7e1f8c85d8c73159a3d2a982cb091766445c8b59305161233ec2b18279199e31845588c8f151a2a2c37a8a3f204648947f480ab1bf632748c8817b0e62434c7a58eb91daa487c69c8d49137a39a47845305a30e39fc6ca8dd0a6074bbc75d530183ea424a720c4611e6e390497fc02b1f4d4bf64b18efea5f738bc7488da90056410a819ceb5001e29ec7178e911b5200ac81952f9976241fa977d2ef161a32fc13c8ab1191e2a2c782875521ae2c8480e4acd842e37ec9128a3f0b86461c5148f04a5eb2ac426b922ea5ef2a5c6d292e12252356c71b91171ba645ac61b8ab125ee339467d8ebb24b237ec0088c8b1f6645ac5468a8b25ea124c56652f7952e36949709129187a356c71b8dd31f964b9c75d92ef25e949665b88ccf136649646c952f5961a32fc5588c8f15164bd465f8ab1191e2a2c37a8a3f21a62c8476a52f59e0a3d9c53a858d25d24bcc8498c9923d747ac7da52f395d2490a974c1490626434c58052e7a22e059c9768d2d22d630dc97392e91562322c9788a3f1f66445c8b58c61151a2a2c64891e116124bcc4b1921ea5e72b7456652e996e24ba2978cab10022322c7f452ef892639fc6ca8dd0a5db207c95352eb8926424a974cdfb18f6498a973ccfb16e2158c0088ab91bf631ec0b39262a5c338dc76e5055951638dc82a8c4d178a38dc9708d951ba14b965588c8f15160b3c7fa875521ae4072971c56318fd4b8671b92db152e36946269129187a45ac6e98e7f1eca47842c4862517624b8466b8b711a0a30dc6418ab1147e018c7f4904f1a52158c0088dbd157237ec6e2850b1366334c679907f0e7a3f5c6b98f331fc6344c7ad52e19622460a96fc73d1b063ccc7d75183976218942c48c831c6e2ac46479187227e3d9c7fa8ab90b1a345c5748ae31f6a31fc8c1862d1d7636f47bd92991b8a32541c38271203a376c96ecaf104b93d6e7a98f5b0c22387296dd2431b2f2c2465c8c83156216246cb8589161232e46418a890dea1d540318ff32032413c96d90969b2f3d9c9668ae318fe18b47bd52db9b7a4232626ce371db94b5e1678fe8973b14145da8065085a33fc82986251b162e741c38ddb2022307c30551198ec22acc7de88951e09461e556827915b93f2e75e8e0d186e3b2c7ca8da5152e3f2c8c38e371d8636546e8906b1ac244a46ad8c3d191e2ac46a9911916f614147b28b13190e4b5c5e28b6f0eee12b45da905300ca3dc462b91ab0e6a3aec6ed9011160e32cc60f9253013231345788b231f8d4b5e75e8e0d186e3b2c7ca8dd116f63d9454b8c3d25ae356a88ccebd1c1a30dc7658f95152e369471b8d951ba241ac6b09129187a3b0c7e591e718a22dc488c91e125b63af47068c371d963e548c38e37223247846ca8dd120d6479c6288e7f1aa6285c3b08a971b4a35848948d5b156230f47e58bb10c4a32446cb8ebb070e124c5868ddb228a399c13a88971382349437b90931956371296dd0531789451608a84c51dfd446675e8e0d186e3b2c7ca91871c6e36546e8906b23ce31445b88fcb199e354c1588a971b4a35848948d5b1562323c61e8ec3223236546e88e7f1aa61d8475e8e0d186e3b2c7ca8a971b4a41ac6b091291ab62ac4584818515b944665e2877725963aec65f8b07176a20048c48d3b136637ec0088c8b1c4631345918cc722323f1c86b81b6a597333c5dd92d925a938fe67a8e3ea5ab33ec74752d996e2003c3988ead2192180c62e51879aa63f2c75e8e0d186e3b2c7ca8da5152e38dc7618d951ba241ac6b091291ab630f48c38b7b1eca4b5c5e28b6f25b23af47068c371d963e5471b8d95176a1ddc5b7842d1ee207446bc8ef31d763b1c6e88b7b1eca321c5898c8f1aa64b549298b072596451466891211bf5451669c8a7f0eee2dbc6438b131562323c6a982b121e2337c6708ce51a06451455882cf1f6145167e38af11fba1b740288bff1bae47246fd8cc50f76004472a52d9a0a6315a8c3cebd1c1a30dc7658f951c6e365454b8da51ba241ac6b091291ab62ac47618d53142e1d8473f918716062ed45d98bb1178a3aec8f08493196647628c3cebd1c1a30dc7658f951c6e36546e8906b23ce31445b88fcb199e341473f8a971b4a35848948d5b1562323c61e8ec31aa61d848c38b71199e3af47068c371d963e5454b8da5225230f46ad8d5325b22dc46678ab11aa61d8475e8e0d186e2c248908add1bf634c413c811513662ae463d914502ce0af479c8f5908c14b665e28777100246244d991211bf5461e8f08cd70c4a32446cb8ebb0e7a360c65f8f331fc62ffc2068fa5230e2bc45e28b0d1f8e163456e52d7990e2ac475e8e0d186e3b2c7ca91211f62462c3f68ab918f63ef40b384111cfa3aea8eccf6715d2424a965cde107bd4b5671b8cad1966371475d861d1cb93c863bb8ccf21724324756817b1eee))) (q (q (ReplayFast.packedGroup 6 0x1ddc7b881d12096005470d8c731aea302c60284f11e161ad46dc8b411f4e2d8c3188f36a63b415454593071f2a3b2c35e83ef1bde37d42fa9063171230dc6af8e191c8e20045da8b8118a237747098c0517922f1c5b7912b263a3b2c61b86bd07de37bc6fa8e19250e03fc57380ff0bea302c7658ecd1f2e417c8338c05260617f45b780ff1906357c6e892651b624c446de53039d2a32d4587930295cf2b9c55c531da56a0c647ba81d11aea412c2768f451f0a34e44c18e2b190649c47008cb926223a7a70ccecd166e386461b524b8eee207c0708f4524964aa298dcced2189406e7fd8fb2a3ef2ed48fb9303160e380467f8d8aa6074c0c80d8e2695cf320c2b18ab11f66270c2198e6515cd4c6670b8f991c9e20045da8b6f0bfa3a0c39a8a7f171732d46418f9720be2cdc9888f231ef634e404d8d1b1c7a3f546dc90fe97131af41f78def253a43d461b8b8917164c5e8948c3ca62b38c495553139d064bfe00a8d751b0636dc0c892fea5c7320c55892e29c8334e452b8e4110224182988cffb08792b9e6418c7f0c5a0b847628ae71e49385e59b8b3516623e5c5ea8c031c2d2c5e6418ab11a6213c46f685631386409c0558b16a61f18b4791530d97fa3752983d055152e36949709129187a4c1c3bb8b6f1c6e374c88b8ccf176a20048c48f71081a1cd400a8ddb200231cc71f8e69210e404c7c6cbf917ea0262734cddb19f636845b0901325032fe45fa8416a60f4854641905516de2a5c6d292e1225230f471b916b1ba6323c5468a8b15123f2c5da930710022ed488b8b6f22d6318493891e11b2a374473f928117a22f5488e528198c24a0465c8c831562158c63f862d1d3e270c734921ea5032ae458591a6a60f3aec65f8cb5260e2c9c5959281194a275c0a788471f763e346e2908d261247841288cf31dc54c1e82a8a971b4a4b848948c3d1c6e20045da91171a0a2dbc6e9930723c209448d98ee31ee2338c39a9189081a404a985c801176a2dbc66b82510c4a097428d8ddb1fba1cd44a08e82a61332d45839096a60f2c1c80f4e6996de0c643f18f7514fe07448648d7919c63bd428e8fe2a03f445c641916b156236546e88e7f234e2ae42b18ffb1f6546ce5fa8bf919ae1894799851b082d4c0e65f8ab1191e2a2c981501b997e2ac46478a8b186a19cc1ad901b25d21a342c691b2a6072c8c2cb92e9213948961ad85971c4d454e6678ad30fc6454a819ccf92065390e4008e82a55320047b94c5b831233cc85051a78bfa32e45b68c83186e13c47b58a7f002a464470d8dfb25e2053c3d190991d3e350469c886f234d49965dd880124ca366a82ad05518b6415455f86bd07de37bc6fa85f525523e547659063178a390c6438c8f15662afc58992250ac6415c7da90c716422c4480e522595823e547658c3718162e2c5c48abb0d7a0fbc6f78df50bea418c8948c3d1c8e37745e58bc9178e4a1c73f8c8715662b3c6f68167244a4a543bd8e95256a33ec5d99233103e247c981901f0bba13b40a78e0f25f6379c5888e0115a632b45b190991a823cda912cb112421390e2fa8e4720c6377455f8bc5159e44ac33d8b1124214aa68f3905498b7479c7ca92a11d95407e978901f1c2a49a693484bca03f4bc47f48e151a5224346f24ef9a0ae018a774c1251dd12b4e0b3881f1681498e5b08b5d04b948466438ab324223c1451f8fe90fda3b7a908cc871566076c53a9210a0ab41547ca8ecb254241547ca8ecb250e1af41f78def151637d42fa9063178a498c5698ac7220e43d47cc8e471a0a4a746ee8e131df23f946678b71203e37bc87a8b710bea391c8838ac71bba384c7f28ccf1a0a2cdc5698167260a380466b86251762314c39e92df081a432280fcded203e09e45b88ccf16fa34147658ecd1f322cdc59a8b3115623e5c5848b051baa3c145e88cd920be419c713840d1a22432485e8f5921761cc425e8c5b1d2a143c9548e4f1c86385280fce0119ae24ec3128bb118a61cf496f840d2191498e82a8f951d961af41f78def1bea17d461b8b8118a2391c6ee8e131f2a3b2c61b86bd07de37bc6fa85f520c62a2c5e292631f2a3b2c7668e19203e1d52931cab1030a2c4456e4e43842e443a62dccfb1766366c62d8e42a5231d54590901ca60b059c5b88ccf1d963b3458293052522059c5b88cfb175a498a948ce95252234c44b181151c9e392440f87e3024a43241848f390cd23752948cb09260a3b2c7668ab11e0a2eb42878e151c9e496467292ec975b2ac4645901f1f692c1680f8754a0474a3470a52639c2a243493153059d963b340088e151baa345492c4ef99f2a3b2c76686bd07de37bc6fa85f51c8e3e648838b3716362c545638ad315624a1c6418b711df22dc46418a8b1f2a3b2c35e83ef1bde37d42fa9063253a34149438ecd260a408c6418ab11d963b345848d3f127e393c5828601175a3a52582cc831ff63eca811ce01159a2ec466b8c8325321cf41c38f3320262c4469f893f2046393a77ccded04f2158c7f4905718fe28fc51786630a263be457c8b051c2a34fc6ea8cd31366180449f8bd11a2a3d6485f8e951c9e4a448094acd9d2a18045868d3f95622a247b38f05022a29d48528ff71f65408e5db8cf91806147497d800f1de92eb67658ecd1a52004470a8dd519a60f9407c8bd11a2a3d4c25e811f1eb2) (ReplayFast.packedGroup 6 0x4b028d9cded2316461c64392c89bd746440bd816724b2339473a4acd95164c1c35e83ef1bde37d42fa906317124a1c71b8fc31f962b345b78deb177209448d98b811816391c6ee912b100218949008f7125fe37b28d9ca8b20c62e246f5825117722dbc35e83ef1bde30dc87a90fd1a0a48046f688010c4a13c47b591b324d61cd420690129bd72dbc545906317122ac411c86bd07de37bc6f58b6f1f2a37bc87a90fd240237b45da85fd1ed644849498a7e9bd730dc5c08bc717962f346058d5f1c8e3774700912b176a200465c8c83240244847d88ded1a5217f42788f6b0e6a29fc6c08d73103637ac5fe8d3921fe3d7c68d8fd4a62713c49894acd951617d48318b89250e3b3455882390ec21af41f78def178a469461b8b811abe37447238ddd2256320c90092d31bda3ec49648ff50b124b346de8b0d1c0236c474a850b21d146967ca85f50ec237bc563910721ea43f47238c83240246946f68e1523221cf41848e191c02142c5d8862521da2b3270ccc83057a054c3b08b09197234fc84c893f1a82487c48f83e516b5374e52e89731fc14b266288ddf1c2549a66968f951c2a49a473952cf962a2c6469c890d1dee3852983ca8b1f860ac47658f95152e36948f38c4d1c6e44a488b8c3d260e2dc49679215199e4b247658f9523ce38dc9679215189a36546e88e7f152e36948948c3d1ba62ac47e187611f96386488b916b19f632448f08b0925ce461c55c4e199d7632fc586849325ca3862964cbc50eee2ed440091891a7626cc6fd80111916388a967cecb1f2a38dc9838d951ba22cac592916b1f86480455c92cf17f22fd45f992c8a60f3b2c7ca91e71c6e2a5c6d28c4d225230f488b8dd3260e4854667905516da1ddc5da88011ee2462439a80151d5a10346ed900118e638fc7df8ccf1cd13efe8438f8d1f5541567658f9523ce38dc88b9307242a333c6828a971b4a31348948c3d1ba62a2c7e18fcb178a2dc482a911722d63b2c7ca8dd3151a2a2c3b08cfb1922478458492e71572461c58e8fb8a0ab3aec82a91e119ae2ec43128e4d24f71cf493d92dea0ab2ac45868a170ec241542498e7f1b2a3742981c2791e09386650b87611ece3ec49798c99212541566598f6725e6424a983cecb1f2a479c71b916b152e36946269129187a445c5458fc324022ae49838bc516da17f42788bb510023a0c53f9191224237ea76fccb5190608e458391431a724a0a983cc831d963e5454b8da523ce31348948c3d1c6e445c5588761234a37ec7d892db14ea46448f0873d17624a6475d8601161a3c127e1cfc30d7a0fbc6f78a8b1bea17d49838edf20aa38647658f9523cd415682a8b6f26061ddc9838abb1cfe37445608c611f2e1af41f78def1bea17d46438ab123ce391c6ca8f951d962ed44009053186e3dc47008bc7179230146058d7520be13b48338fbf0eee2dbc5da88011ee200546398ac11d9630dc5e48bc70d7a0fbc6f78df50bea2ac467d9233195a3b4c9258c59157238543dd922e9da72ed43bb8b6f10023dc40e88d791d7235245608ecb186e4ad46dc8ab908663b4a7dfce951f7e391c6ee8abb1cfe2b3c4fa92bf244a3f047374fbfa56a0c649258f451572085c70a87bb245d3b7e8f38f951d96418c5c44fc3a5423b2c7ca8a971b4a4b8471cd1291ab539be6908cb323a14c0e9838ac118c21af41f78def1bea17d45678abb1cfe321c5899055260630dc8f38e47178e2f245e68c05181637747378de12256382c5b78bb5100238e435e83ef1bde37d42fa8e4710022ed45b78ac1186e302c6438b131562323c545809113ea3f0c76f8fbf21b64b8c2538ded0bfa13c47418d751642188c7328b011e122c2c7208e009c734ad418c8f7503a235d482584ed1c723d144c18e2b10020c645da8b6f1eea29fc6c08ab1191e2a2c9388e0116422c2c986881b1a5247aa981d3071d963e548f3531d990e2c4c5588c8f1516158c64b9057137a431c7e450e7976a09443128cf921cd4c1e35e83ef1bde37d42fa8a8b20aa4c1c7ca8ecb1d9a418c7cb9287171238645b7931d158e2cc459a90f51c2e391c82f8ddd20ce384c5da88011c4e10349818b3516623e547658ecd1c2e3e5c82f90671c4e10345ff8801176a34148838b6f1562323c6418b1706323dd453f80151aea46448648d831c2a338c6758ced0022362c7ee90c51c022bc428e8e9520ae32fc5838b211f912c5e6418b3516623e547658ecd1c2e3e5c82f90671c4e3e646f78e4f162e320c4008bb5220e2dbc7ca8ab11bde49c47009319081a2dbc2fe8f6b231207446718cd31af23bd470a8d490c1a4bc471e89bb16422c2c3119236a63337b42b18433204e1d0c8844b179d2a32d40b58b17263237b497189c3261d4c0e7f28777199e462298ed055260e3e547658b6f15161af41f78def1bea17d48318b89186e2f1c5e48d5f1c8e2ed4400931d0eee414c7b88e011aea13b4981924b06323d147c28ab9042e352470a92f113762b9a981d05515164c1c7ca8ecb0d7a0fbc6f78df50bea418c5c48c371abe3864723880116de2ed498e87771ee207446bc80151b06414c7008b8118a237747098c0b1d9a3e5c82f9067180a4a1c95a93031bba4afc8fb53039d2a33ec75c92331a9232b46dc8ab908663b4a573cb210f2e464a769cb21161610fc8c98ed3213136e64008b6f176a)) (q (ReplayFast.packedGroup 6 0x2cdc5608f951d963b345588ad107de37bc6908b052106442c6978c8d191638548528b35166e3b2c7668bad243d2cd66f6921f042e2cd423c8ed69663104c7a94b358b0a2cdc59a8b311f2e3e6470b8dd520be419c5e78bfd221e345403f8e2711e6047c703903f20ea09847bc50a592c6143c7824d2f966e2c147ca8ecb1d9a2b446f78d3f0a1e487c5d68f691bd92eb6282816715a6216c0bd8e0f1fae35cc8a78e1500222eb2841cc830c0234fa803cb85170644a461e86bd07de37bc6fa85f5170e3e547658c371c8e377459b8b1515822c645588a8915a2401c5c28b83225230f435e83ef1bde37d42fa8b871f2a3b2c61b8e47220e2ac4641901b1c02420c5458e24a10737b42b190270e863b5a803d10b0a0a33ec7798e8114f60dec5828c73200e39f46f682791df63da46468c8b1e9638540ba8217210634bc85290211f993da62b18ab1204e3f3273ecef314f631cc67d85051562059c9228e7d1b42385469c8c8d00223da280dcc83170e3e547658c37166e3b345588ad10d7a0fbc6f78b05262234fc49f921f203632e46418181085a2e1c7ca8ecb186e3b3435e83ef1bde37d42fa8ad11a5a4a2c8908e151c320f942c28309104a3f5c6b9928f1c59406e6f6856320354a2e48f8d2d1766060421691071ba22cdc59a8b31170e4a2c67e8cf11e8636c298ecffb06692e266458f699ed23bda5d3cfc317062e1471b8c4d225230f45d38b89263a36548738b0b18ad4c765878eba97132e9c7e18c4d1c6e2ed45b78b891b2a37448358b85170644a461e92871d9645ac5688fcb263a2e9c7e18c4d1c6e2ed45b78b891b2a37448358b85170644a461e84ad22d64a1c7e585fd09e23a0c39a801503a2376c6c18bdb170a2e0c8948c3d095a2ed42fe8b6f09e23a0c0e88d79002a386c53f8d730e6a4014643916b18c24a1c5588b87030249947798d7f1b8a3f946539239243e40948a7929b18fe37ec760862d10de2f1a5edcebb17b612b45da85fd16de13c474180151c3631cc53f8d730e6a34b46308ab115a232cc7e285051d8e31ec5698fd518da09546bb84eb18753f168028c8718c22ac47f2915b1f82487c812914f20ae37ec3dd8fc497b7315c3128db7250206440158bdaa63b38a498e8bb516de12b40c090e718ae3fcc6af531d9d76301462b905322b64c72602cb6f095a31845588bc9243e30147638217245d30166598ab10ac6321c82b882f15a23f948ad8ff31a4a424a6afcd5f1fc93fce5588563190e3ed480c8c7f0c5a3ecc7f99057095a31845448b8719723014848921f211a4a6c76083ad178d3f066598c8715622a244fa8c051f8241348278ed11ef64aec98489b1156d2f1e53c8f5ea473321c5588c050122413c82b8f23257634a469c92391d813f067e09092a45f37ec3dd922e97932ac412a89f5192d2f2e6708ceb21e1439e0c090e69c9f38747aa4c05812227d47e24b899f8638dc5bd8f651b2a37426afc777235540962b18011204a2ae25d3cfc3189a38dc5c28b83225230f45d38fcb1abe36545c48bcd16122c346028c5697133f0c71b8d5f1b2a37445d38b7b17122c449084bcd9c6e321c58992871d962ac46478a8b24221dec2088ebb179a3bcc53d8c7306f61414216916b18c2059c5698fd520ba393a5e6ce290ac6415c8638b211f91301673c8eba9abf3f0c71b8b7b1eca36546e850f59b3e41aa8d9cc831f612b3667c8bb71d6a497c0078b611c5e43b25c4d06b1eca19ec7f24fc39f864b869508ecb1f2a2a5c6d28d5b25c244a2981cab12605470e5dd91c2a0672edc81953079a8231da7e1c6bd07de37bc6fa85f515163f0c7e59307250e418c71b8b891f2a2b348d98bc50eee2dbc87a8d5f1c8e2ed440090531ee2380439a8a7f002a35ec6b98c73180a2b3454593070d7a0fbc6f78df50bea418c5c491b3178a1ddc7e192871c6e43d46af8e4710022dbc5da8f7103a235e453f8d730e6a35ec8298e011bba37445e68bcb17922f1c5c08d2d24964b047398db91d723a545838cb31f164afc95a4f8b942e48348498f8b259130166f686bd01ca17d48318a8b178a2f1c5e5856307de2ac48c58c8b1c2a30146468bcd17922e243bb92871efe33ec93d8e949eff3b341f78da11e6a31645108b631a72487c8308f7f0866474c7244c0587de34c437f84131c92379469c81751e1e091c830527b82a62c1c659843f21313e2e8048ddb1a4a07d46d886d306a63f546e489c0a1eb2dbc545906317121ddc7ca8ab105621af41f78def186e2c6458a90f5199e2ed44008f71231200543018331136631cc70d8e150022322c77b918b1a723e2c6f651b3959a4c1c9438e371f2a2a2c35e83ef1bde37d42fa906317122ac47e18761236624ec67f927b170230143128bb118a636ec6c18e2f13ee29ec42d8c0b1f861af41f78def1bea17d498392871c6e2b348d98a8b20c62e2493d893b17962f1c67f912124d1302e6f6918b224232346438e151e6a4b2409f8217230e2c3474a8f0b1de94b0609282750a6e3dfa93dc93b19ae1af41f78def186e43d46828ccf16e218945d8927b18a546ce545906317122ac40a987610d7a0fbc6f791b31f2a11e41f78def21ea448470a8deb1dae37b28d9cc3717022f1c5e58d5f1c8e3804584912123663e5470a8d2d02ce0af44868e7324d223cc25e8ca71c1e379c84c8b411a82) (q (ReplayFast.packedGroup 6 0x2ac433d921116124bd467c8fc31c52325c4fa921f099a2b325e6d0f51cf24bd45848bcca03f3b2c7ca92e116f63d948cf8dd0a4bf2f145b790e725ea4b447b887770bfa43d47148c830ac63fa40a78d56a5a32ecc032842d0e6a07446ed8d7918ca306460b92d120212b365668b5724bd3be62089210a5eb365462b50f5a1ea3f926e6cb6d20a53bb66cd8cf11dd9490e0fa9242a3c331cc71f52db96da1ddc8c452e1a5c22f2c7658f9523ce38dc88b8c4d15164b6c5e28b6d152e36948948c3d180e3f2c8f08ecb1f2a4b846268a8b25b62f1471b8bb5152e36948948c3d1002479c88b8b6d22d631847e58dcd1c524bd49708ecb1b9a38a42b18bcb1f2a313454592db178a38dc5da8a971b4a44a461e91e7222e2ac45468c691812320c9718fe920ae18b436b89d7029e3be45838cb9190645ac5468a8b203e425c7dd8b2716564c1c8464ef999723b2c7ca8e3722d63aec77c8dfb0fea3a7c7dd52f5a42a1ddc66791890fc626cc6fd92f5243d47868f092ef1d962db47ca8a971b4a31348948c3d1c6e20045da82510c4a4c4c71492711d7645ac6308c8325c618b47718f7119c629fc86491910fc637ec3fa902722854bbe8299214a04f05ac90f527196da49c277cc52d176a20045b68cd3136646448c4851b0e622d644e08c1721114c1e2af8dbd234f2b7c7674dcd97963b2c7ca92e1189a2a2c96d8bc51c6e2ed454b8da5225230f440091e7222e2db460385fd09e23a0c53f801503a235d46398e1b1b9a2f2c7658f9525c2313454592db178a38dc5da8a971b4a44a461e91e7222e45ac6048cb9234e2ed42fe880116da13c474181d11af2005470d87351bb629fc2968e8f232242246718dfb182e432497889c10662053c68f8b65260e42aa8d3cebb160e36546e891a71cfd373690a8ccf259643246f58ebb066237ec5838cb325e2053c84c8d4118ee2d8c1788da11f4e33946e652dba5c22f2c7658f9523ce38dc96d92151df238a481392ef1d75409e88b8ccf16e2158c5588bb325aa1cc48c890c91bf634ec645902700f2388c7b452dba5c23b2c77c8e290ac63e5454b8da5179631348948c3d1c6e2ac45468a8b23ce320c9718fe9147e4b6c8f092230c4a18b413c916b0a5a2ecc67c8fb922d630242c48dbd1dfa371468b84c515c6399c7628897075a27047608853016a23e46f48f60a4473aec586860124453be67658f9523ce3be497b92149df33b2c7ca8e371df236546e84ef99cfe4b846418ecb1f2a2a5c6d28bcb189a44a461e8e3722d62ac46cb91e11df22ec431285890a5a4a6467c8fc3070e360c68b8b5d04ea39dc53d8e672116305408a8f611dfa3714031904f1b793be675d8cbf161a4b9477c91829f872ec4312852d253233e41c38d831bb629ec4e08c1721152f2e5e58fc31f2a4a847654fc39f862e0c5c28bcb1ab644a471b8edc974f2ac4813874322112f2e5e58fc30d7a0fbc6f78df50bea2e9c7ca8ecb20c62a2c58d8bc5170e30dc7238b85170644a461e9107250e2c2c70090e7161e3a525e5cfc30d7a0fbc6f78df50bea2e9c7ca8ecb20c62a2c58d8bc516de2ed45c28b83225230f42168b87186e391c6ee910715823b347cb928715622b447e58bcb1f861af41f78def1bea17d45d38f951d96418c5458b1b178a2dbc5da8b85170644a461e842d170e30dc7238ddd162a2b0458c8ab115a22e247e186bd07de37bc6fa85f5174e3e54765906315162c6c5e28b85170644a461e842d176a17f45b784f11d06005470d873514fe2e1c61b8e47220e4a1c7668fcb1f6a30bc64181d11af21cd46ed8bb5085a2cdc5588b87030235fc7c68ce319ca3b7c0e88d29002238546eb867718193b7e7fd8fb2985f3a54617816b15623b7c70b8b8a985f30bc7004fb5990610b45da85fd16de13c474180151c3629fc6b98735200a1af41f78def1bea2e1c7ca8ecb186e4a1c7668ab1191e2a2c7da8c83085a2ed42fe8b6f09e23a0c0e88d79002a386c53f8d730e6a401435e83ef1bde37d42fa8b871f2a3b2c61b8b371d9a35fc6539311243e453c90e928a9f6b3a5465f921f229e385400890571f6a431c57f901c9713442c7638d39121a38540088b88979737b45e585631562320c81387431dad2f2e88585050eee3b1c5e590531ee234e47008a7f002a07449468c731af238547798cd1027e085c74a8da119be3ccc82f921f08664434959899d1c7948768908e1497172ac476f8b8a9cbb060472e8cfb24392c6e7e186bd07de37bc6fa85f5170e2e9c7ca8ecb186e391c6ee8b851706418c8948c3d220e2c6c58a8ac1250e2ac45458ad1200e2be45848b0d1c023a54951910b190638946ea8deca00f3f0c5c38ba71f2a3b2c61b91070d7a0fbc6f78df50bea391c7e58b851706418c8948c3d1bba4a1c8038e95166a38045608ad12106442c282900d1f862e1c5d38f951d9630dc7668fcb0d7a0fbc6f78df50bea418c8838e47170a2e0c8948c3d1bba4a1c8038e95166a38045d88625085a2b445609083221639341c38e2f10b6141449d8cff197e2ac46478a8b1faa39ac63690a50dea434c948500d9bda403464691489bab09e42b190270e86144a806c56304f210b4282862512762ec47268387201a34ac558902707d63c3c69c9274a5af34448395083997e2ac46478a8b1906420c37a8755147e434c96b901c966b) (ReplayFast.packedGroup 6 0x3af472d87971571396e8f18ecb1f2a08242fa91f11bba41b46a983891c1a3af49058b4f172237445ec8e0918862f045df8bb719f234c48b5913b220606046b48eb51b12003c33d8e2f1c1e3f9c8d88a25248a09ec72d8f39233636c46a088dd1a7228d46148ec1198a32c43da8f18a2d72edc67c8bbd16f63a3436c8b6d18ba07446bc8e8f1dea3b9475a5185976e33e486487311d1d353e8c791611f954b169628e0b1a9e3782705c3df1c162f5476691851f9641747314e0b9d9a46147e58e0b1cc531865338e859dc23a12766cecd1d963e546309105a20a45aa548ca91151a29045499076a2232a5c6d28e38a4af495c6f84ac799b22ff482050f3957e2b1487990e4a59336546fa8e949e6f3cf44968f369d873b0c76e8e7f0b122f128b0cdc720b64a7e5e78e3a959733447ef4ab39566321c8c54ac1899a3d3a8eecb2323b94a1e6b390789d5f3abc12e4c6983f224bc78a4c0996de0c647ba4f6d9c463db2974ccad25d1411e823825ca5d3221c84b5119961a2ac46438411223147a650b8761161a32fc55892e523d24766586849323b12c165868cbf1562323c5458cb3160a2b747b3858d15d24ba48495119a2323ec25e5ce2f10b639d27e5c6bd07de37bc7e58bcb181231a47669287186e2b0456591071bea38dc2fa8f95253e391c6ee916125922b1c5e284ad16de01945da91110d7a0fbc6f78bcb181231a461b90e119064a1c71b8ab120ae1af41f78def179630246348c3721c22b046fa85f5253e2b2c5638bc516de391c8838ddd22c24b2425692871c6e3e5459b8ecd180e3f2c2fe84f121064b8439a8a7f002a4b4470090051ae6386c74a931d1c2a453c90f816b1715415e6f6856320ae28bc76b5111a22214143bb8b9d1d8e46ac7b88e011a723a5439a8ddb202213344f48c1f1c92270468f8b072282487c80c85ab0d1a44325c5cb8b243d2c5668a8f52a1072dbc2788f76958f2f2c9648c0918d230dc35e83ef1bde43846fa85f51c8e2b2c560929f1bba45849438e37158e3b347e5908317964b246048c69186e1af41f78def21c237d42fa8e47220e01945658ac1253e37748b0842d250e38dc7ca8b37162a2c645d98f971c02406c888850525123a0473e800f183e37b481d89c116b23da46468e5ca1073a54586908322222c3465f8f951562323c59b8def160a34bc8528c8b153638548848505085a2cdc0b3890d175a2d044aa8fd518d944266f682792211406e5e58c0918d230dc35e83ef1bde43846fa85f51c8e4b245658ac1253e37748b092871c6e3f2c584901aa0bf06247264f97a5922f2c6048c69186e2b2c35e83ef1bde43845608df50bea4a7c7238ddd22c24a1c71b8f951562301c7668f9720be217c8198cf9176e37b47478279001e1cc453d8e2f18e636a46a08dd323464444282893b1b422d046688d392045468e2b18ab11906468c7f48e3d068a1064788510995962c84884833507ba434c80e52e19772200431292ff1ee14b2663486bd07de37bc5e58c09186e43846fa85f5158e2b049648acb253e391c6ee9161250e38dc7ca8ab1166e4b844008bb521fa4b845e58c0918d230dc35e83ef1bde43846fa92871c6e320c6048c370bea391c5da8acb15824a7c6ee916110022b1c9648b6d1f2a2cdc35e83ef1bde4c7470a8cd3136646448c48a7f0bfa3dd46f68d310ac62e9a87ed0fd199e4b6c4d98e150022322c7fd8fb2a63b320c55880111ff63eca970cc690d7a0fbc6f78bcb181230dc8708df50bea2b1c56092c915964a7c7238ddd22c24a1c71b8f95178a4b8487e931d0bea391c8838ab1166e37bc0b38deb1c2a0044645912118fe3e643319305259e4aba98ecded166e4c7476b528997664b5298ad3151c994b866348bcb0d7a0fbc6f78c09186e43845608df50bea4a7c5658bc5158e4a1c9708bcb181231a461b86bd07de37bc8708df50bea391c8838ac1253e2b2c5e28ac7259237748b092871c6e3e545588fcb0a5a2ecc94485f51c8e2ecc2968b71190634746ee8f95166e2b1c5608ecd07de37bc5848b0519724c4469f893f234a487c20d87e321121cc486e90c91bda338c74552899c0233e4944852d180e40ca944cded23463e6494452e19d2a2c348414c69979631a47658f95152e36949708ad11f262f2c7658f95189a38dc5458ef9178a2ed45b7925f1d7632fc9708065152e36948948c3d085a45ac5588c8f15a231a46048e6717963b2c7ca8c4d1c6e2a2c77c8bc5176a2dbc92f8ebb25c2019454b8da5225230f4216916b18c22a345688c0718123f2c6418cb5262632d46418d1d176a2dbc216916b15622b445bd8b071b2a37448358f6522b630147e08ab90bfa13c4741873514fe00548028d731c364b8c812929b1fd23b043d192baa5c7487c6305313a5ea094431293131c524b8c3168fb913722f2495d8ec12536487a733d0f50a0a1ddc5ce8ec71ee24bd439a8b071bb6404469e86ab13d2307c7608e67013227045788d1f228224740a78ff71ff24bc476a90a318f616340d18ed89f27356c8948e3714823b0c7c98abd18923e3a77ccecb1f2a497c75d8b0d25c22dec77c8f65233e374292fcbcb1d963e546268e3717662a5c6d29129187a4b842168ab11516497c5e58ecb1f2a313471b92e1152e36948948c3d1f96407c5e68bb300ca3e5454b8da5225230f4216916b18c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b868ac87ea9edf28945ce4c6f96f62db4746502f9e06340463883ef1bde0c1426d8e891bda2ee41048e8f1d2931b65eb8bd323393a6e7818e5d23e62ee45b7925b10923a6a781cf0318da40bc7468b911ba22f6475e8d53258a38240a98c6f1ede482c7708c6323c647d46c48ecb1bba2c247ca8d2f1cba3a241048eef19f617d484c8cbb195a36c430e8ef1165e2ccc6a790f7103e1b8c9394ef18c3a33ec61491cf0d6a49ce9398a7b21092d1e0c2858aa4e733d493951ef97b213b47a68f47099a12347d64c6f98de3acc6ee4c6f9a8240bc5eb8d2f1cba3a2471d8c6d205e3a345e08bbf17a6373c6378c631dde247c40f91ee98db40bc7468b7b188631b49058ee11b122d1c6ee913b1de2354c21f8b0904f22ab43b081531d32368a5a3cc6d168d3a6677d8a9f21513a267468b7b169e310c836913b1f223a247f34e5d9d1a2dec5a78c4320da44ec7c884111b11368e5a78ad52316368a7b7cbd717a638ec6e75193860a3d3c5cb8b40958313b467d8bd9123e207c6c78ac09b472af455f822aa3df47bc77952739bd231cc9394d2f9d1a2dec5a78c4320da44ec7c88d2ea4e7210c9394d2f8ef63622560cac11f5949ce7a58cdb24e6311a817d02f17ae2f4c71d8dcea05f40bc5a78bd717a63b846978c992332354c8f180e5114e3b2c7ca82090bea391c6ee83190dfe13c48918c631b462b9c8c58bad18d238ec43f8c6e9a5f40bc6978ee1087e464c7814d2f89e2318a8c9cd5302a64b428f9cc4320da47cc7f34b47a3e23bc2817d02f1e06354c5a38ee115de464c6598cbf169e34bc6218f6f22762b54929910323e641b47f38f6916de39745e08bd717b22efc5e98e091d3235046d180bd18ee30a471d84611a0631bc6f38e6b172634d274cd193168e3b845838cb321313dbe62191f320da3f9c7b48ee1160e32cc7b78bd717a6368c62f8e989edf4264817c1531aa6466274cce3b18dd34be5a38d2f1bb92d1e5eb8bd31c76373a73ecb0f1aa6285c8ac9095114e35545a38e7c96a32d4c5a881d118ba3dcc5b686911f41464e8c991b71dc1465662e8f7316da46528c9cbb5232639745e08bd7177e2f4c5b78f6b1d32005470d902f18ee13847b751939b4646645858d5302a6426465c88a718862c8475991b71bba318c777906d0f2e464c5dd8fe71a9244228cac691220544268848a9b232939765da8e5c9b472f5c5e98da317ae2f4c21f919d1dc1368e8ce8c629cbb39747708bd717a638ec6e74f69969e3da46214e5d9cba2f5c5e9919c98db2f5c5e9919c975b2eb4636822aa4e7347c8544e5d9cba49cc6d18c3f065a318c6168c6701ca30dc7658f95041217d47238ddd214a44245838eef08662dbc8d68eb922061cc48c8843f2072466a852cc3f18ce30dc7658f95041217d47238ddd185a0cb46318b4f188635848ca8b1315762b547098c3f185a054c1968c6315de2f648528eef19662c1c936925324fe48b49264da397b238247784c41987e31046d18e57198230b296fcc3f25bd3b3661f924ca2eb30fc8cd4df9987e1af46fc917520b530ae61f8c2a98df31bc7664b8d987e2e327cfcc3f1f3d403e61f900ea0cb3a148324c0d987e30327d5cc3f1f553ebe61f8fae9f5b30fc7d65013987e404a7f1cc3f1fc53e8661f8fa09d8330fc7604fdb987e3f6a630cc3f188141a663090689c17378470551a3987e30da638cc3f18e1374e61f852e98db310c55e8ac321c92eb66218abf158a4392884cc3f1bba03940a98c43087e42646598eef1d721cc454d913b086640e48c8919aa3172ac48c54a9b9bba310c6b08abb214a384a8cacddd188644ec766815317ae2f4c585843f213232cc71d8eef232a31ba8daccb3160e4262852cb6f235949ce7788e5d065a49cc6a988a71a922b9c8db8c62a4e748847704f6984aa0b2c87250b7997642da8ddd1cf2375397672e8bbb1ed246dc9398ddd23e23c0a939d1b71dc239746218bd920da3f9c65c9273214a38343718d4ea14b38247814f69969a3da477a800f206e332c8528ecd001e383c5c88c4317ae2f645e9815323323acc71d8e091bba38048368b0b1fce32e49398e0d213231bc6a084db236942966a98f029cbb310c5eb8bd31cba3f9c8368ddd233a34be8f88f029cbb2f5c5e98f031c76373c77791f323e23772907d273241d46ee8dd8e0c9ed333f46538b9117b23acc7008e0d1c123c0a73ecb210fd538363908c2d02a642dc614911d965e2ccc87b5273969e310c04880ff21c947ce5a78c431bc726e446390e49dc33b846218d61172238046f191f324e6440a61fcecd187e2f5c5e98e0d2239406e5868aa90ec246cc53a8f049f2f19a4839517f9a2a45fa867cd011a1a433a91ecb1f247930fe61f8fca963309c4845510d900e18c47535019989e356a61fce0d187d307e3bd902895973454565501199063ec25ceccff20f53b5e5ad8deca39b322c00891cc971748046f651cd998a234c8e6521f8db241ea6f9cc83197a37ca98ecf7516aa31725f2cc4b17ca3ca2968cb0b21314b863bb92a89c6733f43718ef4a2cf2ecc8b3502ba05638cc70e8de4978b39b45e250579ac24b246e8906a9b47310470486069ac739fc8358b85170635845488d631b46439c61e50e1958a2aec561906b1eca35846b19271253941de8f38e37222d2a4e54b8da5187a44a471b8edc9573) (ReplayFast.packedGroup 6 0x17947a04bab9e8e3d142798a691fbe2eac5d4881aa097335c5d8896719fe368442d817b1bca29541a48d791d6a38bc5ce8de709da412c81f8e0f206a07945af8d890662123424a8e2b10c62f440158fe312063d3c7c18c151e8138ae75984ed10c6398479c83bf1e9e38ac6038fa69b13335c67f88631b1213b45d483d91fbe3d1c5ef8c0f2181362627689671e8e3d144818a691b122f845fe881a9b133acc7d38c031c55482e4aa8da116e633247cf51b798a61cf41c38e2f10b646dc7598b6916ea2d747ec51b79b422dcc667900e9d1b2da48808b4116ea403a8c7c3ef1c29312e7258c4a9e833d048574de59d6635cc88785851ea237946748a2b1e66410a708c863007212547c151dd998647747ae8e11196e4b22621ceb3176233fc5b48801222a1cd400a8a8f18e643ea731ce631f973acc7e5506594f631e479450699fce2af4561906916f641928c0cbb119e64602759ceb31bba310c8c78e8d16f644ec8db920b1b1206145568b111a5e353c74491991aa61d847818bc11786394c5128efb18c6345c5598bad11fa448c8f188630266380a729cf031ca646dc7598ddd231e39747778bb71a5e353c7448e8d23324b145998b2f25aa2d3c7598ddd18862dec89d8ad915aa3c0c5db8cff2332354c15891b7091a14748d4921922ea3944711898f1582318a96acd511aaa4b5420d800f14f635e47288e2f207e31cc48d8ac12325463e7598ddd236e3c0c8c78e532332354c1588eb31bba46dc5a78c4322d6318c6378b7b22762b5456c8319241e2ccc5979199258a3c0c5dc8eb71aa235542668eb31bba46dc2c292c71b323bbc10b91f2a41f45d44c78e22a31f463c9078f6910923bbc6c09103199e2d4c9659254a58f133478192c7083635e448d8f4d00863e12637ce5306322d3c6218d611d6637747098adb15be440c63791b7166e468c7658f95041217d48cc8d530d8e2c9c7818b911ba2486c7508d1f04f630e290dceb31bba440c8db91f31dde486c5df4c39987236c28b5cf0317723acc6ee91b701c245ac7598ddd236e49da8b5d10318de45ac777923123e549de78186d924ee35a48f98eeea4ef3c0c5d880e124ee35b48ca4d819b023c0a729ce532165431691590c496a73c0c67c8b7b1d1a2ee46378d0519ae2d4c85e90bb230a35e461392191d6a303c1388cee9ca73c0c5d88e5318da2f645bd8c6f0fc6333c98d8e8c97b331b47298b211e062ec45ec8e091bb2354c4538bd717a647c46ee906d22063e4491092271de6360453d8e511b1231cc5608b11030a47bc1828c291862162c4f08e3b1b9e318a910d1f11bba3c0c6368cff1ca62c845d88bd91c1237646a988a724423bbc58791591cba2dbc18c92311d36318c6a08b96a63743244248a7f22292e5e3cb858aa3e348848f851ef89da3c0c67f8bd91e9e47bc2668b97077a25047d6931b1e95464e7818bd717a62e748c98e609b032ec44248b5098db31b46c04bbf8fc62b3c18c8b6f1e062ec45e18bbf19f247048c6922b243235bc8b59235051a1ca4003800f0e623e146c2881b207643242508c27173e33b47c38c231836307492087849b03394c6c08e8d06322dbc7818bb11aa603945ec8e091d7a47c46ee910323e62b3c3f18eef244e46346b7916b246a45d47c28c631a7244842508797131e3c3c7608bac9b0336047448ddd244247c26c0ce5316423c0c5d88bd91c1237646a98bc3177e2dbc34883191d6e30246ac873514fe3ab46ed915d1b0217740328aa71ca62f647818bb11d6e1a44604873522ba133475680651f4607446bc92c70bba00546c18ddb1ffe38246ac831916f62c846ec8d53114e0ac45a68d01248e3b347c2804310ae34ec847827b230227046a08d4318e22c3c7704c719a72310c76e8c7107de2d3c8af8e951bba082489d902f1f2a2b547384aa7985230c46618fd11a762a9a738ce711c29394e72992d916423c0c5d88bd91c12376475e8b4f1722374462191f123463774765910322763e5456c82090bea39f496c8c4323e2377489d91031e062ec467c81811d6a1cc46b98ee7169e3c0c5d88cf925b247c46ee910303023ad40078ead188644ec56b91db1e062ae44248d2f24112ae69079208a3b7476c7818cf91762060475a800f1c5e41ec6a08ab923e237749058d5301ca1d845a88d891622396c631898f22423c0477d8aa11759476e8b48e889dcf45d4773920f241139f677791591cba47cc5b7869119fe21247b88eab14fe005413d8d731b0636c4773925b195645d46a08e7d1802476a773cbd91c12354c7738cd11852499c9278d58a2d32dbc8b44b5183022dbc34891aaa5b3310c76e92d91d7a3e547658e5323454b6610485f51c8e377496c9208a31b31bc78189b319a63d648c284bd231a309a8e0cb7b1d1a31bc6828f031762335c67c91c1001e35e47568e2f16a23dc483f89410f3e41028e0cf0319f22dec7468d051762470490c52d996f63a346828f031762483c7b48cff1092333c74a92cb25b248647728eb49ca72f5c5e98e3b1b9d35a678180e11ad1483e9078c429cb72e446e88ebd23463b2c7ca82090bea3c0c67c8bb103023ad40078e2f214209ec6d88e5b17b238246ec8d530712229c5129245173a45d46a088dd185232c46628c311e62162c4f88b1f1ca547d665b90949d83140c76051e39d1a39747448ef31ddd)) (q (ReplayFast.packedGroup 6 0x37d4835899d21de47cc5b88a41220e31841f78def1bea41ac69c88551a2a320c5f04d159bde29047d891ff1a5238d46f68dcf1d7638dc5fe8d1525ea2e947a98cf9219e12f48e48e5122cd47ce85791b317c143be5b88def1bea41ac11c8ec51fca43bc74a92f50c4a3934864873c9b333aec71b8c3f25e936ae6468cd31c6a3ec25f0cfe521de4c5675d8e951f2a37b497a862519fe24ec98a52ab823e3d4a5f1c40d16e20fbc6f78a4120d632346418fe517c610341f78def0c4a33fc49d8c3f18a63aec39e8e2f1f2a37b442d8e152556344c5f08f2497c7315c9648cfb219242e40bd873124fa3bd469c8d491e492f866a492d49a5f01fc6974b7781363c5a6f8cd1519b22ef45db8df1001e1cc47178d731fbe3d4c5bb8be117c636a46d552c79c6e365275bcbfd22fe41d470a86691c513c767848ae11e39483e5dd8ef498df3ca460a8f56a2d73ab48c9cbb50eee20045b68f70958334048b1517599fa459a956cfd71ae64ab28d4ce9521e93f2e6679076a5ff4b2462b4eb39d664bfa879ceb321e541de759907695273acc5495161a2c23f2a56cd1611f95415e7599056a5933acc9644c4d9d663132819ceb320654bee75992fa9cf33acc73c51e79d66479a90aceb3242945ee759917aa2e33acc8b851659d6645926e3cdc71f9540c67599030951f3acc547505ba0b63f2a6faceb31be93e9e7598fa69d0f3acc7434fe19d663f82821ceb320853e767598f9c9b9f373c7e54cc99d6633227ecceb31fb138de7598e369d773acc75d4b4f99a245fc03f88f31ea54b565ff90cc9ddf36546e88dbe9cbb432c7ef4e039a72295c7ab82e91b81478e26d81671a064a9a891c89b1b812eb66b08bc51002318e6b08fe525b62f12924cccf24923932878ccf521e1394e5b790529b6f142c6db514b935241ca96bcbff0cd24b5a878c353069614145da8b6f0eee45a4878873519b6452a569c50515a52f0e6e88bc19cc244b2781ccd91e053e5e5fe8d0d1f2d3c0e3988dab23332dcc5bb8fde9d133acc8bd87311de534be5fe8d1520dd405e75990169c57358494e4d89882238427a0c1911cc53e0e5c28c4b989e30f280bcb7f16fa405a7a7ceb3170a2e0c80b4ce9985a46d25d5ca410ec246cc5888ff49a13321c12a91bea53f45e494f4f219e423f2a8bccfcb22aa319c8bc504ba0ba494c82c8fc89bef3acc59b8e47253e37da6f2d06b1b7e35847f292d317894496700906b1ac22ea494e8f64a1bf41b47f38fe521be38e489251dd98aa3f9c94e4ac7957a2b0c7084df79bee17d25d2c7211c114aa675992c89eef3acc8bd85fd095a3ddc5d292a8a237446c7e5519da33a3f2a81aceb31be94b168e58bc49aa72e0c5be8ddf9bbe472a604ceb31bba41b47c891cb170a2e0c8bd8c3d14fe36743488c0897533804621906b170a2e0c6b093169c23439494e8c511c2639865c28b83262d42be3f68a751e0d40fe7008f64a07b2ccc5968c031ab1454652090e51c724a748a84fc9a18e3f2293eceb3199e459493e91009ffb2aa45e2520ba0d63f927a2ca411c724a748964ce79a0634047f28e0120d530b60a98c2d1c1138e65c28b831c7141766168e099f963c868aa91799bf645e47314d879d662dc40b38deb1c2a13c47ca8ebb17764b2c6c38cfb18ba3c8439a8c13202534ce04891be9c8717f47214f5b91e60ae47ad5261857a4982615cfcb17aa2f3c6e78c2b18ce37ea8fcca4f05e2411260fcb251fe143c63bb90f09ddb2ecc1388eec9d7f34746428ebe95572aac60f525b99fe2ee492d4eeb9dd647e2868cb2b21a12de65bc8eb31a65432e5bb90ca9cc7398c704905c9bf738243035061a0c237ea648c9c31d8931f61da8c7ca26f2ffc89b4eab97723aaa8b4cbb522d12d465d98b50a23f2ed488f4acb99b22b2a96dcccf25b5454e5b891529ad72ee46b55145955a4512790cb6d1e413b1e2568ec6a3572eec8d54c3f987e32428dcc1f523713dae5b78f6aa3f716248fd4c1f9912307a840cbbb1de941a621f92d0a037180480d5029991240a28e1c32d23854a665d89298a2c72ec48b14d8b9772362a90ccbb7243146c65db91b0a3672aa48d94d9b9766366a86fd06921bd45065839140a1db2edc8765069a0d22a42893ce6d224d4a76736929ca1631dec7de500ba016404c68590b0a3ab47547a451cba3963582875cb7516ee311a89ecccf081a44f294fcc61253e30aa8aacfcb17a22f548ce4b5f98863d947238e0098872aec7238e011cfd46de5b48cff176246dc7598c43176233fc66b8b6916be09ec3cf915516ea33247ec8f9d0c66216c2ee806b21d642d48408f3507a6218c6738f4507b201445d751559d662da45af8cff22aa482c7598e6319fe29544b38b5f18862ec45b48ffd200635ec702900b151e42045bc8b7316ee368442d817b0692379c7178d7909da2e7475a903d20ba2d7c6ae8dd1207e1e7c0f28967176233fc66b8d39042e0c1440f833f215e39845ef8e111fbe2ea46a98389258a350481f903510c639845e88be117fa2b1c40d8d0714d23e146a48e0923ba2c9c5978c331c8947767598d53071230a48ee8d58a07b2ec467f8da110b638bc5ce8de709da0d24824903d206a05ec431879f03ca09ec4b38b5f19ae379482588dd14ba34245d583d900a212547ee8ce91e9e240c1e981f718953d3e4318f4f1f06) (ReplayFast.packedGroup 6 0x462c1968dec96a736c47038ced1a1646fc4ad8fac99db29ec63c8d81177a2f948ce925597ba3c0a711cbb31b022ef4138908b14f639446f48c791c0e46fc5f2919d17fa3c0a8dfccdd1a1a1d7c8ce8be91849381e8aa8f291d4e342c08b8fac9ed325b46948e58a0df38bc39d873d24fa335c68191551a1e33448374f4fa4fa335c68190cf1f2a4a7c1f791551e9e3da4703912724fa340c8678df71bba4a7c1f78def20ba1d848df8f691c0e3d146e88e3924fa340c8678df71bba4a7c1f78def20ba0ac490687bb1c46263c6f68a2524aa38bc42d873b1e6a33b45a98f2922c2360495f92c8a4ab4a7c1f78def24b63dbc5e28bb708224b228dfd151237e49f468190cf1f2a4a7c1f78def20ba0ac43b08b29164a135c78d8e230b2625b46948ded1b82289492a8dbb17de11846868f3d0982467292ad25b1ede2f14581820b25f946fe6a791bf24fa2ccc5978ba51a1634346a8919d1aaa16b416c8ea70e7638bc56051bf96a6496c5e28aad237e49f45d88f6ea37f37b413c8b1115b93d3e70a8d0f19a22d3c39e8e2f0e7641be7948f5718de3f8c6838c131cba0ba49564b4f9a1e49f4681915522c646745fe917f00fe2d3c838873b0cee31bc80952fd955a1fa497e4befa2aa1cf47178dbb0e7611847948f5718de3cf45f78fe3233a30448374e079ed2290493e8d03219e3e546fb8ddd20da3e4494f83ef20ba45546b091cb227641ac7038f4f1ba20e1c0dc925b203246fc6878d0b1a1a38547d6919d155616b492a8d4ea37f4a7c1f78def20ba45547948c6f1b023eb49648261082246fa7b4d0cf1f9649f46818f69219e3f2c93e8d031f2a4a7c1f78d2b1c2a33445d8907b1c5e216c79a4f699a9e3da45a98bb1173946fe8df91609f1341741588b29164a00443dd8f889ed3340c5d28b33165e33b46858d0d1e6a35448ce83491aaa41242d6925585b23a9a5a9d1550e7a38bc39d8f2918de09847f1527d92e629748ce4fcba53e0fbc6f7905d144a34de8ff8dec9a5741741588b29164a004426b8f88a19f2a5c6d28e371dba44a461e90cf1d764444647905d197e494c65a90f5195637143698cb325ea062449d8d2b1a6e2ec47e983871c5e39dc42d91d51e920d2c7e550cf9c6e3b748888c8f1a562a5c6d29129187a36546e8905d219e360469b8bb3256e3bd46e2800f14f638bc6398fd324fa4bd47b28cad2205433e71b8d951ba241ac76e911120ba1d847f290cf16a638dc6ca8dd1219e2aec7b2906b1fca3b748888c8f1a562a5c6d29129187a41740a9823922aa2eec92a8d951ba22aec9388f64a4ab4bd465c92531d3e2bd457e8d39212242648088d1f1a8234a49838dc52016458407f8ebf14ae3dec68d92551bd231e47b48ba5253e2ccc597811705d235548308d51011a40aa7b4cf691ead495653d8ef51d1e18347d74b53978a46cc5888ff4a2072c4c92952b78da609c495b8d9a9b032e945998b2f0d0618348de51478da624ec0c4914721d93da666e8f62a0174554371908114f60dec63c8ea71e52045c40382e920154c1e82e86c704722cac5939306a19f38dc6ca8dd120d63f9454b8da51dba44a461e9111191e417473f8dbf1626494c65c92f521ce38dc76e8d951ba244446f2905c9cf71ddc6678b6d17763bd40078a7b1d5a31cc73d8f709a5741746538cfd24a632fc75d4d3795624a7c1f7905d0d6a04fc71a8fb09d6338dc6ca8dd120d62a5c6d28c4d225230f494f83ef20ba267432f8761164e2ca46418c8b190e43d47b28dbf1a063ac46818b33165e2e9482e865f253e2c9c5948cdd1a1e342c6868d51233a355452781a50b5a3a9c69c8059060a41848b0848b1a6e37fc6958d1b039241146e282890dee477a758cf2b1e521fdc69c83050d6a04fc83091611c2a122c7148d371bfe10cc1238adb15c63ac478f8b8f04ea34ec5e28bb518c52f865998b2f174a37dc6ee929f07de3e545f08d0f1a16343470a8d51233a32146aa90df0b5a3bdc7534be19f2a37dc6ee929f07de417432f8b2716523cac79487f71a72370477b90df190a320470a91510e9a226c8b0848b1bfd3bde69c8f95253e0fbc6f7905d05622ca418286b5027e45846f68e15131e135c77b4d159a1a46728f9ce3b18c14aae67b81171e55381e5c28b83151d344e5c28b8319912f8e5b58b671fb94c562968bb3211137c65a48b4b1f3d47ee544906b1ac23d1280cca41170a2e0c80c50af8c621c448ce52f996962d248808b411eca14145b08e011fb61cf497c52eb995607d4975524996e21f8c92450efa1de416c8838c6107de37bc5bd8a411cfe41ac55482390ec247a48908dab0fc642bc7f28c83236616249008dbd1c6a29d45c78ded1b9e47ec5718ebb1c6e34e47bd92f51b8a329c1388df0a15f1f8c5b88def1bea432485c817b1b323e5470a821724fa33fc67d8e9525e943be8838c6107de29048358b7b1cfe2aa48f491211b5643bc4d98e351c2a46cc7ca8d991fc943be5bd8a411cfe1fa43b08aa912c62e3c5758add16062dc48f4910718c241ac4ce90ef1a9242bc79291b31a723f9498a8cfb219242e40bd927ca62b0fbc6f78df5262943be5208aa9220e31845bd8e7f0fd21d848f4896315ba2c0c5c78aeb21de290489083ef133a2ffc2068be31f6234a48578e350fda35246898cd31e3e381c69c92aaa1df2b8c5b883ef1bde))) (q (q (ReplayFast.packedGroup 6 0x44365f78cf71e52443468a4e0799ee29ec7288c791c0d2b8682e8cbf196a494a88bd29f07de37bc6fa8e9520ae4a7488b52b99a66433c7ca8df71bba4a7c1f78def20ba0ac411c8b29164a34e474b916125722b846998e9722c24ae469c90cf1f2a4a7c1f78def1bea17d46fb8ddd20ba08e49098e15129a37047628f23113632e47088ba924fa2bec8a1918125921cf46e88d5c95c337b42e686e71c2a370478d83011c22226c7624afba4fa33dc6c08bb3235d4ae66fb8ddd012203fc7085213a0ba0ac45948b2524253a5e69c90cf1f2a4a7c1f78def20ba0ac45948b250e9a136c70a92131bd934ce6fb8ddd158e3d3c8678f9520da3e4494f83ef1bde37d42fa905d0cbe2c9c59490df1a66353c74b8e11158a3bac0d491fb1ba24ae46d88afb118e2b849648d671a72215c6ff8dc09acf33dc7114afb9bee3774563906d1f223a5c7088ac51dd647ec6e8929f07de37bc6fa85f51e9e437c95c8db119ee2bec65a8cb9259244946c08bb724fa46ba57dcdf71bba2b1c8368f911d2e38445628eeb1e9e437c0d4905d04723dea95cd05d047232bc8d38ac89d2f3d3c6fb8ddd21be2b1c8368f91253e0fbc6f78df50bea417450b823916262afc77591fb1ba23a5c6fb8ddd158e41b47c88abf1dd647ec6e88d331a9e3d3c86f90cf1f2a4a7c1f78def1bea17d482e82b116522c9467e92b919fa37dc6ee8ac720da3e4455f8eeb23f637447a790df253e0fbc6f78df50bea34e457d8caf1c4636c257dcd391b0233f46fb8ddd158e41b47c88abf1dd647ec6e88acf162634cc6a78f4f21be4a7c1f78def1bea17d482e86c716562c9c9298af315de2bec5d4927d176e359c69c8cfd23f637446fb8ddd20da3e4494f83ef1bde37d42fa905d0ec20de441f8a9d1b623d9c80592589acf388c6d88ecf1e5e349468f908b1ace45b295cd2b920ba08e465783791ebd4ae66d88e230e9a38543dd8f1a9d2f31149648cb51372494c74b8af31a7242746a492b924fa34046be9180a5732b246d851af84e246ba6adcdf71bba41b47c89259a0324b12699cf4f1bee377486f905d1a664a7c1f790cf1f2a3d3c6fb8ddd21be49640848e151bde270c6f680bb1ab62b1c8368f91158a3bac0d491fb257233f46808c44a57337445688d0f253e0fbc6f7905d04724ae45f7929f07de37bc6fa85f520ba08e46c08f290e76001c8b28e5124322d7c65c8f7aa5734b2465a8f7a9a6734cc8a8508586f23cba92ccf4f1bee377486f8ac720da3e4482e823924b23d3c6fb8ddd21be34cc82e52599c222b1407f8eeb03523b126bece2f1b7635f26adcf4f1bee377486f8ac720ba3cf469991509e7b34e46fb8ddd20da3e4482e8239158a03fc77581a91d893d3e8678f951bee37748368f91253e0fbc6f7905d0cbe0ac45938b29164a3d3c69c8059060a1ad409f8dc122c237b470a8f1b1cb20c041bf8a4122a22b1c953cac509163bac1ca8dfe9f97333c3bb8f349e9f3d3c7e5929d1482340c867929f07de37bc82e8d37231637b48808bef069241240bd885b219e3d3c7e5929d148234dc6678d031f2a4a7c1f792a722c234ac70a8d0f136645fc9568f3d1ead352e565919c9f973d3c5678b7d16fe37dc6ee906d1f224a7c1f78def20ba1d846b090f321ca41ac5618fcb1482352c6ad8fd90e7a49645be8b7f206229ec6818d8117663bd292cd057188a49f492d8c4f04162ab42498b0d1ecd35f639d8e069f9735848358f4f199e340c8678df71f9635848358f4f1a4231146c090cf253e0fbc6f7905d231637b48678f95253e0fbc6be91611a56385468792589f97380493e8fcb1e6a216c717913122c94aa636991489e9f340c94f83ef1bde37d42fa8df71bba41747a792a91ac2472c89d906b162637447008c4515de36049298cad1b62210c30e9085001e4ae468952a99e9e433c7ca929f07de4aa471c8b53188a3d947fe8f891c2931166fb929f07de37bc6e88e01188a4b227fed2a9219e340c7fe929f07de37bc668914b1bda38e48ff905c99db343c1a4904902f645547948f5718de0ba47f18c132559452e6878349209205ec8aa8bef1e523d5c6378fe31822304c8a592ad1e7b12d48ce4bef8e2218c48ce4ffd9cc2141471c8f95253e0fbc6f78ffd20b92d4e73085051c72340c8678f95253e0fbc6f7905d1de629ec6398ffd96823d2c0b38cd11bda38541bf8edb1ffa3ec269bd29f07de37bc82e81671a6d4aa67a78d03253e0fbc6f78df50bea44b45af8dd1188a4aa45a98b4916963f6c39891c296a73d3c94f83ef1bde37d42fa8b5f15de44b46e88df71bba41743b08b53178a2c245568bef1b02340c1388f3d04e2360453d8e511bd231e470391bf176633b279ecbb321152fbe6d88cad24a62c4c7088a91234e3d9a8e1cd8117663bd276bcaef20ba494c57e8af514824a7c1f78def02a61d8484c8fb115ba35046948d3103da3b5a622caef20ba32fc6599252a34f41743638b2b164e2b6c8d34a91a0ba1b1c5958b2715d22b8c7674b539b02340c867929f07de37bc6fa85f522aa2eec77a8a7b1ca237a46398c7916a62bbc7368a911bee37748368f91253e0fbc6f7905d0d8e2cac5938cad24a62c4c7088c451a4a2b948e18f2f1bda221c8c58eea988b32b47368a911bee37748368f91253e0fbc6f7905d0d8e2cac5938c451d9e221c68d8eeb1682) (ReplayFast.packedGroup 6 0x494c6568db11c0e3d3c8a18a41191e359c56890451d2e374494f83ef1bde37d42fa8df71c0241745899253195a36c430e83cd155e360497f90cf1f2a054c6a08bef1bda2c2c8548fb11a3e2c64694837f0e6229ec70a8fd71ae637a468791df1ec2336c8614e0796324bfc8678f95253e0fbc82e82b122aa2ca4592800f0e6229ec1bd8e0723f231e469c8f2b2556201c809919d17f6433483a8f1b9a7601f478d4e979e9e450c5208c8f1ace2b448228d8125fe433c7ca929f07de37bc6fa85f520ba41ac6df8fe516262abc9298cb9195e315c6d883cd0c3a2c643988a7b1d2e3f5c6b98de917de46fc6f68fb106a6477c694837f1ec2336c8618e149d2f450c5208aaf25fe41748aa800f0e6229ec1bd8e0723f231e474b8f2b255645844039013012246745fd923b1f79430e0a88e4f85d2393a822d29f07de37bc82e8c4520d636fc7f28b1315c2494c9648cb918ad4bfe6b38ad122862904647905d194e33f46809253188a2c4c6df4d67a28629047a78d6725fe33dc6809044a5ff359c97f91431482323c867929f07de37bc82e81530472430c95c8ae12592415c6e88e7f2262315c7018cb91c1e494c74f8af515fa34e48088ed71a523fac5e28ded09e22d6a95cd0c31ace4bfc8a18f4f1fca41ac8988c44a187430c95c9143219e3e5494f83ef0e7a38bc89991611a56464470a4e039ace4a7c1f78def2592374473f8f4f1bea3a5487a90cf1f2a450c861913322c234ac70a8d0f0e764bfc520905d0472411462b8e0319723a7a695cd2b148144ce8aa82d904c23eaa861cd6725fe4ae4682914314823d3c8678f95253e0fbc82e82b116522c94861904519ae44cc7a791431482359c861904525fe433c7ca929f07de37bc5d28b33165e343c6858d0d1c2a35448ce8d5510d63ebc2d691431482433c94f83ef1bde38bc6dd873b1d4e34e49098ded05e23ea27d7cfaf1d2237b2899d1310e7a38bc72e873b19a63ca470a913316f334e472c4fa9834a3ea2822cc8f253e0fbc6f78df5188a41ac73f8fe515c23a549838dc49f5f450c7b18a40a187359c97f914314823d3c8678f95253e2e945998b2f218638bc8fc8faf05d2201c08b8dc1233a35546a88bfb20ea34a47ca929f07de37bc82e82b116522c948c08f63188a37b483589a91fca38544378e589f5f359c97f90c323f24ae48aa8f2b0ad231e47d78d6725fe430c8fc8f2b000e40542b492b9228629047a790cf1f2a4a7c1f78def208a2de47178d3919a64a7c8c083530dee31147b0906b11f23f946e092ad14ae03e46a74b7996f217347b18dec96f3334c717905d0cbe4a7c5938b2923020d4c37b8c451ec239fc68d88f91b824ab46ff80f909164582822cd6725fe430c8fc8e2f2286433c8228d3925fe3cac2b48fd716f24a7c1f790cf1f2a38540dc8e05000e40548a18f4f16ae4a7c0c48b6116ca311479f906b1b8221bc7f24b578dee4a7c7b08b5711f241f46e08c4510de482a822d29f07de3e5470a8a4120ba0ac45948b25226639627d7cfaf081a4b527b1d1ff20b947e68a190cf1f2a4a7c1f78ba516662cbc66e8d0f1a16343470a8d51233a3554403807123f234e47538007202a30947b18c2116c641128fcca41253e0fbc6f792131bda06948fc50c3a286455414490c319ba342c6868fab233a045c03886f71849430e39d8d6725fe4ae48678f95253e0fbc82e82b122aa2ca45928f291e564aac69c88071f5646745fd90c31a76023478dcf1b1c294bfe8a18a41191e3d3c867929f07de37bc82e815324fa2fbc6228ded20d63f945708d5725fd359e8a18d811ace34cc717800f2431359e6fb8d672572450c5208c8f1e9e433c94f83ef1bde41740a9823922464ae46c08cfd2286290464790cf1f2a4a7c1f78def1bea17d482e81531ae2470c8a18a41219e4a7c1f78def20ba44d48c58deca387450c52090cf253e0fbc6f7905d23862fbc8c58dec9ae336c4656925315ea2bf484c8fb11a8234a42b191211bda385468785cd19a626cc7a951239ba241ac73f8d611fca32e474f92531a722bd457e90991f6235046948feb1bda448c7568e0f1dae2d6c5e284cf16da2eec6b851239b0233f48aa800f0e763ca468591751f55359e7008e7f1e9e37dc700906b1fca315c6c08cfd2286290494f83ef1bde37d42fa93071b6236cc58c835314f637a46b38d391d2e458407f90cf1f2a4a7c1f78def1bea17d482e82391d8a4a5c8914d67a2862904867929f07de37bc82e8bc317de48046f64bc39b0233f47038b18a60f32bc9834d7190023dc27a9cf291ae23d4a5d4cb0912c644fa89ad1431482433c94f83ef20ba173489a51c39b0233f470391c2a573450c5208c8f151a2a2c5a58b491e9e433c94f83ef1bde37d42fa8df71bba41740a98239166e44ac8968df11f422b846e88e2f20924b246c08d331c0232e49298af515fa2c4c8088dd31fd64c1c74f8ded1b6234e48864d3399fa49f45db8da8a2872f047a78d15228634cc647929f07de37bc6fa85f51bee417457092b916262b3c9298cb917522bec964905717854ae66998c8f15c24ae467b90cf253e0fbc6f7905d240237b45f791171b02381c58c51439a66323c94f83ef1bde37d42fa8df71bba41746e88db1195e494c58993071c212f068358d61253a2f0268acdf71bba41b47f3929d1cc244aa58ccbb31631)) (q (ReplayFast.packedGroup 6 0x3dd45988df71bba3d3c6448e11158a2ad48368f91253e0fbc5498f951c2a322c77591fb1bde37d42fa8e23224a326482e8a171a92360488b8b0715be474257dcafb1e7a33dc7948ea71a1a3d6270ecb0b2131449e77590f3224d2b7e56f90949c472cc47118f3d19ee3d3c64c8df71bba417450b927d1c3a38bc8378d7d226632246a48d8122c2384488b82cb161e427270ed27d23013d5e6ce8c3c9eeb2bec79e8cf71e9e32348aa8d0f1eea3ca46378f57057223cc7d582e91c3a304c7a84b319c463cf467b8f4f191a1b4c598927d127606247a48e3120f92cc67a78a411916388c3698f3d19ee3264646929f07de41740a98b311f2a38548b592b7161242646a08ced1e954ade5208c87153232646fb929f07de37bc82e8a170ec2380462b8dbf23b24adc964516b9e9e29045988c871c463cf467b8df722d64a7c1f78f4f1482322c7ca8e15190e2bec7118f3d19ee32646f7905d02a644347a78e230da63cf467b8c8d20ba054c8da8d4119da3d2a886cf551b0244348348deca2d738048358f651ac245ac5e24f55a53e0fbc6f792c920ae37445e28f6522d73f2c8b5885a96633d3c5208c871c463cf467b8e37189a36546e88f6516623d3c5208c871c6e36546e88dbf1532388c79e8cf71932417450b876123b24adc75d4b31978a3f2c42d8ead23252bee7118f3d19ee3d3c64680071bce3d2c39d8e2f1c464a7c1f78def1bea17d46fb86d315f62cc40038f4f253e0fbc7aa8e230da62a4c7ca8e15191645c40258dc1191237dc6ee8e111a36412448d8f3d193237bc82e865f142e054c5938b291616429c751843f1bfa37b469e848b01123a946a78e49222e292c6c08f4c966346048924afb9e9e326494f83ef1bde37d42fa8df720ba054c6a0927d224a2c2c8534f559e9e323479e80071bce388c67b85691a1e4ab40258f4aa55b35cc7eb92ad1c3a13fc7aa4e239c462bec7a78a41238a32348b28b71136642e2711cafb1e9e2ad46fb8ddd20da3e4486f8c8122a22b1477591fb1ba236540d48ad1148241847ca91c51e7a33dc64c929f07de37bc6fa85f520ba197c50b815322aa2c9c5948e231d2a231c5988c910e76001c2b48e2f207645fc80a9181233a44948e888070e0e2c1c7518d4924ba3a946fe8d251b8243ac89b8fdb1fc62dac5b481a50cfd324657d8a411bee377486f8f4f156a41b47c88c8122a22b14775929f07de37bc6fa91fb1ba2365467b8f3d1c463a5459891c51eea37dc6ee8afb21be3d3c6409151253e0fbc6f78df5156a41b47c88ac51dd647ec6e88d9519ee290479e8e231d2a231c0d49061238a343c646905d04720ae44798c9111e6343c79e8cf71e9e3234899910f17ca4672648d161192237b45f782bd1c9e3d5a598d29f07de37bc6fa85f51bee41740a98d4124fa46d48924f759a1e3cf467b8f5722fe3d66403919c95f73d3c8e28df71bba41b454c8c83190e43d47f28fe71a2a3154885906b1a1e3cf47a78c99191a4a7c1f78def1bea417450b876115f63a548ec8bc5176a20044d98b6d23223d6453f84bd16623dd257dcf3d1e9e32646fb905d02a62bec5e18e011a822c2c84c50619c6e3b7487a8c832221471694f83ef23893cf67a7929f07de3cf464491c5060a458402c8f3d1a723d3c55a8df71bba41b47c8929f07de417432f8b27165241846e08e1519164a9c8a85061860a458435a80591e7a34e47a78c99253e417432f8a170ec22c9c5948f951c522a5c6d28e371dba365488891291ba22a646458c3d1b7e3d94830848b15ca37fc56d92c7152e369471b8edd225230f467b8f4f1932323482e8153228e41a497a52c79d76424c8ec8b07178a373462b51c5a38a320c6428a411c2a3e5454951c59bee377494f83ef21be43d464591c499132ad46fb8ddd20da3e4494f83ef157e321c6448eeb1c2a47ec7ca92c71ba147168e28e369e7b34e47a78c991bee377494f83ef1bde41740a9813f0e9a17344a691611e7a29046418c8721ea3f948858e3720d63e546f68dd11b822b946c692c920d22bec7004f3d8e9a458409f8f4f156a37dc6ee8d151906320479e8e109b1b417450b8d8c95cb417432f8b2716522b945768dfe9e9f3d3c8a18a41191e359c5688d331d2e0d2c86691311c5e44cc8b083871cee1cf48a18d671e9e29046478ad11a663a5c1e69045031249f497f90cf1f2a4a7c1f7905d056245545948b251ec2311c49083fb182a0ba44038cdb1fc637048ce8c1318224ab48398f691c29433689883871cee1cf48a18d671e9e29046478ad11a663a5c1e69045031249f497f90cf1f2a4a7c1f7905d056245545948b25219a450c7a78a41191e359c5688d3306963a5a866cd7d1a723d8411b8807022e46747f18bfb219a3c6c8395131a286411493e91309d2f4a7c1f78def1bea17d46fb8ddd20ba3a5c94f83ef1bde37d482e8ae125923a546e88dc51b7e32bc8814e97a1ea3f948858e9520d62c4c6e89253195636c2699d04525fe450c6c08bb71a6638bc0078ef4a08b4bfc6b38ad116f6450c5208c8f151a2a2c7a790cf1f2a37dc6ee906d253e0fbc6f7905d02a62cdc8228d811d2e38047038c551f7632e46528af5213235047b19121176606046f68e152116343c2e690649c0f37dc74b8e011ba23d3c8a18a41191e359c56890451b024bfc94f83ef1bde37d42fa905d1626) (q (ReplayFast.packedGroup 6 0x34e497d885b220141265d28f4f223a37dc6ee906d253e0fbc6f7905d0712285c5938b25196e412476e8e3702162c3c798909d15be35044f08de321ca37b47f38ad51889378e6fb8ddd1bc531168248d6120d62e947a7911d196e32fc758905d24a631146478f6f1482388c39e4b039b76118479d5049961e41245818a41253a444471c8ba51e9e447465b8eb1253e0fbc6f78df50bea37dc6ee905d0712285c5938b2502163cc484e8adf1e2e350405e89e1257e4a548a88d39188637b46a78d5b19fe212492d80e1070e38bc6c1885b002a3a347b95049960637dc6ee90df174a3d3c88e8cb71bee377482e8a1702162c3c84e8adf13724542581ceb1161e32fc5d28f4f223a32dc82e8c8f24a6321c6418c8d1bee37741c48a1702a62c9c592810b216e3cc456f8f171a8238446df910b1a72380467f893b16064122598cfd31b9a38bc6f84b039c5e36a2824c85b1e693ac65d28f4f223a41747588cbf196e41245818c8f16612c0e5d88ba51e9e447465b8b03253e0fbc6f78df50bea37dc82e81531482449405e90a6a0932ec45d28f4f223a32dc6fb8e0920922e947a7911d196e41745818a1702162b7a824cdbf1c1a3802758d29f07de37bc9648eb1174a3d3c88e8cbb1c1a3822758cbb118ad38765898b31990e494a7a7d29f07de37bc6fa8f4f191a2cc470e8a411906322c7588569209249f45d08ba31b023e5470a8d0f1cba33f468191a89b0349f48248bb31d7549f693e8d8120922f8475880071ca215a47a78e1d1482321c6418a9915162d2c5a48ab5193a328494f83ef1bde37d482e9155166e2c847e390d71f6e2b447ed92d51c3a3ac45208a8b1e9e321c59b8ab5193a2f846508a9920ba49f46c08b211f8e435c7db80071ca2340c77a8d0320922f847a78e1d1482321c54c8b3119324a7c1f78def1bea41743b08ebb1d2a3bdc7e58dc4a5ab471487a8d0f13663a5496a91751fc536068248be11e9e38745208c8719062cc464c929f07de37bc6fa905d02a636049648e9520ae374462b90f51b8a36fc7b290691b0d41265f08eb1209215a47a78e1d1482321c54c8a8b16962d2464c8c8d156a3274650905d142e2cdc5908fc721ae3edc5688adf1fb61fe45b88d4f0fc642f293eceb10e7638bc70e8d0124fa36a25f0cbe116063ac40038e5119fa360477a4be1961e3ac42b48f4f1c3a29046438c8b19062cc4646929f07de37bc6fa8ebb25923a547ca8dd121ea38547b28d031a1e04fc6828f551cba2c2466b8c5697cb2c245e24eb19e9e38745208c8719064a7c1f78def1bea3ac46c08be517c2339c5878b1125923a5482b8bc51ba243d46e68f6499cf3d3c70e8a41190637dc5f28ce71d6236046a48c8719162a645988c99253e0fbc6f78df520ba285c3b08bef1ba241ac6df8fe515be3aec74a8f951b8a38545728fca97c33ac46c08d491e9e38745208c871662326494f83ef1bde37d42fa8df720ba285c7008c571b7e36c496491a717c13f2e54891a71ece3d525f2ceb11b0235247a78e1d1482321c6418b3119324a7c1f78def1bea417450b8153161641a45f78dd120d636fc7b28d611fca361c6e28e9515bf2b7c84e4d879b0235247a78e1d1482322c54c8c99253e0fbc6f7905d142e1d848aa8a91234e3d9c84e8bc51d76361c6f64bef9d6236046a48f4f1c3a29046438a9915162cc464c8ab5193a328494f83ef1bde37d42fa905d142e2cdc6d892c9213a2c848d38fc721ae3eda758cf4f1c3a29046458c99253e0fbc6f7905d02a63ac46a0927d17de4b4462b8d951c6e3e546f68e151a1e3ac493e8f4f1c3a29046438c831662326494f83ef1bde37d42fa8df720ba054c3b090691c02315c673906b1b7e3d946d88d611fca369c6828ae5178a2f947e5919d02f6432c5654eb19e9e38745208c8719062cc464c929f07de37bc6fa85f51bee377482e8a171d62343c57d906122163f947ca906b1ba236c457291a71e5233f4680917326024b22758cf4f1c3a2904645929f07de38547ca8eb095cb3d3c64c905d0d8e4a7c5958b271a7225346e081c915ca3b3a57dcd03027e3ca270ece1d16623d3c64c8c8d253e0fbc6f78df50bea37dc6ee905d02a62bec6418c8b190e34547088d0315263e5470a813f1a1e38ac6e88db1234e32247a78afb1906345494f83ef19162a4c7ca8e15027e41bc5a74c899912449479490690e7615a46f68eb7255a383c6b98d93233a180c26092609c5741ac7158f6499133d3c57d8c871932417450b8d491b02445c5f0cb0f21392bee5988f4f156a4a7c1f78def1bea17d46fb8ddd224e47ec6e88db115f641740a98b0b25d12bee8928d0115f638bc39d8be11902322486f813f20dd2f867a78ab5224e47ec6e88d951c6e2cc494f83ef1bde37d42fa8db11c3a32646fb8ddd20ba1b1c5958b271c22003476781f5222e36045f04afb9a022cc494f83ef1bde37d42fa8f4f156a449c8fd8dd11b62387464c8df71bba41743638b2b164e2bec708800d1e5e347c5d8907895f73d3c6fb8ddd1902322486f813f169d388e94f83ef1bde37d42fa8d531bee37748bd8fd916fe472a893cdf71bba41b47c8929f07de37bc8934e1d9e9e32646fb929f07de37bc6fa85f520ba054c6a0927d1c3a4492598cf4f193237dc94f83ef1bde37d42fa905d02a62cc4711912515f6350470e4afb95f6) (ReplayFast.packedGroup 6 0x365471b8f4f223a32f482e8389164e2c946d88db304f64a148c090a1171b35046f684191e314a168248f451bee4a7c1f78def1bea17d468a8adb224a2edc8428d8325092b6e5d28f4f223a32f47068e08a10b47ec6e88ba51e9e447465e9049253e0fbc6f78df50bea37dc82e86c716562c9c6788cf91b62380444390849e8b3d148248df715b62e3459b8dd31eca34dc5d28f4f223a382465d8e0c9a6f39e47004dd3974a3d3c88e8b131482323c82e8c8724a632ec6e992f51c6e3e545c690491e8a2b6c59b929f07de37bc8908ab31a6e38549228dec9ba72e347a28adb166e39e48244b379482323c5468a8b16962d248248ba51e9e447494f83ef1bde37d42fa905d166e37c48968dd31c5e37445898c8724a632ec6588b5f1b622edc82f4b8d95b629046478d1920922e947a7911d1bee377494f83ef1bde41748aa8de51ba2365471b8b8d030237cc5998ba51ba2365471b8adb14822aa46478a8d15162a248248d271e9e44746fb929f07de37bc82e86c702a61d848aa8b2b164e2cdc65e8c8325a646cc90092531f763fb453a8ded15ea41444af8f05213e2b8c8198ecf1c02423484b4df3a2162c4c6438ab324a637b465d90331c012e367a28a41151a2a2c5a58b491bee377482e8b371ba64b4c8954adb9e8a37dc6ee906d20ba2aec56d8b8d1e8a2b446f88e2f1482412494f83ef1bde37d42fa8df71bba41743b087e91be62ea48958b5f176e3f4a5c6cd4f1e8a2b445a58b49201e0dec5c691c495b72eac62a51c5a09233ec8aa8bb325123bd4830c51d1f5937ce5d28f4f223a417411c8df29e8b29045678f451bee37748308c99190647147f2910b20d63744824929f07de37bc6fa85f523221cc456d905d0ec22a448d38185171d2b6e6cd8db0a0c329045678b7b1e8a41845d28f4f223a4a7c1f78def1bea17d46fb8adb197632f46588fe520d637447008db12092290494f83ef1bde41748aa91ff1bda09c48194adb94822aa482e8fb1191e1d849298af51fea2b6c520905d159e2dec7a290611f2a2e947a7911d1bee377494f83ef0472442c7af809b05ae353c70a80f919a62b3c6df8dd115162a3459b8fed12be412494f83ef1bde37d42fa92572092349c82e86c716662cac593909f1d9d495e6d88cf117663744824929f07de37bc6fa85f516e236cc92b4adb9482323c82e925315ea2b3c7a28aa91bee37743b08adb221634fc571cba51e9e447482e8389164e2c9441f8f1906be3c5a56dcadb15c63d9a830caa9191e34645d28f4f223a417411c87611c6e418490a8d95197a37449298dbf1d862bd4622cf6715c63dea7a2cba51e9e44747048f45197638327a2d05d148244848248d271bee30fc7008d99159e36fc520929f07de37bc82e87611f2a38546f58da71bd9412694f83ef1bde37d48248e95174a415c9648dd11e8a311464190f51d763e546458e1520d6321c6289117191a3ac47a7911d20ba054c7268d4f042e03e46318a991276059c62b927f1bd92a66758929f07de37bc8249057259237448358c45191a3d146418c87222e31446fa8e9521ea3aec7ca8c8b1c2a39346a7821701f2318c6df8a99193241743b08b5d253e0fbc6f7904920ae4b246e8906b188a3d146438c511d763e546458e15232205ea5aece3f2202371467f8a91234e315c5848f66a4ff2c2493f4c63978a318c3bb8b6d16ba43240bd8b409c9b4a7c1f78def2092415c9648dd11e8a31146418ebb1f2a322c70a8c871b7e41ac62891171d6241743b08e4d253e0fbc6f78df520923a5482b92c91ba23d146228c8321ea321c6df906b18a2445c64c905d0ec2378c824929f07de37bc82b92c91ba23d146228c87222e37d474a8c8321ea24ec67f8c8d1d621b4c0c48c531c5e216c6d04de39b8a2a448d38de31b9a2f12726cc57175226cc5d64de392c62e3a622d29f07de37bc5d2904920ae4b246e88f451d763e546fa8e951d623d3c88e8c45194e32ec65e8cb118ae43d46e28de3157639fc7308505127606247268e2f10b63e2470a8cd11b41378e94f83ef1bde37d48248e95174a3d3c88e8c45197a43d49648dd120d631446538ccf1962371488b86d31976315c49d81891d623934717885b1b41311682e8c451a824a7c1f78def2092415c9648dd11e8a323c9298af51d76054c6f190991bda315c8cec191005646726f1d29f07de37bc82492c91ba2415c7a291ff20b9311694f83ef1bde2e948249057259237447a28c8f20ba494c5898df51d2a3aec7a7911d07122c9c5928c45253e0fbc6f78ba520924b246e88dbf20d6314488b90571e8a3aec7a7911d20ba0e240a98761164e2c946f18f191a723d5494f83ef1bde2e9482492c91ba241ac6288f4f223a2c9c82e8389164a445c6f18f191a723ac47048e2302ce37dc6908cff1c623dba711ce0d18ad3d566f690691b4e3d52622d0f525f237b49838c57188a3c641af8f16a60f3d3c7068e08988b4a7c1f78def20924b246e88b131b7e37d474a8c4519e64c1c6e24c45a092445c285929f1d763e545d28f4f223a0fbc16b8e150136353c75891551b524bec6dd82b911e611848a752f9974a3d3c88e905d07122c9c592841913c23c627aacc5719fe3d52718ce3125f1378e8248ebb253e0fbc6f78ba525923ac47a7911d20ba0e248aa8b27164a02f41af89e118ae3c5c6f6893b19fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3c88e8df7197a4c1c70e903e988b2cbc6b18ba51e9e44746fb8ddd20da3f9462a8c4520d52cbe8248f4517762ddc6a78d63174a3d3c88e929f07de37bc6fa85f51bee41740a98b6d165e42dc892831926392cbe7a28b6d16ee353c59990491776455453f81d11af23bd467190c9058e4c547f14b33a0922e945998b2f083646f27a2cd631e8a2e947a7911d1bee38245e28d6120d6380465d8e0c9ac72e947a290491ac637446ca8e37176e33e45bb8d4f1e9e447494f83ef1bde45547988b27001e34545bb8d4f164e003c7568f3120922edc7e98c4b1092445268acd15197a4be46f6919d25f641ec36c8c4a964f41245db8cf9174a2ccc59792191d1e46f628e91bc9e630e1c717800f20922edc67c915524323a3c28e90129897312c7a28df71bba2dfc5c292c498974a7c1f78def1bea17d47a28bc51aa637dc6ee906d1f22312a5bbcba51e9e37dc57b8b771e622c9c7a78ba515ee3cc494f83ef1bde37d42fa8df7224e438470091250eee20048248bbb22aa2dbc5a891ab1ee244b4296873514fe44f48094b279fca41ac7008d159e8a37dc6ee906d1fce2f1468a904924e2439c89550e1a0923d148709127109241247a78ba515ee447494f83ef1bde37d42fa905d07122c9c5928d951c6e2f2c78b8cb121d236c2870cdd11ac743846b151279e9e2e9457b8f311e8a412488e929f07de37bc6fa85f51bee41741c48b27164a2f146b08edd20d638dc6e88e0117963c5c6198cb113c236c46f68a2521d12f2e8248bb71f2a33ec5d28f4f223a4a7c1f78def0d02234c6f68bcb1c293cc65d28f4f223a41741c48b27164a32ec05e8f30988b387465d8e0096ef2e947a7911d20ba0e245938b25197a2dda7a2cdf71bba3d145638c45224e47ec7a78e0915e632645948af319322cac5568df71bba3d145638c45224e47ec6e88d951c6e4214824929f07de37bc6fa85f520ba1d847b38afd193237dc6ee8ad5234e454257ecdb121d228946f6827916223bea7b3caf319322cac556905d0ec22c447b34b299c1a3802579cba51bee37747a28ac7188a449c8fd8dd1253e0fbc6f78df50bea3d3c88e8af3196236c48248b2915fa44945db908519f609c413d8d9b001e29ec81d8de921d633245b5cb6b16d20972579caf31e8a37dc94f83ef1bde37d42fa8b2915fa449482e8761155a29d45958efa95e741745798af524a52cae6fb8ddd1e8a2b1c622912723f641245db8dd1210a33ec94f83ef1bde37d42fa905d0d8e2cac5938d17153a2a7c7978db11b6609ec6cd800f14f640ec6f4825d21d62dac6644afd974a37dc6ee8f45158e31148938f4f223a41740a9876115de32ec5849253212e2bf454f8a751df52ca65d28df71bba3d145638c45224e47ec6e88d951c6e3e547a7911d253e0fbc82e82b11c122ca45928e59174a37dc6ee8f45158e311489391fb1ba2365471b8f952092421467d8f4f223a4a7c1f78def1bea17d48aa8d3924fe2e946fb8ddd1e8a2b1c622912723f642147a7911d1c1235745128e01197638326aecdf71bba3d145638c45224e47ec8428f4f1c1235745bc885b1c5e2e747068e0096f3357469c8ba51bee37747a28ac7188a449c8fd8dd11b2a38dc7ca9049210a33ec7a7911d253e0fbc6f78df50bea41743638b2b164e39d45bc8b41220238545b98d1b0a823704194804b239636c48948f2f1d9e30f468f88871a4a2dac5b49125176e411c8d84b79a09233ec94f83ef20ba0ac45948b251cea3cd45bc8e14a4ff37b434085230046127c6a78dc11c2a334493f9125176e4c5c6588db100963d2c1a48de71af248647479060a62f2e946fb8ddd1e8a2b1c622912723f63744824908519f63d3c88e929f07de37bc6fa85f520ba0e243638b2b164e2c947988d491d72003c53d903b18e63d2c68d8b75009633246d88b6b16d23cbc7678d1f1a4a097272cce591c2a4c5c6fb8ddd1e8a2b1c622912723f637446ca8e372092421467d929f07de37bc5db8adb20922edc5d28df71bba3d145638c45224e47ec6e8908519f62ef47a7911d253e0fbc6f78df50bea41741c48b27164a3c648248bb7210a33ec788827b1b3635049434f11a0ba03941a88f109e3336c46588f191e2e35046a48eb9001e1cc471790cb22c6352a56dcbcb1bd94c5e7008cbb1c192f2e8ce8a2517963dba93fcba51e9e447482e815324fd2e768248bb7233a2e726aecd39174a37dc6ee8f45158e311489391fb1ba2365471b8f952092421467d8f4f223a4a7c1f78def1bea17d465d8cb1224a36c45db919d173a38bc42d8e751682385402585411b8131166228c9920ba3d1454b91ff1ab936964d990b8952f2a5c6d28c4d262d35768248f45174a37dc94f83ef1bde37d42fa8f4f223a311465d9125176e32c48428ded233a28947b7873d1aba37448748db0988b38745888c449c3b323c70e905c988b2aa47a28df71bba384482e8761030a2b72842cf45174a3d3c88e8df71bba417411c87611a2a32f48428c8f1552320c9298af5162638442c48c44a10b2e947a7911d1e8a345465e8df71bba2b1c824929f07de37bc6fa85f520ba0e243638b2b164e2c9489391fb1ba2365471b908515b644945db8b3706f23cbc7678d1f1a4a4a148508b8d20f12cde7a28d1520922e946fb929f07de37bc6fa85f51bba2b1c8938adb224a2edc84291fb1ba2) (ReplayFast.packedGroup 6 0x342471b8a97261634147b28d951ba14c2e82e8d0910022ed498592f5160e36d46ca8dd11b7e3d9461681f521ea37148c983531d5d2cc65da8cb5196643d497a914d166136d66fb8db4985b320c9858c2d25e93aee6268ebaa3571ddc8d55009a0123f546e18dc8989b41746cc9111152e200471b8c8f176a2ac46268b7b21ce060463592f522d206045da81d11af241248445169a2d21ddc5ac90f520220b3c8248c65001e40ec12e8af116163f1a626d15520ba3d3c7f791111c6e366454b907724e24bd462690f5190632e48f38d951ba236fc74f8d39156240445b78bb5220a366c7568dcb263a0c643019049245612f40038e35216e4b447188d4122c238ec7539279100e371271ad05d1a522ac46308dcf07de38d46d58b149b373fbc0078d9b1b8a49e486291f31f56106c8b05049a3763c828f9c51d22c143160079229262a33948628faa989b4b2c6ca8dd09b3336648888c4d178a47cc8248e37160a41748f99111189a2f145548c8f151644145d28c1f222238dc6268bc5155247cc8248b0d25ba326c97981851dfd326e60f8df720ba4c1c65b8c991936444454b8edd1b5e38bc6478e37189a2f1455491f320922c34981873d248634e496e8f9f19ae2ec483b8b711e6618949248cff197e2a2c68e91052136325435a813f1c5236546e88dbf25ca45bc60f930716ee16344de8eff1bf22bac78f516f9f8e2bc48b78fdd20b637e45ff8dfb167e3562582d2f5160a3bba6cccd991d754b765bd8f651b2a3742921d111152e3b746d78e2f10b624ec67f8c4d178a2c348f990491c6e490c5bd8f651b2a3742921cdf71c6e2a5c83b8ccf1e921b4c6e28cab2486424a64acdf72126426c65b8e3120b60d6c2cb90f6a3e731345e28e371b323aec20884931b7e36546e84d999c6e2a5c76e8d271b3244446268bc5155238dc54b8edd1b2a47cc6e88181166639fa8f9cc1f20ba33ec5d98eb5001e40ec5e28b091552323c6ca8dd123e6325464c8cad1f62371453a82cf06a63bec7e38d1725b947ce82e8bc516122aa46478a8b259a36fc5898c8723e63ec26ccd2f51b3239e483b51f3859e412a824d05d1552321c7de87ed1f613b768888c4d1c6e2f145548d951ba23b7482e91111c6e36546e88ad11bc93b765998e7ea223444471b8edc9c6330a47188c29167641248e44e319c8a300c6fd52a5927633fc71892a4985730ac8f950b1a0ba2aa44fa8c8721614b2e5e08777259633ec73d8d1920d6333c68e8bb3232620045d68735002a3ab46098ddb18e63eac6d08b6125014b3660f905d1562323c5628bc5259a2c247d88add193a163482c8fc8a093301c6fd4b33983e2c440c28adc9b4b2dc46698da497172e2c82e4d4f956641728c7cc011bb130266ee8e61158e3022600cc011aa931ae5898c6aa2df41740078af121b23f745ff8fab167a3db48b7918e9c3b2dfc5be8fd8984b201c6124cd596e633545bf8fd8a24b342c7954f4587124172597c8a720b92dde4ce905ca60f0ac482e4d6381ca41726fbca1720b94476363905c9e9f054c82e4fef8472417260fc76120b92dd65b98b751e91372e2788e429d0f069452789c096ab41ac5e08d61263a2f12721cb6f1c8530b66168b0723713fc62168181138136de3128db6a18b2ffc5b8840d218944be8b2800f1b3543465db8cf919ae43443128bb71bb644bc5db8cf91a0a335c39e8e2f001e3db47f88fe316e23cca897d0ed225e2d5452e897325023a1a868c387225e25cc8688d0517f22fcc5b88dcaa1a30dec73191cf24513fc6717800f0c1a48a27b6c68322cd33c6717800f0e7a342c67882711cb9344e689800f1afd36465dc8d0111ba364483d8b691fb21cf263ed0e71cc149e664180ff1b794bae58692eaa40f322c554920697532ea45e2515382ce2dc466792ed22a61f8c93c8c7ca20333ec8808b410a0a44b2749ccfb241d2d1e5888b21168d4aa6835912d1ac2333c954929ca1772dc485d4e0ba24245426c4ccb7161a330c56f8d88999333245b98f3499933ab46648b6796ce2da47b85197a392465c70552fb976633e497d800f245135466018c071aaa35427cfcb4b169234147cf4b399bea17d2600cc011ab12e965d28a17197e2c845878c35213a3f1c0f590d9167146ee5d291ba9c173a4c7054b05974a2c128e4d1c91c15491e5d2924695ef2bdc70551cf974a473a913cba5244d35665d28d589c8b39147054d519aa2382a7e6cba51f9941665d29058963b2e9458e4dd9974a37627e7cba51f9d463e5d28b38a1ef43dc7054c29974a30a27efcccf1fbd45be8b78ebaa40b02449024cf18c1a2ecc8454b1999e22c62661ccb7161a42728ebc6451986475a637d17519fa29ec63c8c6ea1f3382c87c8c2b1c7631827d2ccd7176e3e926fccdf91eda463a74ec4f11d39316e5d88c5a9c172e94705508da2362f547f14a89974a2a248468ff113ad30b665c8c83191e2a345448cbf185a4c2484689d721a2307c7f74ba5974a3d3c88e929f07de37bc6fa85f51bee41740a98d63260e2ddc5978f451ac62e947a7911d253e0fbc6f78df50bea37dc82e8153216e3804892906b1eca29043bb8fe5197a38725bbcb2f16ee353c59990491e8a2eec5a48b4b1482311475c800f0e6229ec7568fdb18e64b842828b4111c23a02983d12519762c2c05e90a6988b31145978d63174a)) (q (ReplayFast.packedGroup 6 0x2f145d68cc38926330c61a8027231d32568358d6123262f1473f8c1f0fd2315c9648b0d192a2ba497e4d7595d2426a8f0c6d30d6a3d225d6ce951eba4bd25d7ccd917fa2eba8c9ca8b225a2f043bb8d19199e34745a5906b176a20048c98bad23c21cd453f80151d5a35d420690d51bb6400463990871fc63f1c7868d031b422d8c5b0926317363f7c18e8d0d046e3ea47f0526396c2498c61084169e1b2f045458df51e1a2ed48968d1d1a3241ac5d687e3136601448c98015205a29fc7e38c731bda1ddc5b68ccf1a0a3c9c4f18da119c2329c7ee8af118813f1e545912d1782464c53f8d1d176a34648358bad002a31cc0288df51e1a37b43bb8b6d199e341479a8ce1194e3f745788c41978229045588c8f227241a47cdd2c918ad3c368968bc10eee346468e906b176a464c5d68f0d002a0cc469c8c7316822d8c7cd4f0d978244b46f5877716da346468e8d05169641ac5da880123262eb48f0873514fe07447568d3b081a014419890d51bb640048438fe31e1a3f8c5e08a411562323c8838cd91fba2bc459091391d2a4bd45858c411f8e0fbc64f8c9d1caa3852786cfe1149e0bc47ea81a51f36105c35a859b17363c347ef4d998ff2366482d4e5580223952545ce7f20d62f045208c8f1516441c7f28d9718ae4b2465a88c715622e92843cc07210e3e326cbcdf51b2e2f04520906b1fca320c73f8cb91d3e2f0452092011bda2f042fe84f114822ac469c8cb919062ed472180151c362c2c9414d97a0d63f9473f8d61178229045e28d9723d24c2a7cdcbb50bfa13c47cd8dca997732ec65b930a9e5721a42b48f291e561fdc7254cd599aa2e145c18f5699ab4b145bf8b7d1ead31be5568f049b17343466c8bbb1c66003c717873119fa2ef452e8d8b109246046378e5d0e9a335263ecb4b169233e463e92711b16387c7d04f039a1a3c0a855cbc11482369c6a78dbe96ab41ac6b08bc516de2d52635c5f51f3f391c6ee4fdf96962d247ed8f9f1fbd31be3418c6ea2af2904836893b151a3ec464c8c83190e455c8ec910a997f32fc74a8c6a954b437c9628b11155a06145998f050cf645426ccc1eb10e6463a5c5cb8b1b313d3e7a78aa5215537de6fb92eaa40f481c82e4c1f983e2ea25a3cb2f168d42de7a790b69c17382c82e4d899bee362278ecb771e39330e6fb8cc2974b2e9482e4adf9bee2b7a8facdf723e942667a79098a3af475c82e5205a40a4172968cf4f25a137966f2905c9b8337047ca523da47a4172684cd0920b92eae5d5905ca39b4c1c8e64d639e9e42da559cab320b92aae555905c98d3358c63452e99e9e4ba2834cf4f20d147666fb8c1f23b1446688c905ca037406c82e51e9a3d24172737cdf71cdd2b9e5978ae6a05340a482e50919e9e42428c5d18b20b92b267f78ac8a28b307c8a25187983e461a8d9d1b320b94b4e969905ca4bb37dc92e5283a50641726decfef1b7947fe8ff905ca403480482e4ff5983e3fd28bbcfef22ed49be6fb926ea27f307c89f5251a4a24172906d20d20b948fe91f905ca2fb3d3c8be51fd9fde47f28a0cf4f22813ec67d8905ca243448482e4fbd9f7a417270ace151f2930d66fb8c349c9339247ca4ded9bda366274fcfef1d3d3f467e8905c9f8f3f1c82e4ebf9fde3afa56ecc1f15b93b267a78ec89ef73fbc7bd50a99e9e42a2853cf4f214d42766fb909ca13737dc84d4f5d9e9e426284bcf4f212d3d7e7f78f5e9e8b3d147ae50959bee4252849cdf7212530ce7a28c32a23b44747964e55a60e3952792cb771e493b167f78ec49e473fbc7914f179e8a3c5a78acd631e293c4e6b18f129c6f2cbc0804a97965e162a784cb771e113c1e5bb8f069e0b307c7824f019ac63c026d6cb2f1b593aee59787ea9df7307c77d4da7983e369a5a1cb2f0b162d0c24b4f978e223e5a985ce9525e94bf660f92fc9f2b3e546cc4c2d99fe24ec0bd873d1b422d848764d999b322dbc6168df71b324c2c6928ebb152e38dc5988cf31a46444471b8a971d763664693825125ea2c1c6cf91b89a4f37dc6cc8b6f2616349475d8a971c6e2cc44008d27176a3dc439a900120ee2b447578df7173201945b78bb510023dc475685dd1a4a2cc48298ec725ea2c1c84a8db51b8a352418c83051f0a12348cb4dc5a0b6371459d8873231d3abe8ad8d951ba141de83b9087167a3abc87a905325b64bd43f18b07212a36d482d81eb231d33ce58790929b8b423453f530b9d7644446478d99152e38dc598930b15e22ac489cd05d197e2c3c89c4c2d9e9e44446cc8ebb152e38dc6168dc510022ed47b880151b0633cc54b90f11b3133ce87a8cf325ea2a249844cf399e6362a878d1e121e241da757c8c7137236fc6ca8dd0966332ac5988dc4a6174c2c6cc8a97100238dc757905b229a0c64882514d9e9e3aec54b8e371a3e189497a8b07212d44165da8d1904ba2dbc6ed87351b3e2d52757ceaf1b32444454b8e371d7644148a6518f9aa2463a8a6d14d149e38ea8a6d05d161e20046478a8b176a09745588b6f1bb61cd46ca8ba51ba246e47b8518fa31e37ea8dcc77721ea456c64191b89d5f36648888a97100238dc75d8bb51b8a0d4c12e8b6f1bb61cd47b88c2d9e9e09443bb92f521ea2a2498451e18eee464c66791e100294c2e71b8a971d7636649858cb5196643d472992f4a61741746cc8ebb2222) (ReplayFast.packedGroup 6 0x29ec639837b20d6358485c8bc5178229047b290b10a0a10b40b38ad31faa38ec82d4e319c62391428e905aa1732f0485c85fd148249d47b28aaf151644b40c0906b25963f944008bbb253e0fbc5de8b6f21061cd453f801503a23ab48028e1b1af231946bf8ce119c6339467e8f33205235cc5208aaf1906453c15e8f5b1a76304c7de8fe3012235ea814ce1516a24584048902896a3147420d8fe29af72cf491e50b99782290483592cb1fca4a7c1f78def171549d65e0906b25963f9494f83ef1bde49d42fe8ded178248045205275959e36fc5b6906b25963f945458bbb253e0fbc5de8bc124ea29fc0e88ead1af242e45e08b6d24ea07446bc87351af629fc5678dbf20d64b2c7f2880115162eec94f83ef177a34ec5a88bc116da49d40e88ead10022a2c5dd931517822db493a87351af6200494f83ef17aa43145fb8bf51a6237bc29d86951bda39240928f80a18b1f8c88d5315a62a43146988d3b0e6a35ec0e8929f07de37bc5458bc11826303459e8c19182e1a0c91e86951c923df429d81251bd92d465a88bf517ee300c6038f3319c2483c6a48ceb1bde03fc78e8f07138634f41628ded1dd23922675c7e321192d4669d8ead03a22b3c6df906b25963f9494f83ef15164c545a88d491826303459e8683247a3c740848da51c2942e685c8ce319d6334c9078e8f1e6638546a48fe30a3a458407f84d70212188c7844b519d5a2a2c5dd90c4a47b416c718923d231d4c566bc82c7181a106c98a52cb95164b2c5e0877715162d448964a8b951637bc94f83eea4eb20045da8f709f63321c7d850bb8fc642ea8c9cccf1a061ad479a4a8b9516464c8359275220e3f94654906b1516464c93a91071fca35845e08d6b1bca2f145678bab1b7d32a66548deca20f416c8838c6107de34848358d611bea17d47238bc11482394c5e290b11eca34b46f68bc1148241ac6b08e53178a42c46d7873d1b7e2b449544d2d978234b4877905ca4eb2a2c5e086251762441c8c98c6107de41ac6b08a4124ea37b468e912d229249d46548deca2933f947298505178a45249038cd11c2934765e08a4120d649249008fe4a4eb2a2c5e08625176241ac6b08d6b178a49d456792491b7e2eac7f25275951641ac5e0912d1bca3f9440f92749bcb44b45688bc1151635ac5208d1d1bc9464e545906b1782464c73f8bc1148239545e08a411a3a41ac6b08ab119162a2c5e0850b2326247c68c8bb916aa3a744358e3a9d3b2dbc5dc8e9d19be3aca645cbc51666379272ad2011bd939fe7f28cff127639fc40f92ed24ea44b273fcbc1148241ac6b08e7f178a24ec67f8ded240e36bc717885b18b2385494f83ee9cff394c5e04ca9978248045204d6b900235aa8c9d19315162f04520906b195244b473f8dcd100235ac7f292011bd939fe5458bc1195239fc5208ab120d635845998bc499532f04520906b1ac22dec7b290b1240a2f147298fe49ad718945b78d6b19be4a96128862517623acc6e552a9a25a333c67f8bb116e2341473f8abb1a42335c5e08a41255237ac95290c91cba385469c8d3b1952322c72a4eb399ae29fc7998eb2a327371c5e78e3a95172a2c8c98d091a6a34e48c98bc114822a2c5bd8f65190e41ac6948bc114822a2c5bd8f65190e34d45e08a41231644846f6890d1c2a4a7c1f74d299fca32e4791809122c1342662b92c922c22f045208b7b1a123d9269acd351bda2f045208a8b16f63d94643918a9a6b2a2c69a919309e22f042fe84ad14822dec7b28c87155e41ac7d88d29210600546398e1b1db62d6c79c8fe517ce481488d4d35a3262a2c5bd8f6520d635845e08a41178a42c48b05193978229045458b7b1eca321c8358d612326462c6f68d35178229045458b7b1eca321c6fa91191d2a4bd48c58ded23262abc8358d6102ce207c569885b02f63ab47078fd71ae63ddc8a78bc51f3644847d892831c2a34a465d83ef1e7642bc87c4d359fca4b4c5e29121095a17f45b790831a6a1cd453f90051ae6453c70a929f07dd44665458b7b1eca464c5e08a4120d6358488c8bc522b62acc6f6515b96de2f042568b7b1eca2b4488385fd210634d439a8a7f002a40146b98c73229e2b4c8ad920d1c2a30ac1f75119978229045458b7b22323d928c9cbc11482247c6a78dec95172a2c5e08e7f20d635848c98bc51f36461c6f6816721aa44b46fa85f522a641ac6b09193178a3e6c5e08a411cfe37d46618a8b178239fc8358d6123262f147cd91871bda44b48f19145183e2b628a2ca8b1cfe41ac6b09193178a2f047cd91871bda1ad46818167225a333c6fa85f518ae4b242498df7228a36c436983531529330e7188cbb19863a5496692f4a2a7454c62b92c9092637dc8a28db119ea1b4c1a992ed1929454e5e08a4120d635845e28aa9183e2b7482d8d3122a52a567a4885b152a392494f83ee992b2a2c5e08e7f20d635848c98bc51f36461c6f68167225a333c8838c6120b60fbc64a8e490d6a2a5495850d5a0d635848c98bc51f3639fc86a8a8b20d6358473f9193178a3e6c6a08bc115d2315c6fa85f5259237dc6d88cf5225a059c5d6906b1ac2464c5e28a8b225a39fc5e0863123c6446c60f87e918ae4b2458687f91aea4bf25d6d2ed192a416c5d68e30a1ab461c6f64ae9978229048358d6125993e6e5868b091f352eb665d906b1ac2))) (q (q (ReplayFast.packedGroup 6 0x1cc453d8e2f18f2496c7538abb1a7248045634d9199fa2ecc5de8d9116de45448ba4f6f9ede458466b8cfd176633546a08bbd2102003c3988e511c5e2b0483d91552086362c7d04f6f9bde35045d98cfd235e335c6fa85f519aa46846ef8bbd178a3dbc6f68afb22aa45847238ddd154a38cc182800f0e6229ec63c8ea696e72dcc63e91cf1e412dce8368c7d1bde2ecc6fa85f519fa33545b98b5ea237446c82d8bd51bf5300e6018c07239139e666b800f0e6238bc8cc8ac11cf12dce5b9903712e6297471d8dcea06f2dbc5d98cfd177a454490c4b7396e625cc52e8e3b1b9d2dce6f78a8d1cda3dbc6f68cf11bea17d45d98cfd19aa377c5e28cd723422ef48d78afb1dd62dcc6f78ac51bda09e45568cd71c5e40dc83d8ccd19a238544c78f0115422c4477d4b73801e486272ecac51a72042472e4fa197a234347d68bfb23312aee6f78df50bea3e8455d4d9196de335c67e8bb30db241ec6c88b7325bd454666b800f0e623c0c7178f331582410a72ecf291a1e385257dcac5240e48046a78e1519a23152781cbfd1e0533466878cd115f639742b44f6f976633f466a8f6f11ba45447178ac1158a335c5d98cfd19aa2ef48908e1522fe343c8218f2b17e646628a8c00f24313dbe5d98f6f154a45446ee4e619f2e39827b7c8dd19ae33f45de8f6f0d6a289439e8e2f1c3e388442d800f16c638cc5f18bf317fe4b0c5ff8bfd17e628945a4834912ea3f847f184c103222fb45f88f6f070e376c6a686f7216a2d02961c73d1ede064446e911b1cc635649288c289f43391c6ee506da0da3e84961503d9bb2301c81e8d549f433e846d48e8718f93e867d08d79156646ec7904ab398fa33f49144e879bde2b140c08bb31a82290467e8e87211637b453d920118f244845598b391c2a31546878afa9d4f3ca47538d0b1a1a3f8c2d690429b5331f48e78f20a58741b46a08bb3258641ac6f78bb320da35046fa85f50302391c7008cf91b5238bc0078eb4a58737bc6fa85f51be22d7c71792c2a0db37bc8368b4b16922ecc89d8ad11a922c2c5908ae71d762a5c6f68d431a62390c39a81d11bb6403c6bc8ff11afe347c6538ec8a27741b489d8d4916162afc9134ad19bde37d42fa8ad11c8e3772568cdef176629045688df11f423ab46bc8dcb1d2637b4900912a95a337bc5b7880117662904568818118ca46ac0078ead1b9637b49008ab3221544ee6f78df50bea44ec7238ddca27737bc6e88a411bea17d489d8ded258a31f467e8e86a58b3e849628d7916122c647ae8cad1b6144ee8c58ab3193244ec5f290989d0f10b40c08bb32116003c81d8f8d14f631e41bd87311f2e410c52786311d0e3fc48ae8beb224931f66148f20a0db41ac6f78df50bea41b463e8e471c0141b68358def176629046fa85f520da3c4a73ccbf32085489e790922722c13c4e6f78bb3148237d42fa8f131bde41ac6fa85f51c8e3802836cd49168e2f146ef81811c8e3774700906d19f2189473c8fe7240237b48508e2f001e3ad2789ccf90c4a3c4c6f891a11c5e36bc85090e71bd93c4e6f7862519f22ecc5208df50bea060473c908b001e38bc72390a11bba37b483690e7a4022acc62a4c7d9bde37d42fa8c7d21ce377a546cdef151939b67368def9bde2b1694f83ee98cb06046324e619a1a3cae3988cfd163245d47954abd89262af28fecf05157b10447084c6f927e1c0c6374cd5a2f61cc477a4ac3958641b47c88cd4a33338745f191991fb5335666a8185155a3c1456e8abca1e73dbc6db8abaa40b26e470850dfa40a437a55ec67b1c2136566ca8dd0a2a3454494f83ef1bde37d28a8c5f51c8d2a365468df50be92a365618e471bb92b0e5618a8d157a4542736d0f31cd92afe5908623152d3bb613d8eeca40b48148a84ac7a0da3e445208ac7157e3bac902915101fe47f255dd06d23ba3f9c7f28abb1cc2384a55fcabf158a454278acf1509063c4a66ec707255633dc37b8cdd18492fa683d8be920fd3e865a48fa099b333646bc873117ba49545f18fa196963e8292acbdf24a942e653d8de9001e40ec6bc81a50e0e35348758fa096732ce48364bc19bea17d47238ddd20d935865d98cf912ce4282678ccf11c8e17d46fa8def253e0fba678cf911bba41b259ccb391bb93d266ef8bc496c72dd47ce8fa116c6333c7a44e21944a3dbc7108f3696072c0c83d52df977a33c496f4dd19ba241aa59ccb391c8d41ae8358d611782290485c8bc516223d945678dbf1fea2a2c5d9929f07de37bc5e08a4120d6358485c8bc51eca2b3c6df8da71bda059c8718aa9231e2cb458f8d49167e3ae453d8c732202464c40f923c963f2c7c6678b711bd6432470a8d3b198e3f428c7caa921c63d948c7929f07de37bc5e08a4120d6358485c8bc51eca2b3c6df8da71bda059c5458cfb25d9463e82d918f167a44f48464ff59fca3fd48d94aa99eca2b3c6df906b1ac242e45e28b1117822904554870315b9438e5458bc1253e0fbc6f78a4120d6358485c8bc51eca2b3c6df8da71bda059c66790e319f605ec39884d9185a440473a919324524a2469c8a35103e38546a48f0b1b822cec718929f07de37bc6fa85f5216e331462b8cb11b6138c671887030fd2122c7924cb199621ed478b4f659eca41ac6b090b9178a4a7c1f78def1782290485592d31bda3f948968a8b1de6) (ReplayFast.packedGroup 6 0x2bbc7918fcf1ef53c0e8638abb1e06377a7bdceeb25d22a8c6d88f7b19ee321470a8f299a1e3ca439d80070ad240ec80a90ea9a07340c6648f350e764792599ca41166637d48638b0715de41b465f8fcf956241645908fc8963b2c748bc8fce95bb2bbc89c90d91f992cce8368dd0a18f33c483690c716662d7c56e8df51b2a3a546a48d4f1a0237d46ca8e9522da35245878b6a9a9f30a46018f411a9d2b766fa906d1666365474a8b5f218e35246ef8f49161a37d42fa8e471bba2af456e909d213637b46538cab1a4a36c45d8827b21421cf473b8386a4b7212470f925a9e8335047a08ded161e38da5b5cdf50bea391c6ee8bb91ec22aec4248e1e9ec332d4902909ca2db45b45878d491ec139de73b8ddb21d743ac5b58fd89c3f38bc6c18e1f10b600545b34b33a18e2ccc83691d51ba230a45e08c0314822ac46478b4b169235245d8862518aa1cf41c38fdb1bb610b457886251762142c60b4af195e237b271bcb210f2e2a5a578cb0f164244e43cb8af11c6e350c20b4c55976229046d78c551bda3d046db51d5a3aa37427b0cb211a82237454b87971bd947565a48b4b1a02290459c91810e7a3f6c2168e2f10b60e1c6ed8e770c4a2ec45588c8f1a9237d42fa91d5127614147b08db1195642528eacb49169634045208b3923021cf47ed83870c4a2ec462a8ded0a16305a84acb0f227242545788d2504b93d861a58f611242475260bc42d1bb629045588c8f22722bc420b825d182e2e5480451818c4a2ec45208daf214231546f64b339bea17d47238e00a18f41b46fa90c71b2a2d7c74a8b33230237d48368d951d2a3c8481e8d4111ba37b46ec8b0f16421e5c54b8b43203140f66788df51e4241b46ca8e951bea17d47238ddd207a34045dc8b0f24ba38bc6c18e1f10b600548928db1195643ec9028abb10922d9a8c0cc29180646046a08f411cd946065af8d4f9bea17d47238ddd177230d455d8cff1092496c7178d831c3e216c00a8b66986b2c3c65a9205186a353c84e516d9bea17d47238ddd1a022ee492d916d20f6460455d8d1f0db236c465a92051bda480477583791592324c64091fd22394496717873b070e39dc39e8d0122f6449287dcb0f1bb230d480c909ca4bb37d42fa8e471bba2ee492d907b23022aec36c8db11bda4804775920524ba2b240fa90faa40b231c90250fb990238425b3cb6721f63e7280cc1eb180147f60fa8e109667431c6ef81851bea41b46ca8e951bbe17d47238ddd1e922c3459991fc95bb2c3413c8add04f22c3480c4add95ba38428bdcbb11a02335c8c0873d1c5e1cec8bd4ddf99e237d42fa8bc51bbe354c7c1501988223c127a4ccf11bea17d45588aad20323d22892cfe1100e3374892517ba2f634345fe92ab2332341c7f15125a24a3f8a863d06d218d39b66f68b210f2e2c3c5a18a971a9f07ac87b4c55a402353c62a50c794822ac46478dd12272416473690c6a0db31f46d4906d16e633649148b0920da2dcc66c8cf11a8237d42fa8cfd176647fc55d8cb91cc2391c6ee8b0b2122347c6f485cd09b638546e391211d7e437a6f4cde925d23bac8908e151a1e3ca490b8006a45310fc6f64f239a7217347918c851c292c268368b7319b235046fa85f519fa2ecc66a8ddf178a2c249148b7319e237d42fa906d19fa2ecc66a8ddf19b237d42fa8bc51e062aec35a8d411cc2373c84b8cad215236c284bcdf50bea391c6ee8bc5155a2c2457790971a3e37a49748eeb259a38445898fb1190e0b3c82552299bda45547238ddd155a09e47828add1c22384c914867b0ef63f94007873114f6458463c83051d4d3c0e5848df50bea391c6ee8ac2a15337a43838e3a99b333646f68cf1215237d42fa8cfd176633545de8f03176633f46fa85f5197248048be8eeb1e9e221c55191551e2a45dc6d98d39075a270c70a908b1b82458468787311aca0c646c78fe29e072aec7498f031b9e38ec5858b210f2e4b445a18cad1e4236cc6d88dd92172355266cd0a9176647fc55d8cb925a139865e78e60a3ff33f4749832d0d6a003c53d8c73199142a66788df50bea33f45d98cd51bbe2f145848f5d193242a48ff8df50bea33f45d98cd51bbe2f145848f5d19722aec65690a91a3e2ef435a8db31bd2422c66c86311c76373a8ffcded155a47fc13c8eeb153e3bea6f4cbb319fa36cc6d8908b001e1cc453d903b1bd231e48758ea71fb22da472f4ac7a402270c5634b399bde2ce25e0cdef178140d66f790349b834a7c6e0504b9cda412a7e4ce6d1f91415e6f790569ba337bc9648dd0a0d739bc83550db9cda436a86cce6d21b138565628e149b3b2a346ce4df59bde37d2700ce0120d539265628e489bdb37bc6f64eeb9cda2a347754db19b6237427dcce6d151a3ee26d9cdb31ba12d7e6f7906b1bea17d47238e0096e731f45b9906d16be473c7904b5f9bde33f45d98df50bea33547b78b5ea2a3335c67e8bb319aa2ef46868bfd233245427b7cdef1a8237d42fa8f6f235e36447cf8def22aa37b48ba91c71bde335c67e8bb319aa2ef4685915123322fec7f08e7915823a4c7178abb0e7639745c551c79e4237648e38d58a35f37bc5628f6f1a822ecc67e91af19ae37d42fa8cd51bbe2ef45e28b11155a31bc55d8cd11c2a391c5558ddd1666382a5c5cb8b158d454639e8ac11e5545d667e9175001e)) (q (ReplayFast.packedGroup 6 0x9e489f4c6b9bea31ac708503596fa40d46ce85f523423e42667cd95199e42ea7f3cdd11fce37d42fa8e471c0236bc67f8e2f18ce37445878d95159e37446fa85f51c8e3f9c7008daf1c5e216c3128bb1249224ec6ee8ccf22ae2f148728d9915be32ac71f8db098cf37b47908b0f159e3744633885b14822ac464791931f72436c89c51579ba238046d78e2f10b633fc5208563156237748ab92071c2a3c1462c9160a32736546e88167199e37d42fa9192996f3d246144f059ba2219c2878f049b3336646e85193a32632dc6558c2923c236c28c9cdd11b2a2b7c7a4919318513f9e5678dd1148237d42fa91a11c8e37747008fe7159e37446ca8a411bea17d47238ddd2242385480d920119062f146f690e5118e36f46d88c5b23221cf27f3cfe7221647a45e24dd19ba22f047c84dd19b2a374494e912f1a8e3bac6fa85f516f636c458592e89a8f36546e891652242369470a4dd19ba22dec5208d471bda462c64c90689a8f351c6b18c7c9a8f351c6ca8c030c6233f4520912119a638526a3cd471b51334e4d98cd3057a17346878f529807300c71d91551b9d300e6b18c029b9f373c3348bfd19fa3e5c68687110e623cac8388f6d0c1a404a5bdcb7b16be4a746ca8cf91c3a1cf45d88f9d1ac2458c6f68ef51a8225cc6a487971b5a352463e92271e413e765be8b7f1b2a387439e9165001e40c47ce9017176e2fe47d39251176233e485084391d6949466f692511b2a33e48b2800f1eda29747d5860d22a1494660192511a921e5c4f08dad244e398a928cbb119f23bd2913d2270d0249446198b4518013bd66ca9165001e3bd294ecd9520ae4a725bdcdd11b2a2dec5208df50bea2ebc61f90d11bda48047f28e131b2a29048688ded24e237d42fa91a1187e48047f38da71789384e7098e471bb943466ca8d05187e2dc493890d119ae2ecc5208df50bea142c94c873d1b763ccc23092fb1fc22f3c0c882f11e6e34e46378e471bb931be6fa85f5234231bc5888c8318fa32f474f4b119fce2f1458881851b8e2bdc97e87e915d63c92637cacf21ca442c5e28b1118de45827f0ce3b18063f8482d802b1a5e4732601cc031852398a97dd2990e7a2d4497d4baf9bea17d47238e00976f36546828b71176e2ebc7d28bf31f4d2dee5bd8d94959f2b3c6ca4b7d96fa3652682cd051b292dfe5bf8d959b2a358c9024d95a40a36546ef8cf11e923f326efcdf50bea391c7004fcd9f9a377c8fa8b0f1bea17d47238ddd1ec22dac67f8abaa3eb33c47e68ddf161e37d42fa8e471bba481465b91f515be3d847088abb23ae3aa4600827b0b4a36c2678d20502163f346ef8cf11bea17d47238ddd177234649028cb7161e47d456f909d1ec2349470882551576446c67f88491c3e4454604925d0e6a46dc6ed8f8d1e813f365208ab1191e3f327a4c027031e30026efd2051bbe3d245208c8f1f99377e6ef810b1b113f3689c90d91f9936269028df50bea36247238ddc980330046ec4d959b2a3a546e88df11c5e2ce274acdf50bea391c7004d9596be37d46ca8e95243235245a38bb319f237d42fa8e471bba3a2490f8dcf0db2496c5d98d83002a3daa92dcd611c752d1e6f68b471bbe33e45d98cd724b633c49008f451dd5496e55d884924b6387c8768be91a262dbc5de8bb317fa2f7c92a91991d6a29fc52a8f7097d32fa471d8dcea43333c46fa85f51c8e37746ca8e9519f2481490c8ded16423a4c5b78abb240210645638eeb22c2420418c800f1d5a447c72489e118d12c866fa8d951d2a48646f68ddf04f248145908b1113c22d0c54b870d1639496e67c925a968f352490289e1168d487e36c84f116de2f3c0158669243e480c58183871b0621dc801801523da42b2744ce890056377c5d9920516222b0c87992270e7a3c8492892d71ab13a266ef8d4919f22ef45d98cd7240a351c5888b471586350455d90f3244e2894744873d1c5e36ec790925110b635646088be2a43333e466b921909e21b6466a8dcf2116358471d52199bbe37d42fa8e471bba33e45d99205164206145888ac31576289466a9219001e29ec7288e2f18e641ec6b08e751a823e9c70a8b43247e3542845cb6f177a2ecc39e8e2f1b76360c799800f002a422c8b38e831f5a25ac95e4cd5976633e466a8bbd19ae2f44015907b1fc61cf26f8cdf1001e33e45db81811d692ce659c9180a43f00ac90f4e9399f22edc7498849001e29ec6bc8ead18e62d9a7f1ce2f001e459c7f18bfb1a2246627a2d20513c237d42fa8cbd083230cc7a28d4519463d7c68d83791dda36c25f1cbe323323f646078b75121a4302901c669005613c436c9202a39b473470a518199f24602902cc7d1bea17d49028b331a92431c6598b071c8e377456f906b20da384412a924722c141b686392051bea41b465f8aef14822c1c7e75247a48e3c82902d06d1ba12cce63e8b33240a2af48638f5d1a8249bc5da86b5065a3dac63a8d02a4df10fc6f64f5d9bea431c8368d951d2a2c1c6598f5c957b37d42fa8e471bba431c8368d951d2a2c1c5778cbf1bbe3d2455e926f20b22c745918fc8a40b33c45998df50bea391c6ee90c720da365474a8b07196632fc55d9205212633a48a08d251e062ed461a8d411e46347c6fa85f524023bac9748aa31b6245dc7628cf71c2a34e47944f239bda347c6a08df50bea) (q (ReplayFast.packedGroup 4 0x429c88d87f91ba1446e88d843f1fcd446e88d88731ba1446e88d810b1ba1446e88d81eb1ba1446e88d8ded21ee0c648b284db1e8d30f65678c3d155a374465991d8959f2b745674c3da06a30f25becb7d199d3d267a48dd095bf37446598b0715bd429e7f38b071966429a62ecb7f18b945963f18d949e8f3d1c8b285dc96ff387453f4b7d95ba2df45bf9030987b2b745bf8c3c9c3b2b7470e8d94a2cb2b748b28d9495bb3f9c6e88a4115622b72583cfe7160e3742659cfe719663742690cd211fcf3f9c5af8fe71bea17d46828d951bea17d47f38dcd1c8e3802682cd051c8e38025afcb5f1ba233fc55d8cb5159e231c87d8b7f16fa36546e88bb522ca2a3c70e8a7f19fe2aec5678b6d1bea17d47238ddd22361fe45878f6096db37446ca8cb516da0c643f18da518ba42fc70a86d9191a3a7c3fa8dec959f2b3c6354cff9b2a387439e916510b618cc67f8ea9109209ec8894d059a0a36545678dd1148237d42fa8e471bba2db479092a51bda48048858b0f1b2a0944312880116da3aac6e88ca71a0232dc56f4fe79fce2d7c5bf8acf1ba237d42fa8bb1187a2f0481a8e4723ba2c346ee8cb51c2244fc46591d897632dfc5be8acf1ba236546fa85f519fe2ec470e873d187a2f047238f911bba313c7088b0d1bee36c413d90a11bda) (ReplayFast.packedGroup 1 0x5678adf1b32429c5678adf1e9230a461e8bb51a922dc46ca4d499a922df418c916518ba3d1c26d8add1a42332c70e89eaa14f30f45678adf1a92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080050000000000020450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080050000000000020450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  exact peel_all [8,34,46,58,66,77,100,102,106,113,160,162,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b56,b80,b81,b87,b93,b102,b120,b121]) rfl
