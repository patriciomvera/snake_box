import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4538781)) (leaf 86322065793051)) (.fork (.fork (leaf 53565813) (leaf 4465183)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 127007486189767)) (leaf 4522491)) (.fork (leaf 55761537) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 673482904471784551806394269704)) (leaf 48934106603603)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 4227381)) (leaf 681))) (.fork (.fork (.fork (leaf 476933612333) (leaf 85221748859011)) (leaf 599)) (.fork (leaf 473577759523) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 57596769)) (leaf 70926621122649)) (.fork (.fork (leaf 623) (leaf 89619258433539)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4563499) (leaf 767577834835439091427274276902)) (leaf 58383297)) (.fork (leaf 4227405) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1049828770395719859609753681960)) (leaf 58006419)) (.fork (leaf 134706081079523) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4391269) (leaf 53332287234073)) (leaf 4456945)) (.fork (leaf 57039645) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 136905775440055)) (leaf 615)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1158785629363652716749034913876)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42817151055) (leaf 14844950634499)) (leaf 141304224555201)) (.fork (leaf 4358441) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 95118293082253)) (leaf 4522397)) (.fork (leaf 64328477483107) (leaf 4424141))) (.fork (.fork (.fork (leaf 4571523) (leaf 1049843277800703140339202981928)) (leaf 140204444672231)) (.fork (leaf 4424105) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1158785629216065251710269030484)) (leaf 53778831)) (.fork (.fork (leaf 113811198697607) (leaf 1262776220732490710621275799678)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 435992208065) (leaf 445120127705)) (leaf 56892171)) (.fork (leaf 100617059360903) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 57072417)) (leaf 4325749)) (.fork (leaf 45636067449) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 58039191)) (leaf 54680061)) (.fork (leaf 807196751205662006868798095366) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 85218258280459)) (leaf 72019286728707)) (.fork (.fork (leaf 107211712913411) (leaf 125909316690019)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4506029) (leaf 438945358537)) (leaf 4210999)) (.fork (leaf 136904298930329) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 478275953455)) (leaf 124808194449539)) (.fork (.fork (leaf 575) (leaf 4407779)) (leaf 127008023109831))) (.fork (.fork (.fork (leaf 55941783) (leaf 56875785)) (leaf 70926889394241)) (.fork (leaf 30238247673863) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4292929)) (leaf 62129453998121)) (.fork (.fork (leaf 4210971) (leaf 1105924)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4292891)) (leaf 111610833232003)) (.fork (leaf 56482521) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4588003)) (leaf 4407783)) (.fork (leaf 57105189) (leaf 53401953))) (.fork (.fork (.fork (leaf 40132468775) (leaf 106115557138605)) (leaf 139104127393965)) (.fork (leaf 871577492225609516479488393248) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1005271996146404661023355322390)) (leaf 35737416605737)) (.fork (.fork (leaf 4292909) (leaf 713101823203226734181224775704)) (leaf 55827081))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4292989)) (leaf 140200686117039)) (.fork (leaf 128108608643271) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 140203773255855)) (leaf 57730333810761)) (.fork (leaf 44) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 23641312026627)) (leaf 455590388467)) (.fork (leaf 55530505150469) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53385567)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4276505) (leaf 4587999)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 70927023808609)) (leaf 250)) (.fork (leaf 132506789388457) (leaf 4342085)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 45099130993)) (leaf 45631544647683)) (.fork (leaf 4489725) (leaf 54483429))) (.fork (.fork (.fork (leaf 4440533) (leaf 643)) (leaf 4325655)) (.fork (leaf 68727329169461) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 48933972287513)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4424177) (leaf 464584073995)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1084509830141125496230477217846)) (leaf 51944013910)) (.fork (leaf 439213826761) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 931005867666333557035696324664)) (leaf 4227413)) (.fork (.fork (leaf 136905641205941) (leaf 56924943)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 577)) (leaf 4227333)) (.fork (leaf 4522457) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4424137)) (leaf 141304358985975)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 132507057823917)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 58384681) (leaf 822053844696854088489839919116)) (leaf 136905372803301)) (.fork (leaf 123709622509721) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4358523)) (leaf 69827243532351)) (.fork (leaf 139103322218653) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4538769) (leaf 68726792429613)) (leaf 136903762026697)) (.fork (leaf 48933703852101) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 96210421899279)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4276601) (leaf 455321920243)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 123709085556937)) (leaf 4358509)) (.fork (leaf 4588027) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 762606125262424593148619816980)) (leaf 66526426865737)) (.fork (leaf 4243795) (leaf 4440451))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 48934106112023)) (leaf 846815668756404478836625424406)) (.fork (leaf 841863304062539150880236142612) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 42280214599)) (leaf 57645927)) (.fork (.fork (leaf 100617059377319) (leaf 136904835899561)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 57285435) (leaf 58219437)) (leaf 55056939)) (.fork (leaf 140204578824383) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4522495)) (leaf 136904298930377)) (.fork (leaf 44535523123217) (leaf 4227345))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 693292363247137775041065943048)) (leaf 72018749874179)) (.fork (leaf 35737953558581) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 30 11 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 679)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 56548065) (leaf 836910939368709853920291733522)) (leaf 54335955))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4374835)) (leaf 822024830477183337389646970892)) (.fork (leaf 464449839883) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 132506789388489)) (leaf 40669405231)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4555257)) (leaf 55777923))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 46734412161093)) (leaf 871577492225609516479488393296)) (.fork (leaf 55073325) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 132506252353741)) (leaf 457066963705)) (.fork (.fork (leaf 461496689413) (leaf 123709085573321)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4424089)) (leaf 473443525411)) (.fork (leaf 132505178595533) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 139103322218709)) (leaf 140202833862815)) (.fork (leaf 141304358969569) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 443777786579)) (leaf 125909315919971)) (.fork (leaf 473846227747) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 42951385169)) (leaf 139100905971885)) (.fork (.fork (leaf 47834058006599) (leaf 57432909)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 56679153) (leaf 4555237)) (leaf 114912858317001)) (.fork (leaf 110511187435657) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 55531042054213)) (leaf 443509318355)) (.fork (leaf 4522451) (leaf 4374825))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 121510330736797)) (leaf 123710025162911)) (.fork (leaf 101716973494325) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904298930391)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 4473333)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 136904835915945)) (leaf 4596271)) (.fork (leaf 112711552868493) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 76424849481731)) (leaf 4276521)) (.fork (leaf 66527500738601) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 55614063) (leaf 4440525)) (leaf 767577834835439091427274276886)) (.fork (leaf 123709622493385) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4342021)) (leaf 4309265)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 140203907735783)) (leaf 57269049))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 118209782145159)) (leaf 4358525)) (.fork (leaf 31339638497305) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1188499817268455151218130681952)) (leaf 58384717)) (.fork (.fork (leaf 55528894341157) (leaf 109410601984131)) (leaf 140204310323415))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 139104664461493)) (leaf 123709890928845)) (.fork (leaf 583) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 123709622395033)) (leaf 99517413531813)) (.fork (.fork (leaf 53205321) (leaf 1129071441495734758279226654792)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4260137) (leaf 53221707)) (leaf 105015105904687)) (.fork (leaf 4506031) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 841863304062557166928214507588)) (leaf 4440573)) (.fork (leaf 14844279480323) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 86322064891931)) (leaf 67626341195803)) (.fork (leaf 48934106505241) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4571565)) (leaf 139103053652125)) (.fork (.fork (leaf 54663675) (leaf 135805726941411)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4538849)) (leaf 4358529)) (.fork (leaf 58384693) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1238016210762704572061983604852)) (leaf 4309253)) (.fork (leaf 990414902064898750246514917392) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 72018481422339)) (leaf 74225826193411)) (.fork (leaf 130) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 135805324288227)) (leaf 4506061)) (.fork (.fork (leaf 44535388905489) (leaf 85218258296859)) (leaf 5021748))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53331750395921)) (leaf 64328209031237)) (.fork (leaf 96218744217647) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 131403384938543)) (leaf 53332555767885)) (.fork (leaf 443643552467) (leaf 4571545))) (.fork (.fork (.fork (leaf 56122029) (leaf 4555261)) (leaf 132505178595473)) (.fork (leaf 455456154355) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 460154348287)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 130307497500845) (leaf 132506252353737)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4538837) (leaf 4489713)) (leaf 436126442177)) (.fork (leaf 4456905) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140204578824415)) (leaf 134705812644067)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 140204577906811)) (leaf 4211015))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1109271653573455062323789299776)) (leaf 56138415)) (.fork (leaf 48856629288) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 54712833)) (leaf 136905372803303)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 54499815)) (leaf 172))) (.fork (.fork (.fork (leaf 55450203) (leaf 4292973)) (leaf 926053502972486242928262037558)) (.fork (leaf 105015642808479) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 40266702889)) (leaf 639)) (.fork (leaf 131403384741935) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 46173003905)) (leaf 463241732871)) (.fork (leaf 35738356211759) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 43433863553039)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4276503) (leaf 4292941)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 114912724066501)) (leaf 985462536780692576485103419406)) (.fork (leaf 135801968418967) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1109252612881106658073752371264)) (leaf 4260193)) (.fork (leaf 140204578660475) (leaf 47245819920))) (.fork (.fork (.fork (leaf 122) (leaf 69825364418639)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4506001) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 70926620958809)) (leaf 4587977)) (.fork (.fork (leaf 132506789404841) (leaf 30239724199943)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 56367819) (leaf 1124114240803434059977488121926)) (leaf 95115071070253)) (.fork (leaf 136901614297269) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 140204444672215)) (leaf 4260161)) (.fork (leaf 693292364427837485998026178580) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4456841)) (leaf 55433817)) (.fork (leaf 1228113899115955198964373258352) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 26941189365801)) (leaf 54532587)) (.fork (.fork (leaf 4325683) (leaf 4309347)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 140202833862863)) (leaf 454248047345)) (.fork (leaf 57613155) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4456951)) (leaf 4440531)) (.fork (.fork (leaf 4473267) (leaf 4489665)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4374809) (leaf 4563499)) (leaf 53332287332425)) (.fork (leaf 59928820162629) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 29139004497941)) (leaf 4227353)) (.fork (.fork (leaf 141304224751841) (leaf 56515293)) (leaf 55024167))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141304224686305)) (leaf 101717107974313)) (.fork (leaf 4260169) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 124807791796355)) (leaf 127008023060679)) (.fork (leaf 53008689) (leaf 4522461))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 1010224360840251973481320742936)) (leaf 1129071441495734758279361364040)) (.fork (leaf 458812007165) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 118210990497927)) (leaf 66526426767385)) (.fork (.fork (leaf 130303739125805) (leaf 110512261243017)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4440571)) (leaf 461765157637)) (.fork (leaf 70927023825015) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 78624276406403)) (leaf 123710025179351)) (.fork (leaf 1049843277800734667185862017064) (leaf 4391243))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4243781)) (leaf 4473301)) (.fork (leaf 4555201) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4440541)) (leaf 68725718556749)) (.fork (.fork (leaf 4334095) (leaf 106115288703129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 140204578889967)) (leaf 4456953)) (.fork (leaf 122609976598727) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 136904835670185)) (leaf 4292939)) (.fork (leaf 124805644050563) (leaf 133))) (.fork (.fork (.fork (leaf 4424109) (leaf 119311441272983)) (leaf 4309293)) (.fork (leaf 970605443289509498214958530568) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 54155709)) (leaf 24740152582149)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 130304812884013)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 107212249784323)) (leaf 469282267927)) (.fork (leaf 4243811) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 101717107974297)) (leaf 965653078595662189055595044870)) (.fork (leaf 464852542219) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 55040553)) (leaf 1143928535577245169356555534414)) (.fork (leaf 935920755438411884356153589818) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 72019286777859)) (leaf 645)) (.fork (.fork (leaf 106115691372719) (leaf 127005338427527)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 673482905652448238364382052364)) (leaf 4596271)) (.fork (leaf 62127843385361) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 52642485)) (leaf 4342049)) (.fork (leaf 56187573) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 140204310323383)) (leaf 792339655980340863884071403552)) (.fork (leaf 139105067245805) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1138976170883411369896697168012)) (leaf 54303183)) (.fork (.fork (leaf 42334217707533) (leaf 99517815234611)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 42334217674757)) (leaf 4407799)) (.fork (leaf 121509793800269) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 451026428647)) (leaf 53331750412361)) (.fork (leaf 117111747322053) (leaf 58384695))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53025075)) (leaf 53582199)) (.fork (leaf 138003407855771) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4374811)) (leaf 54876693)) (.fork (.fork (leaf 70925010313297) (leaf 103916265447477)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4587983) (leaf 4571575)) (leaf 4571537)) (.fork (leaf 4211023) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 1257824460501553204927940493436)) (leaf 4391289)) (.fork (leaf 4473319) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 57629541)) (leaf 435857973953)) (.fork (leaf 1129071441495703231432567619656) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 467671458581)) (leaf 56531679)) (.fork (.fork (leaf 4227361) (leaf 4506057)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 673) (leaf 53286355050)) (leaf 1158785629363639204299945443412)) (.fork (leaf 641) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 2698708711537573147103288501221146424141955106)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53795217) (leaf 138003542139035)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 30239724216359)) (leaf 4358453)) (.fork (leaf 99517816021045) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 68725987057749)) (leaf 53331750395977)) (.fork (.fork (leaf 92918464454791) (leaf 51129505521691)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 54696447) (leaf 92919001325703)) (leaf 4399639)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 26)) (leaf 4555181)) (.fork (leaf 99516339658901) (leaf 4440517))) (.fork (.fork (.fork (leaf 49796268086) (leaf 141304358904033)) (leaf 470758843163)) (.fork (leaf 105015105871919) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 475188568873)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4489697) (leaf 70927023824991)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 46574649350)) (leaf 123709622509769)) (.fork (leaf 123709085556881) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 441898509007)) (leaf 57088803)) (.fork (leaf 127008828317795) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4440523) (leaf 58384737)) (leaf 473980461859)) (.fork (leaf 58384761) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4391293)) (leaf 29140078370853)) (.fork (.fork (leaf 444985893593) (leaf 70926889590881)) (leaf 4424117))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4538831)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58399683) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4243717)) (leaf 4530727)) (.fork (leaf 69823216672815) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4268551)) (leaf 732911280207620468745741565960)) (.fork (leaf 131407143526567) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 62129722662957)) (leaf 134705007239381)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 54843921)) (leaf 56351433))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1138976170440675999679115264076)) (leaf 110512261111943)) (.fork (leaf 4432411) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 48934106603545)) (leaf 44535388905541)) (.fork (.fork (leaf 99509896388629) (leaf 4456849)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4325653)) (leaf 132506789159081)) (.fork (leaf 4424129) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 127008962797667)) (leaf 54494462076)) (.fork (.fork (leaf 4227437) (leaf 1188490447982663666200514658400)) (leaf 58384727))) (.fork (.fork (.fork (leaf 51809779796) (leaf 128107668906181)) (leaf 53942691)) (.fork (leaf 53331750035473) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53332690001999)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4374789) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 4325685) (leaf 4366867)) (leaf 87421577486363)) (.fork (leaf 665) (leaf 683387635040034771392100712452))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 455858856691)) (leaf 68726792233005)) (.fork (.fork (leaf 4243837) (leaf 66528305913909)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4342039)) (leaf 1188499817268446144018875940960)) (.fork (leaf 95117218521101) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 466060649233)) (leaf 56171187)) (.fork (leaf 4276565) (leaf 4276579))) (.fork (.fork (.fork (leaf 58384741) (leaf 4440501)) (leaf 25839664226311)) (.fork (leaf 4473315) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 648721082183211673325238550535)) (leaf 4497955)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 53975463)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4456857) (leaf 4342041)) (leaf 841863303177095435342177665044)) (.fork (leaf 458543538941) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1143928535577249675704961974350)) (leaf 46843117578)) (.fork (leaf 135804653084887) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 66524279119897)) (leaf 4506085)) (.fork (leaf 4342093) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 141304358969585)) (leaf 4424161)) (.fork (.fork (leaf 67626206978075) (leaf 29139004465157)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 66524279136309)) (leaf 131407277777123)) (.fork (leaf 4588017) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53331750363153)) (leaf 95111849811981)) (.fork (.fork (leaf 57662313) (leaf 47832447000599)) (leaf 4522493))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 141303956119769)) (leaf 96218475782191)) (.fork (leaf 83022322917507) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 56695539)) (leaf 135804250415255)) (.fork (.fork (leaf 469013799703) (leaf 87421711769627)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4489723) (leaf 469148033815)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 688339999733990172990103502854)) (leaf 693292364427837485998026178568)) (.fork (leaf 4456839) (leaf 4325687))) (.fork (.fork (.fork (leaf 55220799) (leaf 812149115899509319876720754696)) (leaf 89620063739907)) (.fork (leaf 136905372803273) (leaf 1168690358751333830316596068440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 693292364427837482149534138376)) (leaf 132507192074449)) (.fork (.fork (leaf 58384665) (leaf 633)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4506097) (leaf 72019286745091)) (leaf 4473241)) (.fork (leaf 1158785629363652716749034520660) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4473305)) (leaf 4588031)) (.fork (leaf 1247920940039705221736103870584) (leaf 4473289))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 125908377215173)) (leaf 139105067180253)) (.fork (leaf 140204713140347) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4260151)) (leaf 4407731)) (.fork (.fork (leaf 58203051) (leaf 458677773053)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4407727) (leaf 53332287348821)) (leaf 4391251)) (.fork (leaf 70927023611969) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 70926621089889)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905775308983) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 118211393151111)) (leaf 4407803)) (.fork (leaf 123710025162959) (leaf 688339999733882083300511727622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 96216999387271)) (leaf 55401045)) (.fork (.fork (leaf 4374801) (leaf 58384705)) (leaf 4506063))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 119311307448473)) (leaf 141303419347153)) (.fork (leaf 29138736029701) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 55974555)) (leaf 139103322218701)) (.fork (.fork (leaf 140203907735727) (leaf 4473257)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 990414902064898750246649167888)) (leaf 54122937)) (.fork (leaf 141303419248849) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 137997233135739)) (leaf 4456887)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 931005867666333557036501762104)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 461630923525)) (leaf 99513654485013)) (.fork (leaf 931005867408065628105368862776) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 109411541508227)) (leaf 439079592649)) (.fork (leaf 35737416622125) (leaf 470356140827))) (.fork (.fork (.fork (leaf 57056031) (leaf 53331750412305)) (leaf 46440415236)) (.fork (leaf 1059748007188411278803332268172) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 66524816023605)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 141303419248833)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 454113813233)) (leaf 931005867666333555936184696888)) (.fork (leaf 437334549187) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 990405230067978467210733617168)) (leaf 1143928535060736335292688089166)) (.fork (leaf 70926889607261) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4505991)) (leaf 970605442699177659059233914888)) (.fork (leaf 4276533) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4391297)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 473711993635)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 54352341) (leaf 457335431929)) (leaf 4555235)) (.fork (leaf 53959077) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4489645)) (leaf 114912724066449)) (.fork (leaf 53823291506) (leaf 478410187567))) (.fork (.fork (.fork (leaf 42682916941) (leaf 69827109511223)) (leaf 110510650499207)) (.fork (leaf 80823433846787) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 131404458745903)) (leaf 80814775779332)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 120406926254107)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 54139323) (leaf 55630449)) (leaf 121510330736837)) (.fork (leaf 128106594902153) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 123709085573325)) (leaf 98)) (.fork (.fork (leaf 4587981) (leaf 62129722695761)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4571571)) (leaf 4424093)) (.fork (leaf 101716972740661) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4407683)) (leaf 58186665)) (.fork (.fork (leaf 53330676293661) (leaf 4309321)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53328528744465)) (leaf 135804116164759)) (.fork (leaf 141303956250817) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 139105067032699)) (leaf 4587989)) (.fork (leaf 1079557465668652625655670014100) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4506083) (leaf 128107668906183)) (leaf 4358451)) (.fork (leaf 4432411) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4465183)) (leaf 434515632827)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 118207768879239)) (leaf 4325657))) (.fork (.fork (.fork (leaf 53598585) (leaf 4227369)) (leaf 4342043)) (.fork (leaf 130303739076653) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 39058595863)) (leaf 105015105675311)) (.fork (leaf 137997233119323) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4342101)) (leaf 4440493)) (.fork (leaf 4555177) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 100615985504407)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4260201)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 127005338443943)) (leaf 42336097181701)) (.fork (leaf 53332287348809) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 66526963769429)) (leaf 99509896388659)) (.fork (leaf 1143928535577249675705230868558) (leaf 56498907))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 135804250415303)) (leaf 4301323)) (.fork (leaf 635) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4292961)) (leaf 4210967)) (.fork (.fork (leaf 120407060602907) (leaf 137997098901595)) (leaf 5218911))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 67626072694811)) (leaf 53330676293649)) (.fork (leaf 120406926319643) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 16084238292916330507)) (leaf 98416693764227)) (.fork (.fork (leaf 4530727) (leaf 841863304062557166928214392852)) (leaf 4506087))) (.fork (.fork (.fork (leaf 4407775) (leaf 64328745918563)) (leaf 136901614280857)) (.fork (leaf 46734143692805) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4309289)) (leaf 4407703)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 732911281978543932467369508872)) (leaf 4325717))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 16084304263614980227)) (leaf 134705544077493)) (.fork (leaf 1188499817268455153417153937504) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4374837)) (leaf 35737953542169)) (.fork (leaf 66526426865689) (leaf 4243789))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 113810124972175)) (leaf 14844816416771)) (.fork (leaf 4260215) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1084492905179650891422031331382)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 51407077454) (leaf 1228113899115955198962762645616)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 43435608825863)) (leaf 445254361817)) (.fork (leaf 631) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 881482221023039860632889884708)) (leaf 45501833335)) (.fork (leaf 95115071037453) (leaf 4358465))) (.fork (.fork (.fork (leaf 4571561) (leaf 5021876)) (leaf 31339772813337)) (.fork (leaf 55204413) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 141303956250849)) (leaf 132507192058031)) (.fork (.fork (leaf 4473239) (leaf 926053502972490749277473914966)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 15971647750865510403)) (leaf 47832446984199)) (.fork (leaf 655) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 57990033)) (leaf 4588001)) (.fork (leaf 127007083520135) (leaf 4522487))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 53762445)) (leaf 41877512257)) (.fork (leaf 4243763) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 136905775325399)) (leaf 58384647)) (.fork (.fork (leaf 123709622493337) (leaf 47380054034)) (leaf 4243739))) (.fork (.fork (.fork (leaf 475054334761) (leaf 970595771292620742025836265480)) (leaf 629)) (.fork (leaf 99509359501333) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 127004935774343)) (leaf 70926889607285)) (.fork (.fork (leaf 68725718556701) (leaf 55531042086981)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4407755)) (leaf 4489727)) (.fork (leaf 56908557) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4211043)) (leaf 127008023044231)) (.fork (.fork (leaf 123709622509781) (leaf 4260113)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4325757) (leaf 136903762043093)) (leaf 653)) (.fork (leaf 4538777) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 50064736314)) (leaf 62129454227497)) (.fork (leaf 4571549) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4342109) (leaf 56302275)) (leaf 44535523156043)) (.fork (leaf 101716973658265) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66527500738633)) (leaf 141304358772929)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 437468783299)) (leaf 4522391))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4358445)) (leaf 673482905652376172523805573128)) (.fork (leaf 52212482138) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4506059)) (leaf 70926620958785)) (.fork (leaf 58384725) (leaf 56711925))) (.fork (.fork (.fork (leaf 4424185) (leaf 117110136348821)) (leaf 118211393167559)) (.fork (leaf 4358501) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 92919001391241)) (leaf 99509627953173)) (.fork (.fork (leaf 141304358985951) (leaf 657)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4325659) (leaf 96211495673871)) (leaf 1049843277800734667185996464168)) (.fork (leaf 16079734143533146123) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 56154801)) (leaf 464315605771)) (.fork (leaf 58022805) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 43433863536647)) (leaf 4268551)) (.fork (leaf 437603017411) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 70926621139033)) (leaf 4522421)) (.fork (.fork (leaf 7194383321030331514884) (leaf 34637770743847)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 455724622579) (leaf 87421577420827)) (leaf 4456879)) (.fork (leaf 4325697) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 43891023967)) (leaf 52822711)) (.fork (leaf 99515801968661) (leaf 53746059))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 1247920940039705221737177874552)) (leaf 53331750412365)) (.fork (leaf 4497955) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4555259)) (leaf 4505993)) (.fork (.fork (leaf 70927023349823) (leaf 7129)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 2163392811492445440261135065858036871672676356)) (leaf 131407143362735)) (.fork (leaf 4473335) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4440477)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4325729) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 124806046703747)) (leaf 4522465)) (.fork (leaf 52883652708) (leaf 128105521160329))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4555249)) (leaf 4407759)) (.fork (.fork (leaf 4571573) (leaf 119311441666201)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4227393) (leaf 625)) (leaf 127005875314855)) (.fork (leaf 68727597867061) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4473337)) (leaf 136905775440087)) (.fork (leaf 50601672770) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571585) (leaf 57219891)) (leaf 1138976170883411369896696709196)) (.fork (leaf 121506572230797) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4522393)) (leaf 132505178546321)) (.fork (.fork (leaf 647) (leaf 585)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 649)) (leaf 452368769771)) (.fork (leaf 4424181) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4522453)) (leaf 58384685)) (.fork (leaf 1005271995260933923337441165334) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 99509896421429)) (leaf 35736342700049)) (.fork (leaf 132507057627309) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe2655c3cf17f132a60148bf8994f29b45fc4ca58e122fe2651c37517f1328644e8bf8993f15345fc4c9d83262fe264dc2c717f132665fc87f717f5325e5fc81cd17f532565fc83b917f5324e5fc801317f532465fc8a7d17f5323e5fc871717f532365fc838317f5322e5fc87a10ca932265fc84450ca9321e4d78bf8990b19745fc4c8385862fe2640c6ed121d31fe37685ba98fb1bb41f64c7b8dda13ac1d24c798e7e2fea63bc3f117f531d60268bfa98e728cc5fd4c718daa2fea637c33f17f531b65fd802f056131ae5fd870f056131a64f98bfa98cf1a745fd4c65860a2fea631c83b17f5318626b8bfa98bf048c5fd4c5d92162fea62dc5b717f531660fe8bfa98af0fa45fd4c5597f21c6c5fd4c5397f20e1c5fd4c5191522fea627cbfb0ab62fe2626cbfb0c762fe2625cbfb05262fe2624cbfb0f922fe2623cbf908de2fea622cbfb018a2fe2621cbfb13fe2fe2620cbfb061e2fe261fcbfb09ce2fe261ecbfb147a2fe261dcbfb050a0ac261ccbfb0f720ac256bcad717f530de5fd829f17f130d623d8bfa9867033c5fd4c3194162fea617c6b117f530b618d8bfa985721345fd4c298dda07725ffcbff024d309e41982be984b0044611c39f0a552fc65f885a305f5307e60388a317ed308648186af0ac230642e1846918422fc45cf8c15065e11e417d838f0b46128c145812d183d308617783d905f5307e28e81f4983323845cf8c18983b2e8460dc8e11833252c0fa4c1597da297c58a8b1304d6060437d8bf2982f2b2c60b8b5f16c630543234c1796c2283a60acc110e2609144fb85bd145d304e4c48639054930464de8c11153a2a7c49184f30112127a608cbeb11ba03dc3ff808912462a8c2794c0f980e228c5fb4c0d96be191a603c69f0402302e4388245137a30246058a9f1546301a605cc0b059a1dfc438833b048a283c0448b3309e5302e07b849f11ba2fac54e892316562cb42798a0f0cda0cec3bf4c0995422a94603ca5117d6248c602c7ff11b9300e17783d908d1300611087ee97ff11841bd81070f3629542f080d7133a03b44674bfd884e13ca5fcc9b717f12fee3328bf98f3210ea5fbcb5f0c8d2fd62298b110f592fce2298bc90f592fc64f08bef92d22fb652f836297d71bb42ed4be98dfe15c25f3c3690ae12f9644a857097c7061c2b84be192da15c25efc6250ae12f76137857097b71e942b84bd9889215c25ebc5ab0ae12f561ee857097a700e42b84bd18d7e15c25e7c22f0ae12f362b882b503692f2e2b888c703692f262b883ab03692f1e2e88654978b085432a4bc38ea219525e0c3ff0ca92efe02e8654977b292432a4bbb83ee1f8a5dcc3e30fc52ede01f87e2976b28943f14bb38d8a1f8a5d8c3310fc52ebe43287e2975b142c3f14bab85821f8a5d4c7f10fc52e9e24a87e2974b03a43f14ba38e5a1f8a5d0c7e30c92121a5cfc7e30546121a5cec7e301aa121a5cdc7e31422121a5ccc7e310a6121a5cbc57103aa037a5cac571077a037a5c9c571002e037a5c8c5711506037a5c7c7e30fda0e925c6c7e309220e925c5c7e301ca0e925c4c7e3119a0e925c3c9d10ca92e161ed86549707195401b82b09703195450e82b096ff195419382b096fb195411682b096f70e9405387e296f30e944ef87e296ef0e9434387e296eb0e9417687e296e71e1406f4b71877e037a5b7c01901bd2db606f8a0711852dae06f831711852da606f891f11852d9e06f85d311852d9606f821711852d8e06f840111852d8606f805f11852d7e06f8a4b11852d7606f87f307492d6e06f849707492d6606f80eb07492d5e388865496ab0de432a4b53914219525a8c3a50aa2037a5a7c3a50332037a5a6c3a51302037a5a5c0f507492d2646d83a4968f075c1d24b45950a0e925a1c71d07492d061c583a4967f22b41d24b3d874a04d40004b3b874a24740004b39874a172c0004b37874a08440004b35874a1d2c0004b33874a0fec0004b31874a015c0004b2f874a29040004b2d874a1b840004b2b874a0d2c0004b29899206d2593c1f303692c9651181b496470cb40da4b21857606d258fc7e903692c7624781b4963706d454a8570963306d43998570962f0e740da4b15836a0a9c2b84b13836a285c2b84b11836a216c2b84b0f88660ac2586c09305612c2e4e482b09613204c1584b078aca121a582c1a5090d2c0e4cb8486960319142434aff8542121a57ec7d5090d2bee24385d90fc52be610e848695ef06d409788c295eb06d448b88c295e706d42e288c295e306d410588c295df182c1584aed8f160ac2575c43105612ba633b82b095cf0b6c1584ae5901a0ac2571c2b100ee1952570c65905612b7e15882b70ca92b76158848b0ca92b6e15885750ca92b6615881bb0ca92b5e23182b095ab290c4614ad391861e3c06f4ad19186271406f4acf8cf6230a566c8c31022037a565c8c30202037a564c8c314ca037a563c8c309e20002562c8c302760002561c8c312420002560c8c30bae000255fc2b10666195255ec15705612aee49e82b0957308f41584ab7883a0ac255ac0010102230a559c0011362230a558c0010cc2230a557c001058a230a556c01d00012aae00088f907492aa600085a507492a9e000885d07492a96000892b07492a8e00085e907492a86000841107492a7e000807307492a7600089a50749) (ReplayFast.packedGroup 6 0x4f445a4e3b97122e2c1094df7925237da71cc31315222e8a71bccc9106138d60bd89d89c6733545c38a8d122a158c4038a369c6333545c388b49b2b0e7c45f4c27865e367410c817505ba009c3188907184e1ec46108d9498072f242298c0305f537d654f8dac9ab7356c45f4e0d82f238326fcccd5170e28ec6fa8df89c5f33545c3853101220a6c2b18a371c5b35640044c078972301c3234e2b98462a32714c0250cb629126fbccd5170e148424d8df69c4f179c1594deb831e37aa5cac9030b862e542344d9f88fa367c1ca4e0f99a2383a712c7b1023d388e4ac8e21878e02e25cacbcd1729387e642891b0cf92e565ca8b110f5a0bec67e8e1d87b209ac1774e1b98ee2a5a70cc4c1088e18844488bf49c2b240c5cf8e1503b5385e5f086069c2b0bec53d81f513fa384e3a2824a9c2323842b04e0d970e3832707c867106d383666a88b49c172e245c5874c9bbf01b46ef4e0999ca0ea2703cba1094635cc0fa4e0599ca2a5a701c55d037d380628687ee9bbf322431f85931bbe01426ffcc190ac137f667a879e9bf7184c40a82369b47368c4814df9947614ca6fbc5331beb34fc3214df3919e1fd42b44df18162114c5f686889bdf1ddc64d4ded8c2612cc383827900f602dc535876f113623bc4ad8d8902a616b415e8473018237826f5c2f700b137a660e85609bcf13043d68de59122111a6f1c54104d60bbc1ec82fa9b93128c6e486049b87340430284a3071e1abc23c8561065e23846e187869bc3137c5c181289ad315fc6b44d67835a359a6cdcd9b0035342e1318d0a9b3b367414e4bf197e219c26b9cd730a39377e6a082ac97e715045f94dbd9b7a23da6eec9fd14f60bea6e2cdc51489376e06d8dd98006138c39a4dd7857e37562d887749ba70e7c2d64dd1995619f44608dcf90fe37362718002964b33bc3858b2503d1372e21f83c70815372617d89031b8f0f646d14dc588ea357c4d04dc39796114c17d89030c421d142608a7b13f9370644d84589b7f14b440a4dbd8f5a36ee44887a29b7303246dbc141074d36d66428cc3012e0cac5138b5d99c62d726d9c4990c2e07ea6d8c39f0d5536be2608bf3888e18844488bf29b5b33743a74d5d93563572680cd0105f536ae1728712972b2e5417d4da98a5a12ca6aecc8b198622646ae4d8d8e0e36326d3c297140536963a287869b4711a42e14d479a8e26726d0ccb311f930266448c089b3f050c035896097f733445fd4bf9941229325fdc4230ef62fec0988bf89b3b2a246cdc2d117e305a46b9cd7317e20a2a6c4c0b7113636244774d9999e218a26cbc7070f6136066c086189b2b1c1c2018d938c2612ca6c8cd5b0d55363e60d88b30079363613c807a97df0f645f780b09b17263441f4d898c26256c25981530e0e361413c82bd00f5361e2ae86e49b0b288464c86c09b071f6442a4d8180d6233c0a187f50ad211f26bfc47d028601aa6bec3c702d52e565e584531807240c5f68c030b852d765ae8b8f172a06f26bdc0fb132135e64ce8d778f36035c2f08a549aeb200c2b04d73825a240a6b8c16b1adf0f1c1c94d6d83da2e126aec07d148a35743b94d6b80fe0edc6b4c64d1acf284c11286f1087a342a6b2ca5112452fde60384b90f3629542f080d7133a03b43ba81f90b6217d43fa856908fa050c035861905ca1c4c4fb85bd17ee25145fe8a0f145e091469b82be9ac7054c03d895b08b23586477889a9abf15740db4d5d904e0c526adc39f12293566271812a9a732d5469c4d57991206c26aac25d1aa7233c0e187f51179354658c8414968715bc5a182ac9a9f303c25c879b14aa178406b899d01da233a6a6cd0d141d352e3cd88cf14aa03b42f0899d01ad352659584f29a8f03b44674d439036090c30f8b5519160dc435d8d430361345668a8a9a9a8b339415e891b190a05326a1c3a71a6a06aa6a0cd33122934fe1d68141124934f6679894d0c7e28da604ccab11812ff65538bfd18112fde36885bd13ee1c4c5fb4d2d99aa34b269dc61f118134e635d81aa9a6f2cc459b8c109a6b26340e44d33873e2a6a698cb55171a2e244cd8d23122534be41389f89a5b05e445a4d2b8256138c2ef4d2983b2237c50087590a65349e1e3843e9a4b26341d64d2393f2209c5494d218aba15f268fc6bb1079347641381f09a3707c4413856c9a331d644928a01131a237c1d681d9192a190a68bc6ab1a2b0e7c0084d13953634461cf8a8c9a1f27dc2de4d0d945e0912685c59b183d34265978b351821341e22982fb17da341617783d89a0733f43d64d0184d60bbc1ec84690b86240a67fc4c10c42114a67eca5f0df52fb65f6818097df2fbc0544c079146301a605c911181533ee376895e99f3027c4ea4cf78d020b8267ac819096d33ce08188f099e30f4c0164cef94de1c32676c377113d33ae2a7819499d325fc3194ce784fe1ed2672c45d0175338e4f8869a99c30c0c41c4cdf89aa048266ec3e70089336e51586c899b30cdc4344cd78a1e056266ac93f0bed334e120877899a310840424ccf81e22352666c58103a1332e53f871899930e144534cc7931218e2662c2910f8d330e2ab8bf8998306745fc4cbf930a2fe265ec63717f132ee1448bf899731f045fc4cb78dda1db265ac6ed083132ce5fc84390ca932c65fc809b0ca92e1e5c38bf8995f165c5fc4cad83ce)) (q (ReplayFast.packedGroup 6 0x33dc3284f2d99ee036a795cce90c793ca666581169e4f332c17a4f2599de07a2791ccef0b313c8667783d09e3f33940dc4f1d99ee0d6a78dccf70de53c6666d80949e2f336c21a4f1599b6272a789ccdb04a93c4662a88a49e1f337c2334f0d99de1c2a785ccef00553c26663825a9e0f336c3084f0599b61e4a781cafb116d3c06663895c9dff2aa44394efd998e14ba77dccc70c293be666381769def337c31a4ef599be1efa779cc8b00f93bc666d874c9ddf33cc0284eed998e06aa775cb1b14c13b4e6358ed297db2e1c5f64ee9972633b43db4e7799aa39da60acce5182939f66678e7c9c17336c7054e3b99b638ea71eccd51c7930266678c089b0b33946c24e5399ee394a749cccb1d2530a661c8c289aa331b46a84e5f99ee397a73ccccb1cf1313e67288c5189e15ca696cb871a5938366538e0c9d673acc2034ee799b6110c0d489ca9dcb33945788af5072e30d42b94ee3970e329c5f64ee199e60d0a76fccf114ad3b7666f89ef126e07ac31a4edb82a6256c4774ed989c6186a76bc3cb18f93b56672899909522a5a769ccd500ca097c2ee4d239a463782755cc851d5530365fe85bd167a303417281a69da32e7c6fe4ecf99a220da766c6bb16aa304a765ccd109a53b26663842b05aa192a763ca8d170e0d1c5f64d3b9912333c1218d3a983b2f044894d119a2222fa703ce07071e1abc23c8561065e2e5460e4ec5951a3b0e1cf87b29d830f3413c4ebf8ff6378275ec24d05b23aba75dc50911de1d4c3cb4e7596c22d8c6098e470e5e359663d83c7108d2a8e66f81089a9319b4166849f1a922a8c54f8d649a93352473a4e358fb221542068e349d73009c60bc2dd17eb05d46e4c2191b3b3674066838f1b920bbc5fa84a3182e18126b4cd69119d2aae1c784789bab375436d89029bab26fc6ea4d6b8dce0264613c5950a96397634c8d0d9a1a106c72e4c1982aa307e60f8c191d42309a60bcea1065d307e5ca8c189bab0f043208dd502721b9c04c85950a961a6460f8b2f1a1a106c0e5899d01ae178452a879b020e305a6eacb65065e04e437380990b2a152c34c80430eea37546b58301032207944e784ef06a135ae5148d6a983f069c686841b0396267406b85e114aa1e6c25c8c1e9a1b010c3ba83e51ba9353e6a787750b622cec15f4c0f981e34326a7cd4f1a1b2ce40d34dd59cc60afa59bcb371baa343259bcb37057d2fae5f58c0f8972303a686cd4f17d72cd40d34c05980a2faa75bceb71a1a2aac54f8eb49d6f2a9c7598a0e9d6b29446084e63967a398a759ceb31d6a037c4ab83a49d6b3ad4461889701bd3ad6000897707493ace7598eb5000218ac1d24eb591860dbc06f4eb381be05c41d24eb199a20b8c4a04e158c4e09b442b8cfd95ca333c56b898318b2178a5fbccf705552ff669b824516762cdc3688a2f128a2ff45074dc7981e2cf425c81a697db33543214eaf96ca3abc197890317da0bbc6e38561141229343cb88ef113602dc59e8b5f16762cdc46781a717ee191a68fcb8d1712347a757cb5f167a2c4c2298b15119e1eb47578cfd132218842608e149d5f2d8c5b0884b149a1e5c0d388ef0c8e226c05b8bf69d5b337c2ce4eab99ca2e3c5c48133197a2182754c81b0c3e395e6678c89198e395c45d4ea799e6331c31f80a100a23a543254ea5998e004448a864b05aa0142751c65f07313a8658a8b131a013a7e66889409d3b33e43c64b4f969a2d3c3034e9b9996095a746cafb187231247464e7798d60414573822098372cf415f8c1b023e2c4c58a87b11cee340460e4e779cee1c1a74ccb7716ea078c656856e9acf03b46b34e9796aa2f0435d81ab06863a566c581c89d271e5464a89cc9d2328bc2fe4e8f862a39a2746c8b7188e0704614854305a53a2e4f1876715c13a262f384f89d0f13e42f388509d0b33442fc4e83956e1d5a740c84b149935e660b88cf1af2041a73fc79711dd300649d87ef18d6300273ecad7044d2fbe5f782fa9ac302dc3cb8d609cd71abc201861309661c1c3d88bcd15520afc08f81a70bea353c3ba85b1016e226c4778797149a28241978c171cd6233a73dccdf17162e341734e798996311c3474e55999e395268fcbc11a3d306630284a3071e033410c817505ba009c318890710661ec415f8707183239de25985610c261abc2014e7581ee127c46e8923153a2faa739ccf710ee12fc7294d019a0239c66018d0298372cf45d08e07057e0e3c08f87b10e0e12cc30984030d5e11e42b0832f172a306a737c781080939b62d8823a97e72bec6678c3914ae05144f188e30e5230a462788b6982b13045788af516262c5460a8bf30d120abc0588c73037139ae3fa82e50ad235fe6bf86189cd3336c5228b450b9930364fb87131819371e17d8dc71831399e5c38cd51169341660a8d0505f539960fc85f49cc7353c0d34e61970e33544ca4e5f80de31244444bf5979a2f2c5f6c26b17da33f45fa4d7981da35e272ecd69119d396e27183b49cb3331c5bb8b750c96395e68a88c09cab21bc6044e538906325c4cf4e51999e21bc7244e4f80120a5c0958e4d99e62f0414d8091146d392e6798bc10536270c51b4e499912230468a8c129adf35bc21f4e479c76345c6094d35875a34d46094e45998e2ba42d981769c8724ec3f74e4184d61a2271fc18f111e268271ecb870c86) (ReplayFast.packedGroup 6 0x333c3ae50bb95ae333c52b4b9399da2e4c05e50b999ae039a6d6caf71b5942de5788ceb033d42d667a8a76a16733d42aa50b199b20f82857ccc91586232a856ccc915861faa855cc6b19aa0192854cc6b19aa1022853cad7199e295a852cad7199e178a851cc6b19aa0882850cc6b19aa177284fccd5170e158a84eccd5170e265284dcced17260a025a6ccc5169a14d284ccc89199e23026abcccf1aad2d0e6678c891685425e6678c89055942566678c890add34e66638d38972f33ac5c8815c99bb2e3466e8b970f9d424e5c68cdd172e0a62671cce3158e2862848c06309e6248c3688f8ca11f333c74c4cb799ae2e2465b4cb599ae2e2465a4df595ee37d2846cae313a614a43c8508b95c625543c8508995c6094c3c8508798aa13841034ef395f6050449c8ef2a10b2bec27185f31de5420e57d88270ee63bca60cc8cf0386306432f87309acf233c6b381c29d47233c60c8ea29b070e546c1840d0a6d342e1ca8d0b01ae17826d5c1a71b56191a603cc07034d38d671a81a6a103069c172837a9bab069c25c85529b770bec22980b10f5a36ec6ea810f0ab137564208dd49c3b387417d4d6985f60e041864aab87be00f440188b297e30f7c1978bf1155538961ef803d17e21c8a6bacd7507bd35ee6bd83de9b370cbc01e8d9b08f136fe19784a315552fe65fc832e9ad735ac18c832e9b93054c11b8dc91b7d309e613825902a536a60a98dc91b512fd65fa867f046d305e15f876f182e0f347124eb9857e01ec75c897b023d39b615f87ef1cda35a26cbc2bf1b2e047a83fc647020e1c4a83ec0330c8d41ee22980b10c42208a6decdbd08a5379605887ad1bca208a720ce41016136766ce85d50a1141e63a985089d831dbc03d8c171d8141de3b7807b1a1a29ac22c50758ede29ac05b4e5d9cba0dcc3b74dc180f637046864e139206384c0fa4da59b4a240a839c90300a60232838c94b03e935ce6b981f4a0df00f42518722983f00f447088b29c03307c7004af98f02283457c4ae18f0217b45704c298f021294614506d8f02013a835c781148d41a63c08856a0cf179c3598af898a3179c1dd8c50a0cb179c07e8c28a0c7179c11450618bce193a82fc5e704e141762f38234979f050442f8bce974705042bd8ba29bdf05046f74b858282130c5c2505b82822a6282cc4e30d2e046a82bc4e3038e2e8a82ac4e302222e12554c4e313762aa263dc4e30f9a31ea829c4e3115d41462718344a09f138c3ad504d89c6117a825c4e308c941261cf82fd0235411e1cf83b31745326e1cf8083193541161cf866b1551410e1cf80c718f541061cf835ea07f0e7c455503d873e1f9a81dc39f04ed40e61cf80bea06f034c46b8c50959f034c43e8acea06b034c1698c28a067034c35c503181a60632817c0d304352c5e4e988c9162d40b64e980d115f140ae4e9858318a140a64e9892f15c135464e985051aa1409e4e98524a04b274c35b502393a60c82810c579047e326a80fc579104a2e1280ec579034231ea80dc57912f93bae1e380211dd540661e385eb179d405e1e384d1023540561e387fd1551404e1e3853ca0230f1c0cb500f878e0382806c3c7131d402e1e38702a0130f1c22b50078d1a213c57c50058d1a094456750038d1a00d2800c68d06f93ffe34686949ffb1a3420b4ffb8d1a14427fcc5ef063a2be27fbc5ef002a31427fac5ef0c1e2b3a7f9c5ef046635427f8c5ef11c630a27f7c5ef0fc93fb62f782a89fd717bc36b4fe98bde26b27f3c7d705060c227f2c7d708c2136a605c7d713ee302a6a4ca0f0d6a0fbc0b04e91941e1ad47488d489fc7209c4968bce9fc3209c0078ba29fbf209c4d98c9a9fbb209c2d38b849fb7209c3548c7a9fb3209c4364fd7904e12327eac82703453f4e41386c29fa3218c6a84fcf926235427e6c14f1aa13f2e3b48d509f931ce46a84fc781c62c5a7e2c1d318a13f0e5408c509f830c946284fbf84622b827dec4ff15c13eee4a88ace9f7305bc5674fb78a4e2b3a77fc40f1dfd3ed64028c289f6716246144fb180e230a27d7c58f1dd53eb62558eea9f5723a47754fa982962f3a7d3c329179d3e962808bce9f4702cc08d4fa191a22e8a7cfc66319353e7620f8c9a9f3723ec5c24f9985962aa27cbca390f0d3e560ed89909f27226c05b4f91820e0dea7c7c461024d342e52a8d0a980b14546024f8d928a30162138c049d4b33cc7524e4799b6391a5f9ce8d17e5377e6678dde9bef33bc6fb4e3399e638ca7c5ca3b19e62f0442c8e329c53336c7144d31998e34c276acc731da93e266778a529c3f332c70f4e1b99ca386a7c3cce70b513e1667280049f0733a42384f8199d21f2a7bfccf3146d3df667987429ef733cc36c4f7999e60fd27bbccef00cd3dd6677835699bf337c1734f7399be12ea7b8ccdf11e53dbe66589e89edb33a414a4f6b998e266a7b4ccc70c953d9e66388ba9ecb30dc3e94f63998e22027b0ccd112113d7e66885b49ebb332c4154f5b99ee14ea7accce50a053d5e65881d89eab33dc3ee4f5399ca21827a8cce502993d3e672832a9e9b33bc3774f4b99de22127a4cccb086d3d1e66580969e8b33bc2994f4399de294a7a0ccdb07f93cfe66d82129e7b336c02c4f3b999619f279cccdb0b992aa6554849c9e6f33dc52d4f3596f6030a799ccd102b53cc667c86789e5f))) (q (q (ReplayFast.packedGroup 6 0x2af66df86051b4638744cc8bbf1a0e2c446818ae308da378c63b8fc9175646d46b985a117e2459c5028bc10d2633e45d284851d46381c55e8cad1952360c72990810e6a15b47c78d591ef633842148aaf15722aec52891ab1b3e46bc2c88d9b0fb630145528e912262343a55ecdbf0c0a2b8c6d18de3133246d45e08bbf1a0e11b463b8fc9175633e470e8b111a062e9415784851842381c7968735000e06bc6ac90511c7228147bd8ce1157a10a45578abb14a235947c29155158e2b3c2b550fd9fca43f28dbc967212935965c08b7f186e31048108b5b21de359437586f9169d46d65cc8d7297572ef45718dbf17e2181463c8da31bc62fbc41790dc974b36fc3028da31bc62b8c6788ba522ce2fc25eac9151b7e18146d18de315c631545ea8bab1f522fc40d490dd19e220bc7bd880b17dd46ce6298ca7194246bc60c8ae723630f5485151af9c0237ca5f2cbdb17ca3dd25f4cbe917be3dd28d6ccab10de2e0c6098ea91c9209a48a24f35987a0e7c1468f34a357371c5f58c0f1fb546a67968d5b1dc1469e8d391131a1e2d7c83f51a796be301a8d2c63f1ddd468e31f8f7ea343090c4a18fe51d21467e6c98d8ca33b161449482bd1e7e36144168b5c9ac72d7c6034d0d9a1a00342b38d62a21f375c8879113233a351c6bb519d96be301a8cdc3551d9d466630f8cab128642646e78e9aa32f317c85251959bba36928c9ce6f232342943d38f62a31f39bc7b1518d98ee45528c5c845041e3b6c6e0518998c23ca2887d10f1a8e35da8c3cf630f4e461662f90a4a307373c79d5181833642928bfcb77165e27d439b9099212a0c1c63f517d96ae437a8bdcd331f3545e67ef856d17ed443e8878d0ea2ef364c7c9907522e6459476d51759436052462f90a3015a42928b9cd931f2641d40068edaa2e332b45a1516f95422a948b6ca51212135ae5b28d6aa2d7286c58786a50a2e3f2462490aaa2d3351c685516798f243728b2cabb186a3ec255ec7c5157a10a2703c6af1c0e3a846f44f059f2639fc20190791b263b6c6fd90751b1a26640f582391e093eb6775840b1e95458e5b78b5f17ae2e045c88b7b16ea2cbc654834717da1c9c5468e031fb23f8c7ef903b18463b0c65e853122be2f045cb829b22c60c447a490c903fe23d47d6516399522f5c5b78b5f19622d945bd8b7516ee2de459786dd22c632a45eb8b8316ca2cbc36e8bed00121c9c72d8dcd1ab241347f1908f05361f6c76b516397da00243938e031ab2413c8288fe31fbe0a6c2988607169a1d7c4868f7b0ec63eb28b0c0a11ed5457e5bd8b77021a3b2a70cc5411c3145768388d7aa2b745248a791591d422fe276bcc131dae3dea8accba122af35cc83751559f0a386c2408ce2a2a7444489f8d9f029233f27c8cf9122a3351c6bb5113965e3adc8898aa1154a42428a7cc1f174241c28a6cc031b46008c5f7514b9f2a2e847095149965e3a046b58e7f1af2451e7c98d80a28b0044611872f2012320c5af8e9b221244ba8a1cba11f2a44fc70951419b4a44fe8808ddca27b446c5659133222644ee7f28b5f20f944e666180790b0a3d4289bcaf715e2441c83a513595e22bcc792873b1e4544ce605913196be36aa888cacb22222d7c8898c069b0307e46eb85f51b023032897cc831e7544b65fe91131fc1447e88f8d06a25717d46c05129a23641f46058fe51b562ff4893cd7f1b2e445a892cd3300222d4c6095123962a2c4c890ce411be2447e5e48d02a2272ce4889511d9c0237cc6bf8d0f222235dc6a38e4318362cce5af8daa9d233a4459986b50da20582599cb2d1666304288dcea3103a38d46bf91199836445e2fa8df2a22b320c5ab8c091ca21cdc30090dea227353468451119a1e443e5af907ea21b329484c510b96be41f47f28c831d363cec884c9ed2191441e0b28adf12914416652826904ba42646898e66a2072b345658eb319f71d5c10f8cfaa2032c5458985411b5d43fe87f8b5f1b5543fe5658d0f21fb2d8c5b08d4d1d693a6640e907d1f1e2b2c7488d491a1e34246d54db599ca332c6da4dc599b632246e24d2995a232c46944dd1999e32246e84d1999aa2e1c68c4cfb94a2018c67d4e59999e3962724cccf1c91376e67b8cad197225340f18ddb1d31377e6798dde9bf333bc6fc4d5d95f62ef46ae4d43998e333c6a14f8d80c613cc4918a0f07de3e32602c06309e6248c35a8047180939466558e50a1f731ac66a83d50bb938be6798e2e9bd7144c66d8dea9a7b2efc69e4f0398761e040058f02a1f330f42f387470dbd368658c814113ca368287bc39f14f23c4287acc3d01a6246436f50f39876274c1d78f02a1e330f44e985c70dbd43be2bc89871e693d5e5688579059e3d5a876c3c708d63cd2875cc3d0d1a015436f50e9987617bc3948f02a1cf30f42f783f70dbd439658c8827098a3682871c8270e2a3c42870c8270f863cd286fcad1104e237c7ab50dd987606cc78150db987a083436f4f659582264c7b250d996320bc46d050d7963202ac6d050d596321a2c6d050d395a2161c7ab50d195a220047ab50cf95a203e47ab50cd95a212847ab4e4b90b2392a739c45510f239ca71fcc89199e144c71f50cb96b2332417f4e3796b238da864cb5919920472863ccf50c39431667a8266a18733d40bf50c199b22e2c13950bf971633644ba50bd95ae) (ReplayFast.packedGroup 6 0x494e4a689c31d5d49466528beca49f33f46cf524d8ff62d5c5e091e5050e1eec7ab8d8b1932392c6d08eaea4973d2c7a2890d05923aba924c30b1c062fb277ec593108a3bf2923d0790d46397a5e5cdf30bea07e47c98e7f17f22f2c5e691f6a48b31bc7ad5243812205b41a38df09b7311fc65286cf1b7147f68fe921ca28f1abc2018e631bf6451a920cbfd241e2d7c6bf907d1fca31848f88a1b23b247446ee8ea316ca1abc2018d9315ce43ec8558ed323ce12bc2c885f5224207e460c8f931b1a328c73f83cb17f22b2c56691ff1b061b3c705523f978e3aba91ecb8b171a0284906523b95ce31848554c1d96aa2e345c486bb183948e690c8962a46f2f048d1523589ca3812919d11d17f948c6908921b1be548be9078f8f16be41f2916cdfb097a3632915d09f1a2647326dcc5931c1736e4705520795d2364c6f181491cc6371c72191af03f23e4c6c69075240e37ec5e087bb0c7e362c7778cf10796164c5f78d9f2453319c8534ec59d8a3d7a911d2231e51489e616922595764752911cc6917dd48867bd8d412399487e6318ed32156340c0118c02a43b2fe46f9921b9cfe17d47c981f8a3d32cf47c78df323d148666c58f7ea42f36340fc52159b623ce2909cb850f75481e5c68b89240d48467508b9517f1483e59e8ea31c69483631f8f729dfb2e2c5c48db91e813bee77d8ad91df9482e8ec91d11bc644fc6d18df31bfe17d40fc8f931cfe2fe45e58bcd1c3148267259074a40f378483a520588da480e63b8fc8a4032c3c7e451ff98ca05248ec8b9f17362b94852819b20e2087c6bd8c2d15760ec47d851fd979a2f2c8fdce1d23f347e46834df19be239048fccb111a0547de6818cfea3eb2e345c48bc1107947ce6f985f503f23e4c73f8bf915e62bc47854db99b72425a8f8d1d923a244fc6b04daf8a8216441b58daea3df368c6f18a1b0eca3a845778bfd1a1e2cf46d58d7f1be617d40fc8f931cfe2fe48f590a912de3bea8f6c56d1e5947ae6ff859106d634026b0cb651bc6368c6f98dff0bea2fe46b081f8a3d335fc84051e7967a2d7c5fe8d0f1b5637cc6bf51e5971a2e245e08859107934de59d8d37166230166a48aa1154a2a9c60251e3801a45928f0cc2d23a932066b98d74a2af2e7c8ab4e3b9b4e41345c58b89166238ec79c83071901477e61084031cc63b6c8a351dd8c123aba8edd1d9173e41c460f51d99cc63a0473f9146a3af2e3c5c48cc11eb147562b38fb0a1db30f487651d3a1be2a4c7b351d19f2a2e7c70951cf9ede417c42851cd84d242528e5cbc500f242128e4d1111aee30646a98d7f0bea306c87f4b678b0a221c7bb4b6996d22d9c7ed51c7973235d28e2d11b159643f45af907ca38730bc7ae51c1980618128dfcea10c092e9652880631d664072607c6a50b223f22898cf2f19ca32f43938da9226246aa5f5cd9f17d6303c6ea8eb51a1e3532672cf2f1aca32f47218da91b2d46ee003856d1c0646ac6cf91af195235926e4ca5101ba336c7038dc91c0e0c2c2e089151abe46ac6ca8e530e9236a46cb85f51be646ec6cf4dc99ef61d7c85f8dc918f61cd26e4cd0b1a8e375c7c98e531ce633a43a48edb1b92367411c8f12a17f32b44b391b70742357c8059017000e42fa8decdf514a236fc3028da3236a2fc45718de303522eac63a90dd105e2fbc70e8b111a06202c6b98a050b421a4c6788abd1842381c67081eb08863dec6cd830b0b8224546ac8d5f235636546bb8e531a8e1d246eb8da91f26365c6e485f5121a37cc7d58d9f078630c665690949beb36fc30291b517e2368c6f181a9157637d46188fb09beb2aec6df8605236a2fc45718da31bc606a45d58c7521ba38745888d031ae628144178bef0b421a4c6788abd1706336c6108df519d61a946cd82d91f6230dc61691bd1ef61d7c6728cad12ce2e948db83a11abe402c80b8007168a42fa672cce51ca63d5c0034df595762a8454f8dbf236a2fc40d486051b46378c2428ae317821e0c21485cf1bea2b3c35650bf9ce642fa8dec30b122a357c6ca8e5319ca46ee65691b697ab1d945748fbd10523be2672ce0706221d246058da91baa44c66cb91171b3d2e9665690971abe34cc0038f2f1932433a5d5cda3177e341a55ecdbf0c0a368c6f182af13322efc683846d18ee46e48b28a511b7e18146d18999177e341c2368de3055e2af46df86051b4638744cc8bbf1a0e2c446818ae308da378c63b8fc9175635cc2d08cf9174a30847038ce91ca631ec39a4abd9c3630bc5288abd192e36fc3028da31c3a26645df8d071622340c571846d1bc631dc7e48bab236a35cc2d08bf122ce28143498cf9174a336c7518e072262002439a8d651ca6339470085911b360c4473990fd2102360c4b391b7074234cc805901717aa1d7c85f4ce5a262381c6f98d7f210243f46df86051b4638744cc8bbf1a0e2c446818ae308da378c63b8fc9175635cc2d08cf9174a1cd472986cd157a32645e08ce517060c445cb90cca3732b1c5608f84a2ab29d4799513194a230847038c7a9acb14c484f4c7b96c62d8463d4abd9b7e18146d18e1d13322efc6838b111a062b8c2368de318ee3f245d591b51ae616845f89167140a1a4c67c8ba5055e3a8c6108e07157a33a46278e1b158e30d46178a511aca32b46578d83210243f26b2cf2f0e6a001c0d790511ac9)) (q (ReplayFast.packedGroup 6 0xabc2428ea10bca11fc6fd8d8d256a3b6c94f8ce9129e4adc79252aba5023dac6fd82d51ef60f2c6c6927d256a4ae2732ce6516be2cf45fe8d0f1be635fc6d552bb97de4a646838bbf25764aaa95fcb5f17fa343c59e8f9303f217d46f98d7f1b554aee67592bb24ee435c39392bd992e2fb2955d28f1bfe368c70e8de32532300c6818b5f13462e546108403241e2ff4592808f11ce303483e8d7f1fca37cc6418ee30bea1c9c0fc8d1d1f264aac76d4e4f8d76347c72792a2a57733ac35290df1a0e32645df90e4a0c3418427652b99d563b6a95bc8d320f14ad62c689991e4a441c62788d3156a2b1c67190611f754ace67584e52563437c6438edaa55f2d7c59e8bfd1a1e4a848d78d7f1b554ab664389b9253e4aa67ab84c69ceb2d4c5fe8b3d1662163407f8d8d1cea3f92950d28f1bfe368c70e8de315ce47ac95092a9020a31246818c030d4a4802955d28f1bfe2e5461084031b26368c6f189a31c3a2e3c5c48eab17de4a646018d071a0633047a98ce912362c942218d8ca5534a3c6ff8da31bc6286c57391eb21554a9e69290d0a54b20d478052a3884a3aba950d28f1bfe368c6f18a1b23d642a294cc6a5161e298c94c529da53a483c5af8d3720fa3e3a94fcb8f1712321c65e8f52a53b4a3c6ff8da31bc61d9455c8ae912ca3c2294dcb5f251e37fc6d18de3143638749078ae723d641f48548f8f020a34dc681916b1805346668c8e1ca53331bc7e452239a4213da7d6c20f1db53b4e573921e9a330b6412691f8a52f4a5c70e4f079d562fba782c937043d4a3601d8cc121ad49767c992859cca37ca927d24f1aa54a3e568928e9cf70c2c0be8dff172a18fc69e8e7b121a3e9a947d157251e455c9298dff250a37cc2fa81f91f2649745a99157172a30842018d931b46378c15780dd0fb6493494692811e0a33a478391af1a3233ac16480f31d5e341c76d829b0a6230bc70d909d133200246c68e5b1ab2304c3718f7a9e0b49745a991570fb637fc9269281251a4a146f985f503f23e4c73f8da31bc603741158b951842100c7828dff22ae1f6c6f985f503f23e4c73f8b53172a30842018da31bc6286c1158e1d15ce318490f8ed3214243ec5f78d0319a6306414d8ca3021a3eb40ff9079237203cc76d8c2f11264622782d1af1c760b240798eaf1db60a6c2988c2f213a00247018d5909ee3dec7a58cf103fe3c1483c83cb1126488a947d253251d4a5e4a689c323f14a566128c12a5272e0c7bf529195ce21bc6c18c5f1e1f461405690a0a51f2d7c6ff8b951842100c6c98bfd1a1e2cf4926907503f217d46f98d7f1b5549c65a98f57186e321c6418edb1fca0b5c9384f0799d23e4c6ff8b951842100c6c98da31bc60abc50d8e1d15ce48ec630921f1da62fbc681874909d2300c76d8d8d164230bc4cc8e1aa37334a47a28c99044636545fb528da4ba4a145af920f17fa4a346ff8df30bea07e47c98b951842100c5a991570fb64a046fd8e7f1b26368c6f180dd173e2e6c9348d8d03d646e467483110692083c5f790791db608e44cc8f06a37337fc6f985f503f23e4c5ca8c2108062d4c8ab87db250237ec6c992691b1a07ac6418da31bc60abc24280dd1a5233ac16480f324ca3abc6838edb163a0a6c58789992372441c2148ab515b22aec10f89ef126e4a3c6ff8df30bea07e47c98e7f1b46378c15787e1143638745ca8c21243e2fbc7878c4718ae381460c81850dd6043483c81ff1f593c3e85090fb19a6062460c8f0f021a33b47d6528fa35e3b8c0048e031ab213dc7bd8f4b19e207fc782528da0fa3f92945c9991e2934663ed8b5316be49dc68c8a7106163dd42568b93053614c47bd909d19e200243938e5b21be304c64386e31e094a2616a8f6aa50f2f8c7a54e75867239d2942cb5f167a2ff46878d7f1b554a0e79a8c9a9c7734647a2527d966232a45f68ec7001240e46998e5b18263dac63e858b03c64252931cc8701e634a2934c7db108a0ce47234f079e0e499e4178c80a50348f4050817d1a423daa92ed15724ba4a048ab926724a649749348ab9199637fc6f985f503f23e4c5ca8c210806364c6d18de304561d94574926324da363493e810b1bf638ec67484e907f22fbc76d8c69185e3ca293ecae91bfe368c6f187651e11499e8ab925d24a6499c5af920f1a6e41f47c752819bfe2e5461084031b2637cc2fa81f920ea368c6f18a1b2502493467c925524f94a0693a8b5f241e2ff483e8fe4a4e749cc70e527f9b223ce293ed23b235d49ee7c98ce1110e37ec93cc8351df549de7018f57192a2fb293acdff172a30842018d931be617d40fc907519064982939c42f0a4247e2938cc691e5149be850924b92de3d8a71dce3b0bbe492a936cab904ca3c22935c5df1e8949a69078b5f1a6e41f47c7525b9c76496a932cde319d60b240798d071db62c3c901526796be483c5fe92671bfe2e5461084031b46378c3b28df30bea07e47c98ab924c62ba49328f62a4cf41f47f2526595d237fc6f985f503f23e4c6d18de314362e54610840317162e34662896f105220d46fd863f1ee605f44b18e031b163b8c7bf91af15c631ac8508c451f79498e5748ce10ebe3c0441a8dfaa4c32d5c3fd91e524bf412c866525d97fa343c59e8d7f16be36aa92dc0090bbe49547a29259a13a0b2492bc5311d5d495621785211d5d) (q (ReplayFast.packedGroup 6 0x493483bd1d923a249e46d18b5f253a48cc5fe8d0f167a41dc5a992cb19c24a048a3859f03d6476c738926923ce44fc6b08d7f1b554b2e83b91d923a249e46d18ddd24664b2c96391d923a237745af8bfd1a1e2cf4785913f1ac235fc6d552c7a58e2b9c5af929d241e2ff450d87e113464b246bf907d1fca48ec630836b0b2242845e5818912de2bcc57b91351dea27048a385e524814b1e89f8d611afe3032965cb5f23b247445fe8d0f167a476c965913f1ac235fc6d551e795ce3a8c5af8b65253a483c5fe8a1b259235fc8f3907d0bea3f940fc8c611f2643ec73f8c1917f22b2c56691ff1b06164c3678c9f1c1539c635784031b26398c6c68d809e172d4c7518b5f16ca4a7435784031b26483c0a48a1b13463c2c3f0848516ca4a7435784031b26179423f9147258e39c2785ce710bea07e47c98e7f181a2fe49488af315e244d46098f0b20fa33a454984af1c8e347489192ab1b1939c67388df31afd39c65af8bfd1a1e2cf46d552cba53a2d945a987db2502451c5738b5f241e2ff450d87e125961f84242929d16ca2d4c3ed9281228e1abc2018d9324d24b1c73852cba3ce41f42fa8fe503f231847c990a11cfe06244b78bf915e62bdc77a52c997fa343c59e8daaa58f17d40fc8f931b1a4a7e73f8bf915e62b2c5668af7226e3b742b3821e9ce337cc5af8bfd1a1e2cf46bf8daaa0ef47648e892791b46377494e922f246634dc83b8ce112ca099408591db228e18fc738922f1a6e2ae45738b5f241e2ff43b28a1b253e286c3b28ab915ce4a7435784031b26398c60692c71b0236348f4912318c642844b78f62a58f35fc5b2929d17f239fc7c981f90bea37ca94fd07d1fca3184850896f1ec539c689f8d611afe303283bd22f1a6e2ae48ec91d1246639c483b51e997162e2418883cb24fe3dea77eca2d1df941de89f8d611afe3032738cae70eca3c2293ccb5f167a2ff46878d05253a47f46bf8daaa40f2d4c728511f9c3a0dac2c8911ea5434a746828b5f167a2ff468791fd1afe36aa94ecdff1b464a7494d92a0a51f324c5c2529b9c3a05b404891f8a453325486f4ed384ba399a8f7ce1d0cea18248fc51dd8cea4772956cce916ae19cc2c692ad17dd4aee0b680911d5d4a866ff8b951842100c6c992a1257607e483a91ef16a632c494e8da31bc6286c0a48e1d1b8e30749168bc10d760a1c3dd8bef1a62362c76982d506ca46bc777901f19e232246cf8ae524514a865af8bfd1a1e2cf495091af1afe36aa8f7d1ef19c237fc5ca8c210806364c94d92bb03f241d45ab8f93253a4a3c6d18de31436387459e8b8b171a2e245e0922d12262fbc3508ed31a4e46bc6bf90811f1e34dc44589db240e37ec212863f1d5e2f7466f51efa3de49e294dcc0d1afe4a6c8d7522d8f12202c7574e4f8012412c5aa8e4e9ccb330476d52c393324592956d2ad1db54a7694e92c3243237fc5ca8c210806364c94e907503f24aea944cee11ef62e0c94452c3a53a4b0c6ff928f1cca368c9168bef19c239c45ab92c49ce3368c70e8e7119c22e5461084031b262cf45c58b8d20ea39740fc85f51be635fc8408f8f1a6e276c6fd863f20ee3dfc18582091c06349c84e84a71ee54b165c68b891782244c14387bb1c06362c84e88071efd41de6f18ae317062efc7578d070a6231bc84e8fc90e4e33ac42192b0a45b4a749618e65251e37fc5ca8c21080632a45f680091ab248b46708b951842100c6c98b3d20ea39740fc85f51be635fc8408f8f1a6e222c4ed90771bf60f2c962522d99c22f047bf8ee10c7e0f2c91681f90bea47a469b888b13b64a7a916cd93245a3e4a962c63f1ef54b0e7328ce1253a4a3c6ff8b951842100c6c98da31bc6286c70e8e63167a2e345c492c317de3b4c72191af03f235fc7c9907521023e3c69b89db1bf62f0431f8f7f0b8234bc5ab8912a5873994670929d1bfe2e5461084031b264aec0fc907525832d5c5c68b891782244c3dd8d8b1efe0a6c7578cb9084a368295bce5b1ecd4a7e6fd8dc09bdb308c8975279a35e35fc6064e65a53a39946ff8b951842100c6c9921920ea07e495d52b5977e341a955cbfd1382163495c8fe4a567179491e4e7194c625c4738521997821aec60e8d310f760b5490c4e65a53a39946ff8da3171a2e249598bc116ae4aac94e8e6525662d5c5e08b5f171a2e246548bed0012412c4898bfd1a1e2cf495a83591bfe368c6f18765172a3084201920f1f2637ec83e8f8f24f234da95ac1f90bea37cc6bf8daaa5572fbc9558ceb24ee0a1c10252ab96be4a3c6ff8da31bc6268c5ca8c21080638745fe8d0f167a4aac674867311ce4ad46c98b8f171a3e4c6c68edb028e26e46f652b583f217d46f98d7f1b554aae5928f0d1a06298c60152b3a53a37fc5ca8c210806364c83a81f90bea37cc6bf8c0c9ccb2ff46878b3d16be47bc8d78d7f1b5547be5af928f1bfe2e54907907d1f1e47bc69b52bb8bea37cc6bf8c0ca53b2b4494e52bf977e4abe65c90e4a53b37fc947929d172a30842018b53255e33842cf92bf250237ea957d2af253a2d4c6ff928f1b46378c95d92af253a2d4c6548bed0012412c7278e651bfe2e546108403251e4a745a992af19522fb43938f93256600246ac8e5b1d8e374c6c98da31bc6268c15784851d424aac7c98e7f251e37fc5ca8c210806364c6d18de31346) (ReplayFast.packedGroup 6 0x45865fe8d0f167a36aa90ecb65159a4872970cce1253a39c40f5914722c24b8269acee3067234d28b0d27924aa2d4c77180091cb64582973d1d923a237745fe8d0f167a4b9c9058d7f1b553fce3528c6f14c63fca764d1d9173e2e6c77390711af547d66538b53094e09748a28f66a4fb0b245c94b7f97fa2cf48ec91d11bba482c6bf8dab1a1d4b8697080091ab249e492a8b531cb63dac16a8f7f177e3abc5bf84a70b16304c70184f7151a40fc82683930e4e2e1c59d8b31173649f463e8ca523ea3b245b780f30062438c7c18eeb1936029479a51f59d5e3b0c81d927924aa2e1c59d8b3117363d149318f4b16de438c0ff8be31936432c8fa4ec99eea437c0ff8c871f0547d67af8f34a53f2b945f9c69317e54b8e5c68b89084a2f1c41e4ed3993a3b4a973d2792576495c94e92e724624b8c94e925725ce2d943f084850d76179423f91471ce24a7c0fc85f51be54b8e9718e4f23ea427464a853124bd4b8e94e8b532502451c59e8bfd1a1e36ac90f927925763a8c5b2814925c6002472d8c131d9207e42fa8df2a4bf4a8c92f52e995763ef2973cbfd1a1e2cf46bf8daaa5cb31948524b939e8a2e4c7ba52e39afe42745f6825d194a306467e8d829d931f842429279253a1abc2018d93167a3e4c94f8e7f1ce22fe46dc8339159a3b2489452e1a4f249543ed8b53213a2fb429884a7192e3abc7b58bbf0592396c86a52d990de39542c58f66a557319c3d590a6a4af495c955929d245e34dc4b2888b25b239c2955cb5f25554b7e0478f28a5bb2fb471e92db82da3862955d22f1a6e47648e88ddd17fa343c59e92ab17fa343c59e87651b562ba4784929d1afe487c5578ab7043e16cc77d52aba41635fc6d552d9a53a398c5ab92792576051c967510ba20a442a968c1470b263b828facbc124f22d5c5f68e2f00123abc825842523e949063528b0f0491487e5b2921ea4af2d7c92b91db1b46490493c929b25a1495e920927924aa495a920d29d24822ff46878b3d25b249e451d92aaa5b3476c9188d7f1b5549065af9240a5af14847f152d5885e148470c5241a53a2ff46878b3d24824b5493c925524ad49068ed92311afe36aa96ad29d17fa343c59e92d524f228ec8ec91d11bba2ff46878b3d2482482c6bf8daaa5ab476c9188d7f1b554b4e7168ee0a5a34a745fe8d0f167a36ac6bf923124ae476a967d2c524f1495e93c91e596ae1fec93b828723c94aae8ec91d11bba4aac3b28ce1253a398c9178d370216451c94e8ae91cc62ae492b8cc51ec54aae90592aaa59b319c72052938c7e4a4a955cbfd1a1e2cf46bf8daaa4831d9494e8e63245e34dc55c8ae91e02331441a8c0d1afe48c48a391db24ae1d9494e8e63245e34dc55c8ae91e0220d43af914697972bc457b8248988b31146218fbca4af49e45c58b8d0c7e3dcc0be89631c06362c84e8d3d24ad480e6f192031a0d4b266a08ee09fa32c3c7e84f0b99f212bc77081e3224139d67668e951dc1371e940863f247a48e65c192389d9347fc6c14ea590de46b47528ec921314b0663090a09ac3133c8ae51f39386253470c52c7938625348fb529f8d5e100c6c9929f1f2547f668291fca43f2b2c90e4b93895a2e4a934c86f1c913bf66558efc9d9323942c58f7f1d2a3da2752cd5f1a660c2c0088ea51d923dfa93cd23324f24a745b28e6316ae2b9c91791d923a22e345c48ddd24d2338490f8bc1258e244c67c922d0f76362c8f98a1b063e21442a0913f1ac241a48318e4118c64b046708dc71116276c7389147234a33c42c990a71b3d4b0669b91e71a62477c16a88e718e63bbc6788f5aa43f2b9c90f929d1cc62d7c5fe8d0f167a4a8468291fd1afe36aa8f9cae7253a42ac6068c631afe448c90e52c799c24a747318b8d171248645e08d371226276c3dd91471b16468a934d1d923a22d945af8bfd1a1e2cf493492c719f247cc89f8d611afe36aa963d1d923a22d7c5fe8d0f167a4b1c94e8e632432286c3b2926923b247446ee8ae7245e34dc96090a912de3bea963d13f1ac235fc6d551f3a53a268c60691f31afd4b063b2929d1cc60dac2c884af22424b041ac9147106a3bea934cae7243e4a747318b5f24d24a8290fd25323b6368c9488de31c3a286c90f52a19b4649348ed5269a53a2ff46878b3d1a0a47f46bf8daa9cc71abc2018d931cc641d46c05279a4f248cc9509268a523368c9168beea54347648e88b5f17fa343c59e92a115ce2d4c67c8ea316be32c49078bfd0292286c855923b18a6315c62f8c0d20fa3f946bf92911b06306464482691c92395c84c83650e6e146c7ee52a1a27e35846bf8daaa4d349a493c925323b64a846d1511590de4452965c8091332313a83bcce910f239e439290789c8f1b3c7234dcfa25e373c6045279a53a49e46d1907716ae4b2c8ed92690d764b1c2cf9281228d4b1e8ec91d124f241dc9658da323b649a491992c716be47648e88bfd1a1e2cf473a913f1ac235fc6d552c7a58e44fc6b08d7f18194b1e5b291e723be476c5af9233241e2ff4115907d1fca318461780ff1e51479e64389b924bd39d65b2929d1906497c4dc91df0d762d7c35784031b26483c4d18c0d20fa35fc6f985f503f23e4c73f8bf9226a33a473a525f96ae497c68f5269a45e48cc69b8965157247648e8926915de1d947845269a27e35846bf8c0ca597))))) (q (q (q (ReplayFast.packedGroup 6 0x81269ad2571a6a4b0c9768d7f17aa4b0c9768d7f1bfe34d492b920f20fa3e3c69b89470bfe455c93991ae97ab48bc9188d37128e17fc8ed923324aa4792939cda324e64792945c80925154b0e69a9257241e2ff46878b3d258648bc69b8bd524b634d25ead07d1b563f946bf923123b6145c9198ca719062d5c95d8bed00121c9c6ac90df0c0210947268eaea2cb00348b2525ba41e2ff483e92611fc94b0e69a9257241e2ff46878b3d1bfe368c961925b17aa34d292dd1570a2e41f46d58fe51afe46bc6418b5725363b8c00487271ab2437c30084251c9a3aba694ccef108a320c6944bd5a41e2ff483e8fe524c3320c93052c3a41e34dc83e8f8e9a6b495c8ec91d11a6a4bb46bf92c31a6a4bb46bf8bd51bfe495c2ff91af1b46251c8ab927315d22ae46f985f503f23e4c73f8b951842100c6c98de304561d9466592b524b637fc6d19273172a30842018b8b171a331441a8dfb1cf618fc7b9923924b1496e77c8265021636346fd925b1cf633a41fc852309d2380c76d907917de2fb46178c69193a3d745458c1897ab483c69b907d1f1d4b0e9178ddd246234dc90589470bfe2ae43b291db2466487490f92551d4647fc6c18ca517da00246e68d59258639c45ea85931ef6239484a52c38eca2ae413291e11c8a087a5eacae919c21d7c77c8835228d4ad65748ce10ebe4baa92cd2551c06496493b52ed97fa343c59e8daa9a6b483c5fe8d3525da4ad4738922f1a6e2ba455c8bd524ae47648e88b8b171a4b0c6ee923124161d949068b3d17fa343c5748dab23b247446ee920b15722e2c5c48efd108a4bbc9198ca7147637e45f680091b4e3ce46788ca702920b247518eaf1b0638bc56b8edf217a2b8c5c7520da3b60d4c28b9233194e4aec5f680091db23be46628835241a451a961cbfd1a1e2cf46bf8daa971f07bc62252efa3b247446ee920b24623a8c6c18c5f18d62ba455c91d9173e2e6c96d9071161a35ea95ad2ed245e34dc1328ae915722f548ec91d117162e3495a8d7f1bba482c3b28ef91c8a33145588835228e18fc7b9817d0f3a380c68e92ef23b247446ee920b2462495c28b91db171e2d9490f91df2586087a977d23325763b8a95acbfd1a1e2cf46d552eda41e2ff497692b517aa4bbc95a8ab91bfe368c6f180dd172a30842018bd524ae09945c88d7f1be617d40fc8f931e0e37fc6bf8df30bea07e47c98ab91b46378c3b28ae904ca2e546108403252e30746538bed1c0639ec9754c1d84ca2e7c5cd8c1d1ae635d2783d1570a2e46bc653929b17da320c00487271ab2347478392b919e2458468352ef95d237fc5ca8c210806364c6d18ea324ae2ff46878b3d25de2ba455c8dff172a30842018da31bc61d9494b92f1194e2fb47018e7b24ca37cc2fa81f91f2637ec08588351df149965fe8d0f167a35fc6d552f19bfe2e5461084031b263a8c5fe8d0f167a4bc46f991af0bea07e46d58f931b1a3bf46c188451bfe368c94b8cef190649946948f451706177c6ac8f831dc14bc65fe8d0f167a35fc6d552efa2ae145c6d58d7f1be646bc2fa8ca725362fb40fc80090e4e36346ac91e91e0e3e0c6c152eda0fa3f92975cdfb254720d477c52b5a41e34dc83e8f8e9e0f37fc6d18f07256a3b827c1cde3029233c41e590a718ce2fba8f4c593145a382a932cdff1b464a5c5ca8c2108060b249328eaf1a0e0a6c01191e917dd475e3498c8097ab2f548eb8dff172a30842018d931b46378c3b28ce117fa343c59e8f8315722ba46d58d7f1be617d40fc8f931b1a01b46fd88351df13e0e9078d3720fa3e3a5ead22f1a6e2ae45fe8d0f167a2f547388dab1afe47648e88ddd24161d945748ce100da451c41a8ef89a6b41f47f24bd595d22ae467091d923a22ff46878b3d173e2e6c6d58d7f2462377490587651df23914558921f043e30e42b38fb118962f5458690711af53c1e7ec8d1d19062c647838eaf21be0a6c970cb831ef1475e9078bfd23ae2e4490792e11a6a37fc6d1929b1dc61c9c68e80091ab235fc6f985f503f23e4c6f181490eca2e5461084031d46338455c8ae91df220d43d38dfb0ebe028c8ab92b91a0e2efc7bc8cf11f0637fc6d18de301ba2e7c5cd86731dce32027c1d0bd17de078c6c14d359a6e41f47c752e1a41e41f47c78d3719c22e7c5cd8c1d1ae635d28ebd07d1fc945868b08edb010e475a8b0c9990b1a3c52783d1571bfe368c6f18b1925323c1c5cb4b7f905e4a3e58690dc971f2e3c5c480f3041e361295ccdff1b46378c2428b951842100c94c8d3125722fba5c8cbfd1a1e2cf46d54d3193324b3e587846d0851307655c8dff1b46378c5fe8d0f167a30ec5868dab1afe46bc6358bd4a4f313dc7ba5145994e2d4c43791f5220a399c8a280091b9a4b6296dcad702923ef40f790a49cc32d540bc86831ed607246928d8b1cc2393496d4ec993823b2292bcb5f24ad4a7658691669a4747645cf8b9b25cf1a4c8ae5257a4ae4b9c691929d1cc62d5493c8b87183a4b3c5e087bb209605b46988b9106ca4a3a691d29d25ce398c35d92569723002494e8e6316aa49e45c68b891c7a399c2538fa51ed62e4469152e7a53a4b9c5bf859f228e495c5a98ce125012dfe5bf925716a64b9c6709279253a483c5fe91611afe48c48ed907d24aa4b8469a8fe5253a35fc90e9279243e3a8c6dc91ff1b05) (ReplayFast.packedGroup 6 0x3fc47b18ce112de20d44148dfb216a2d5c3fd83eb21be1d647c451db95e22d849868e991db62adc40491daa1732adc57281491f623fe48538b01217240b43b84d8999d234747eb8f931cfe100c83c8b5d11263b6c2c28d889ff32adc5728149055e3ec485290a719ae07140f78cf11ff24ab498a8929189a39a46748f1e97ab2d5c7338a8d1d861c9c8888d771d023e548a08c1f0ff624a486f8c8d20e635a49a68ce90a463d7483c8cc915162f546a9518f98ca2b948888d77185a3e4c8c7919302f2355467e8e1516c205148118f291d321d549a9519388062d7c61f914118ca2b946168b611d322adc9a891931e51463e7c98e7f1d0230fc8a08c6515ca44446bb8b15185a30e454f84031b2636348c78cd302f2129c4038d551b5633f44c18b6316c2343c493814520463a649768ffb20063fa43aa8973156e3c246088f6f1e523d8c7f88ce1151633a441a882920f237ec416934f2169463e5af8c6515ca2c545b08e99156e464c55b8c6515ca30b461c8a9d1cfe3a042018f6f1e5233a44d49079231e249c0a290231ff63ff48018fe91fe21d548578f631e12260c4b78835105233846fd90b50ff638c41f58d3f1e854d4e55b8f0907923fc29a8cb571cfe3a044e08809183e3b6c3fd8e31190e4a9a9a7c7fb07d63e246e5cdcb1ee130fe6328ae5185a30e45508a9d045605247b78f29214e33f44d490af12661dac81690f126362c047fb8add1f61464e4b986272046464a85acc1f011e03fc85c8b05216a3a2c61f8e9ea69b2d5c58a8b130ff637dc71d842f1b794d2e5c68b6517f1473e5738c61239e3dbc0568973204642929a4c1791a662a34733534798b60e447b75345951a399a9a1c76504563ec478483c91e514d065bb8b2f1b9a413463f910ca65f3294997533f970e1cbc54981c91cb635f47ee8d250c0e2f1c84e8bdb1f493c3e572814509ea3c3a99ed0e71fed4a8652e92a0a6772d5427d85fb105a3dac68b8f3ea673378c6d14ef58ff204dc77a533797d23b3a99acae518ca46028aacc5b072245527d7cec31f5d4cbe997910ca6670c2c725519b96f62ddc8cd5331a1324cbe1839094a65b093c9315229982639249148a92a657326c867532789f64c9a994cb5719622dd45bc8c8713724bdc7ab92fb1c7a3e9a993cca50d9e392281dcb7b16ee2cbc12e8c9d1da62a3481d8ec3264b3b2c76780b521954c8e7ae8f172643332466c9014a33b0fe48ce531f84863294754531d8c3e2d5427d85fb1dda00440e48d33262e355a98dd0a715fe3fe298ccf291ede26a48575317831e00945d15315956e2ba461c8145149e429485387a716023be483390071f7e2a1c844531398ca429c57e9006a6234bec5e7530fa61a32dc39e518f95d233f485290af0f4e463c2f8530d96ae321c4dc90dea08b13ec4168eed208a00428e7cc61239e4282985c149214d4c169828f66a613317c5728cfd1d0e43ea983cb5526024c1672d8ca70012399a981ccff00463902980c4fb18254ade95b8008a5ff13ec7b88bc11dde254c66e89129f23246c15e8e689de72f1432d8ef2a2a3375c8a891131f223f928a8d15118154bf65a08f489dbf375c76f52fb96ae10945e392f9970a434297bcb5716f62dd45bc8b9d170e00243938a8d20aa437c7ef8bc722c626e487b52f5986a48e2979cca704ba1b1c7338e2b1d3549965ab8c83194e187c5c787371a66373486f8a8d084a38f47d250e1987a4382968cbc125a134a65ab87fb125234a2978c11904c240528b0d0a715fa4ab295ccfdd0b8130766879151a2a23752783c9431723187c6044b8f9286302276fcd4b180d4bbe1cb8fb09dfb31e4816520d945a44327c6ca511f194966642820f1e7548e61cb8ff09cf72f041ac8ee0a58720d4961518795d2461c4b780ad1ec6465c74480609c1f0d54707525b8316379a939cc5721f52f561b08ece9c1f2dec5bb8e0e9e0b40cc27e5147a14e49862288693200e42228c3cab718be2ba4850831f20d239bc8c351db986a476a956cc1f0c0a41c45cc8aaaa58b378c1578e0518e62fba93acae5230a333483892a185ee40528a6cda31c3a2fbc8a6818b1a05476e1cb8c291f66195c7028c79200d47f685091e58e76428a92ac77d19563aa269bd0a7241f1a4c803522f98a6317c69d8d9ea5db45bc6a64e91a2de3a425c6cd4b2221397635784031b26397483a8e7f16ca2fe48888d771bae351a89dd11b227534d692b8d35171a4bb46bf922f171a2d9461084031b264bb46bf8d3524ae483c6f985f503f241d483e8f8f1a6e251c2ff9157235e49548f2522fa45e398c91891fd1a6e251c2ff91db246649549504b8d9a6a2e3469a920f17fa343c59e907d1b563e3c7f28d371bfe2e5461084031b2635fc6f985f503f241d45ab925724ea455c28b91af1f260d4c6418da31bc603745cf8b9b17824aec9628ee3028e00243938d8d1ab2437c956842513723abc76d829b1ef233c478a88b919012e369178d371cc6495c9078bfd1a1e2cf45b2907d1b563f946bf8c8324622e349308e62971b476c28b9233194e2e3421289b91d5e477c71e80091ab2495c28b923306a647c406e8765243e48747318b5715d22f0495d92c505360d640a38f79228e39c467888350b1a3be478c8ab71e094b0e1748ef8a47f1e9c77c4b8d96ae2e345c490df219a1c9c8258e3d247e)) (q (ReplayFast.packedGroup 6 0x313c7ae8c7919ae33246bd92f1178a3374489503195ce31847508af115ea429c8188c6115ce429c678822b055e3d746278f1f19922c1c62a92751de635ea818cf9520e635a46788f95227e45047098c1f17320bdc6bd8f3d05f213a46f2506ba61a3b6a6fbcd8d1bee206c5aa8e7f1d02100c0a4814522823fbc60f8ee506463b6c7b5930d152537de6fb8b1318722a8467e92ab214e421c3498ee515f2195a6fbcd9f0c3e090c7548f67193e1cbc54980111aa640346978d331aae33c46fb8c2d072e3b9432b807520d640c49914df79db637dc6708323183e450411580dd1eba4c8478c4df79bee08ac06e8f5d19922a2c80a907919b22ec44f58f1719ba335c6f085851b1d37de6978aa12282307c2c28df704ea44b2988ce5d26aa1abc2018d931b2e17d46168a9f221e3e4c73f934b2622390c6308ae715ba2d945fc91111be635dc9a8881b23122a7c6f993512222100c1e288091db6419c5738c6118d630b461c8aa1153a4c2478791cf21ce42bc7fb8def1265419e6cf824310362d5464389b923a546268c48d3f12e6367c812824321f6354c64f8d3b1a66004469c4add8d5e100c6c98d97221e3e4c73f934b2622390c5738c6118d64d542fa8c2d18722a8454f8e5d1b1a2d945fc91111be635dc9a8931d1b3e4c247878add0bf6206c5aa9309239e354c66489a906c2411483c4adda1ce46247fb8def12e537de5e280790e7941ee40d836120f5488e9118f44a10f429c3498af9200e421c86d8fc2a0f717ec5aa8905208937962a08b15162637945e4907aa41f080c90784dc9d7f3f745e28fe09b7737cc815cd7f166537be811931aa63b206c98e53119cba4d545aa86af0806364c6cb85f5153e443c7c99311222237cc9a88def09f6100c6c98d970bea37cc8888b55185a30e4550881b0bf63bb40088d33231e367c5728c65205639fc2018d931b2e17d46f9911109f6206c5aa85fb1dda0044699918f1b3e30fc63281c91a4a36c4549872f1aee30b46748dbb193a354c67e902312e63dbc66489a9254241e47f0882d1d7d36ee6748e7f1d02450458a8b13261a2fb471e8edb01fe0b5c60f86dd1bee36ea815cf29089a25cc31387a92046429c67e931b200e43ac580902b15ba30a26f7cd8d1bde206c73f8e81080620244e08edb22222d5464389b9261a474c54982431ed6367c1918c3f2282307a6f7cd3f1b3e32941218ea8a623443c7c98e7f16ca2fe269fcc2d15ca3194794844d12e6483e811920f214d4d465b18b6125da304275fc65b1e7d463e30f932ea6ab4d548878f931cfe2b245b28bf8a6ab1abc2018d931b2e17d46168c39153e2a748878f931cfe4d2c9aa86af0806364c6cb85f5153e443c7c98e5d231e32246528ebf1be635fc5998e91156e4d444a38d3f15a632946448b87153e2d8c5b08b5725da304430f932f0e6e34cc5468e671c7a15147ee8bc71f5134fe6c68ad3170e30b45ab8d3f1f620e5c76d8c8713724c3486887271cce38f42a293109a7f2d5c58a8b1315a62e1c6168e7f1d02450460f87fb1a7e14c412e85451bde464c76d8c8721a24bec5e7535188062adc5748b13194a32246c98c2d18722a7c5b18b6125da30449a8861f265e357c6998a8d16ae2b4c6448b8720ce14c42a28f891f4d419e6528e66a6a336349a8876526863ec47848f6318861cac1ae88291f7a419c8455351956e2ba48888d77162a2c4c5788af315a6364c6cb85f5185a3e4c73f8e8122824d44298825d0a8a355462d8def232638547948edb183e189c6438e6f185249ec66b904aa6a32adc616935123263b6c718930d0e4d463e35784031b26365c2fa8c2d153e443c7c98e7f1d0239745b28bf9222237cc6bb8d7f1b3e2b94632918f192a32746a98cfd130605244938145204645047fd90030eaa25cc5998e91156e3fc466b9353128e307c85a904aa6a72a7c5998e91185a3e4c73f84031ede3ca4545907926a63e4c5af8fe8a31f100c6c98d970bea37cc6bf91111b3e31946bb8b65185a3e4c73f8e81231e3fe40bc85311aaa33f45b08b57029205148118e99228225cc55b8947183e1fec8ed8e7f1d02251c8a08c1f0ff62d5c7ca8929247224a4674934d1ad241ca91ccf5d151641e42918a3b1c75476e6c691db24721c9c76d8bed190e14845e790d09ff3100c6c98d970bea37cc6bf8f931cce1c9c7fc8b5f23b53fe62018d931b2e17d46f98d7f231e3e4c6c68b5f1cce00246d3872718ca100c6c98d970bea37cc6bf8ea116262bc457a8c2d1cfe3a045b08c7b261a3a6476d8ab7128e3fe45ea844d0c4e30a40e29006a6ab390c6358c6115ce37cc6bf8b331d2217fc55b93551e523dbc4d493571ec625bc41492c1027e0c7c6148ae1160a401a9abcae70dd21d547fe902521f642ba937cae70eca286c937535595ce25cc31390251cde49ba714c5131c5237ac8964d3f985a399c9a8872723264c3476d534f8012187c6e6932e9bdf2d5c5b08b87085a202476d8c8713724bec86790d11b763cd465e8dee9c2b222c7848f25205e02728c9c3971dca4c5681a80749f132f1c7cd4ebf9cfe2d945fc504b96ae1fec86f90cd219e434428f904b20a631ec3fd8b5716c63afc39e8b7d178a2f1c66e9047179e098452e855f0a62181a85acce1110e4baa599cb331a1d3fa66748fe9162a30b461c8e7f1d022d8474c8ab71e12) (ReplayFast.packedGroup 6 0x307a6f6cded1be635fc89e815f156e2ba45898af115ea2bcc61c8e7f1d023e54653933b108a246c3538edb186a305484583531bbe31246218f1f055e269c32b8fef1cde30a425a8ef9038a3c8c4149029211a41cc4758de51ad1377e55b911115e22bcc73f8e811f2a377c57487650292268c77c8f230f4e33e48528bed269e367a6efd073186a2adc574911115e22bd473f8e81228235a46f28c731e3e269c32b90231cde30a477c81c5106a1e9c6ef8d7aa117465460f4ded9c86145c6f6884512361a9c60f8edb186a30548ca4ded95d2364c6cb85f51be644446bb8e7f1d02488c6f68cab1942367c6a983d519fa0524744914110a2307c8518cf91a5137b60af8e7f1d023afc8a09087183d4c7655b8a9f1b26365c2fa8df326a2444473f8e81263a33a4422891b0d4e3b6c6f68c35156e2ba45898af115ea30e46248c431e3e0abc4d386571c4e45047378c29183e3c247b181c50dea20a484590289bdb37b46558ca71b3e461c7214ded82be2adc6c98d970bea37cc73f8e811f2a2db48a08c1f20e639fc7409141186a2adc574911115e22bd46b48de518e63c7c4d38657204639bc6148f091ec607144ed87a71bbe35ea98ecd931b2e2a7c2fa8df326a2057c55b911115424c746538b57225e37b40b9834f084a41147f1531d9c86461c6cf8cab0c3e426439b8d5f08ea051c7144f0f9d222d543be881b1e1e100c6c98d970bea37cc54f935110361df45aa91111aee39fc740931d09f63bb40088c231a664c84674884512363b6c61a92ff1656390c9178e87260d4bfe7508af115ea307c8a082af1e3e31e49564f0f9ece49546c680111b3e308c6998ae5264233a47878b551ece2a4c8888d77260a355467e930d028a3b6c7f78ee49e1f390c917920f1e1e01247438d5319421b1c6418e9a9e1f44446bb8f0f26123fbc6a98ee519421b1c97f51e587aa479487d52ff9db6321474d53079aa632849834e87a6121cec743530798461b1c6418e9a9d0f2b941ea8cfd1d0e428a595ca3f108a1df440d8b5509f63bb40e48d8b1a4a00446118a931a5e1cbc8088d27201a2cac65393071c1a38f44038ee919063a6c5a492fea6431df48888d770bea3a047ca912f1d26329c6578ca11992289c7218d5320f241cc1ea8cfd1306052449393231ff61ef45fd53239bca35a2955d2ab0f56249c811805b1e2a1cac8034ef3986a464a583cdcd10fe3d1a7e2cfc518d62adc5748e7f1d02100c97a91471db645046428c1f20f63cec2c28e93192e289c5ab90cf207a374c8ce4fc59b3e40c6655861f2132373443f912ea33b2d747a7507ba61a05ca8a3cb130292451c96d500f87923ec2835c9431956421a93acce91cfe100c1b3858d20f23b6c5138c851e8d34de6f9911115e22bd499d89431682367c69b8ca7190a3d2498681729a6f3b6c1cb8c3525ea30a462486571f094bd61cb92f5186a3ecc0a28d36a44744446bb8df32173317c62b8d9f1aa61b1c64191989d7f44447508b1315e22bd40af8e7f1d022d5c8978ded10fe26e46e68da71db630d485c8ebea10f2d5c3fd8deca677329c5ab912f1bda0d3c61184251a4a38f47d44ddf9bf642945e28ddf1b3d3afe6cf861f213141166928e3c9bdb320c6f690ce96db2ba46cb85f51be644443b2814924de3d8c72187a7214a49946cf4b6b8d5e100c6c98d8917f22dac5b68eb525da36ec6cb85f49a9b365c2fa52eda5da2a9c6a64d89a1fe35fc6f98d970be94d568878f931cfe4d545648b6517f14c762fa91111be6367c98e93509bef2b94853531195ca4aaa9aace5d26aa2d5435784031b26365c2fa8c2d153e443c7c98e7f26963a046dd931116ca2fe475091111be635dc9a88b2b103637dc40d84031b26365c2fa8df322222d546638f931cfe335498f8d9f15ca31946c484031b26365c2fa8df322222d5498f8d9f18ca33545c3881b1aee331c61684fb0bf63dac3978a93039234947698d5319fa408c4b984dd0da602bc7ae8cc915164a8483c90450c460f0c7338c931d7d36266c6920f0da602bc6c48cfd028a3fbc7728edb261a2d5454986bb1ed536262018d931b2e17d48888b55103635dc6a98ed30012396c35d8f6a9bef390c6358c6115ce058c6fb881b0806364c6cb85f51be644445aa8f931cfe3a046748d89085a202476d933b15ce3184635881b16aa30b461c8aa1210e0f5467e81491d1245044288c1f21460c8c2c28cf924463daa843c81b16262d5484381492282307c1918f6b261a2a4a99dcd9f04863d9c9868a929b1333a45738c61103644442018d931b2e17d46f98af115ea2d546168f931cfe3a046c684fb0bf64c747b58d9f0e5e2a4c0088db11b1220b499d8f3d19ae196c15e8cf11db6429c0a4814522823fbc6bd8c791f0936262018d931b1a33a47508f931cfe3a0483c8d891126307c76d9141057a052479f8b4924e937de6fb8c61103644442018d931b2e17d46f98b55185a39fc27d85fb263a3dac6cf872f152600440e48db120d6206c5aa84fb1ed600446d88a931a3a1cbc80785fb222235dc5788af51cfe3a0483d8d5319fa05240a291411fde307c8ce85231db64cec66b8c4ea0d741e48358cfd1516408c4b98f5ca0d734bc8888d771cfe3a046a9836120d640346308c6b16562bc457a8c2d18722a848188149124e05148119069228243ac7f789731f8a))) (q (q (ReplayFast.packedGroup 6 0xf548aa90a317f6310440f8f5ca67f47145738c6116aa306c2fa8f931cfe37cc88891031d02450c0a493351b3e286c35e822b1aee452c6ee84031b264cfc6c690fb02c6456c19187fb23722c5458992b919fe340c3fd8d931b1a2cd45ce8f930dd63c2c7e98fd51a5e4c3486f8edb196e30dc4048de1182a337416c8fae9e17170490451b99aa60e4453a83d522aa428c5fd8c4119f233d47ae8ce9085a46e489150fba2362d7c83e8cb115ce31845aa8c1b0bea39fc6f9911122063a048a18149266a367c4d18a1b04562c54589911316ea2de420190fb2476472467c8f0b22b60c8c3fd92fb19fe340c9389077021a46e2938d12324e24cca8cdcbc71fb94ae63fd894d25f732c45ba8b79178e4bec82a8c9921a93c2e58a8b13138244d46708bc125723c2a99fcb5516ee1b3c27d8e48a64f2d5460d85f51f2639fc6f991111d02450c0a493351b3e08ac6bb8b7516ee2de46c98ca5264e4cfc81d8d8d1aa64ca462d83911db6470e40491c29afb2dec5bb8b791afa38848cd8ecb16e6385a7d7d15f021a22c44868faea4472d947c98e7f24224d2c3578bf9183617d47c98e7f1be635fc7409143055e286c0a491111aee444c89d914b1bba2dec5ba8ba116ee2de45ce84032446444c89d8c2d1f2639fc7409143143605241158765222235dc60d85f51be6452c6ee8b7b17422ddc5ce84031b26331c5748ab71f62335c7878d9f1bda3c247b1910d15d23e4c73f8c1b0bea2dec5bb84031b263c247b18ce112de20d49608dfb1c8632947c5932f26920e846748e211cf14d266528c1b0bea2dec5bb8b2f060e4cbc1d08d5f2012388423a8f390b5e41e498e8c5b1aa635549a490cb1d9d3e2e6638f931cfe2cbc6c68c7f111640e47c5915aa21b33844b78835258237ec7218ca52682443413d80091abe11d46e28ab7185a306c2fa934318b635547184dc59b1a37146748e789b8b3cfc6e285af11da41e469b9122a447488c61691111aee2bc457a85f51f2639fc7408d9315ca319467e8f0f214a429c8388d53015a33c46bd869305f22bfc5e08d8d22463e140a38ca31db632f42e491a919f2490c60052239b3e3a645aa92231c8631845738fc502c6456c19190991922327c6a983d5214633e45e08b851fba07242e08c130fbe3b8284ccf931cfe456c1918c6116aa30b47409143055e08ac8888d77183617d45bd8b7516ee2de42018d931c921b3c6c690991db62f74674824f1eba41e46648a8b1aa616146588c87261a434c97d845b0eb24cdc80c4bdd86462d542c28cb1190e4c3493190d325f61d6480c8bdd1e853f165738c6118d630b450d822b222235dc61c8aa1153a3ca47b7931d258248ec9398ce9199241e48578cd319f2354c4998c9f1d9e43c47108fc1035e3154220912305d62fda911cb551f2639fc7409143055e2ddc6c98ca526523b6c84c93271b1942664048ee4a67f2d543418179267e1aec7b54e9996722d7c74c4d3798d24c726f6ccc7183617fc4a38e4322b632948bf934100124b5e5f68e3d25ad4d065bb8dcd265e4d0273cce791e52332462d8d531aaa3b3a98ecf2913523dba787cc65214e41c45808d7aa3232ba40a28a4f23214d568878f931cfe1abc2018d931b2e17d46dd9355269639745fc8a9f0806364c6cb85f51be635fc9a8913d222235dc5648f931cfe3c3c54f84031b26365c2fa8df31afe4d4489e911116262bc45798f931cfe3a047ca8ae9156e4c746f68ab715d2100c6c98d970bea37cc6bf913d222233a469b8e432132145c9118fc5080637cc6bf913d19d2488c6358ab715d244446bb8b1516262a7473f8e8112862d046cf92f51db632148a39141183e161483d8f49192e32846a983d519fa249c0a2902320663a247fd8ffd0eaa21ec42890b5214633e47a287591fae347489c8f4f1ea235ec5ae8cd7253e2c246738ff11d3a42b4620881f1d0942662018d931b2e17d45748ab719d234dc7218df3222239fc74091871b3e32ac4a1861f2132373443f927520d6307c8a0876516da3c24623900e9bdb37b47798edb02663ffc4458e150a2e390c9328d9f20e64aac991876502923be43d38829214a42f49308c449fff364c6cb85f51be635fc89e8ab71de63b6c1078ea11cfe3a0460f91411ffe311c7d8872b25593ffe6c98d970bea37cc6bf913d22223ffc55b8ae91b26365c2fa8df31afe44f45648e7f1d02483c97a8edb041e307c8a08b6d228e31ac5184fff9b3e32ac4a1861f21324c3439b4ded956e2ba45788af30806364c6cb85f51a6e390c6f68c6b156e2ba46f991111aee2a7473f8e810806250c5a08d9f18be461c97a91470a2e3b6c8a08c85183e41ec2c28f49192e32846a983d519fa249c8118e891ffe1d5402d8851216a428c67c8f450eb23f5c68e91391e9e3d446bd8b5d19ae1a4c6738f151e2e0ba48584ded9bda44446bb8df318a6311c62f8c572326367c6a98edb0c3e42643638c85160d37b66f685171c2937b62018d931b2e17d45748ab71a6e390c6f98fc522214c7654f84031b26365c2fa8df31afe4d4489e8f931cfe3a046c6931d1bda057c8888d770806364c6cb85f51be633a499d8e430a2e42e457484031b26365c2fa8df3222235dc73f8e811d7e32ac6508d9f1aa60f5467e81491d1245044288c1f214633e46944ebf99d2100c75f8e7f1d0233a40af9141210e) (ReplayFast.packedGroup 6 0x320c5788af516ae4bac77d8efd1db6246c15e89b91e7e3d5c23a4efd957630d47da8c290cae3bf47c251258762401a77dce7f1d0200341d88edb1af6330c9545319953e3e4c73f86af0806364c6cb85f51b764d446c68df3222239749a58a4f1d3a367c85a8d931b1a3e4c76d8f9182be246c8184e9d949e3fac3aa902302be2ba464185f5222235dc57b8af1157633f485a8d531db63284363891b1e8e21fc6d38e9d1c86317c853902d19e22c341d887830a3233847c84e9d99064bca9a4cc2d1f261abc2018d931b2e17d46f9914122222c545898af715e22b4c72e8abb26923a7435784031cba2a7c73f8d931b2e17d46dd935126963a047ca93191df6449473f8e81128e307c5748c2d1576421c7f890651f66051451a93131b661e0a892c5ff1c853bee6328abb254637ec5748c2d153a39fc7408f0912ca307c77d8ff1028a1ea43b59270a633367c98c85ff128e390c8928c1ea6331abc2018e5d15764a8c6fd8ae9185a2a7c73f8d931b2e17d46dd9351153a4d2c7408f951e12259460f8efb1fe213d43d4876b224a390c63093189d3b3634132856720ca28d46d99136a63349cc98c5125a24a36f46b49072a24b32942908e3f00122fb2843ce7f1d02335c00683b11db635ec64383f901e6330c7a884c7022a3d5c5e78b830a423682938ccfd26313bee6708e7f1d02335c00683b11db635ec64383f901e6330c7a888ff022a356469e8bcea69330b455d86e9149e3fc41d89006a0ef11d479e8deb1f4300947d04e3f9b9a38fc5a1802520ad3e2e5f990069a8b399c0048a8d1b9a38fc5a18025208d2fce2b38abb161a2fca954cb57190626e49548d44a16b2aec0068c351fe1466e0af92f112b23a6a951cae902164a8a7d4c73723363ea2924cdd71839446e6038d771bae351a785c56718513ea66998fa89eb33d447ac860d16b9442e6ac91a29f7f2ba47848f63071a1e9c7df8e892149385e6eb8c1ca5ef369c7344b9596be3a845ca8bf91cfe3e4c6eb8d471aee301a911cca124454d566538e3c9be333a43538e0518e637c2911c6c71d35443e6528b429cbb3974887922326aa2d9497b535596ca4d527d7cfaf1efd457617c915ca573316495c52f79f2639fc9088c1b0bea2ddc9a586af17f237cc6bf92f71f2639fc7409143029244446bb8c1b0bea37cc70b8cab1942367c67e8d529c2f385c60d840322162adc7c98e7f1d02450c3b2914b1bba444c5bb8b2f1b263c2c88d8ab715d23e4c73f8e8122861d946708ef9106a0d646fd511ba236363496192491bf5442e7218ab71f2639fc74091430eca306c2fa8df32222452c6ee8b7517422de45ce910b1b3e42d47c5851720ee456a7c5cae91cfe3a048a18a1b0eca3d8c937896f106a20a46318c45215237ec8918ae319f2423c6a091a29c2f440c7c98e7f1d02450c57b8af3229637745ba8b790806364c70b8f8b26922afc77d927116ea2ddc5bc93310e6e32c45e08fdca4e33634174888b1bf649c48ad4efb88063e4c73f8e81229637745798af72286385c7c59349157e16cc3f0876516ea2de46c98efb210e36345b98dfb224a100c5798af71cfe3a048a187e10b662dcc6fd87651df6452c6ee8c1b0a2e49247215125a4e2456a97bce990d764bdc72a886f22494bde7c98e7f1d02306c2fa8df32222367c8a18a1b029235dc58a8b131592452c5d08b9d1996454c6a98ca11ac2390c7698c8325ed35865728c5f230a429c83880ad1af6428485182f90e7635840248e9d204e1372938cbc1258e48dc1858cb1203d421e8898c1b16ee2cbc88d908724e2390a9a4c5b315d23e4c73f8e8122861d945ba8b791c8a3d8c1a9907722b53e2e5748f931cfe3a048a18149183617d46f99111229637745ba8b791b3e46040cd8c6718be42f47218cf1170e3c2c55f8bc124863f74886c5c11dc1385e2d987e11f26100c6c98ce1028e36345b983591bf52dce49b8ef6a667066c97390bca0ef2f043fd9076a58f2c5458992c6a0ef32c46418b5725f1421e5168845210d42d65748e7f1d02338485a8f0924e3145c8a7510b98d62adc574814918be4b6c853907115fa35ea924cb1516262f047178d0319fe05b492491a2a237446c665920d145a0e846e6900910fe442a785cae91f2639fc74091430eca44446bb8c1b0bea37cc8a58ddd22a6367c6aa8f0b24e23d8c77c83531cce456c6928c8316ae1fec868527195d2052441a87a7105237ec85290bd188a319c6788ae3248646947d7ce2d213d3c2e5748f9319c23be441a83591bf54ae64c18e7ca373387c76d50fb97824cfe23b8eeea5872ba496152eb95d2338429c92eaa3931d548118a4f1872429485381ef205a2bf4580902918963fc29aad10f1f2639fc35784031b262fe49aa8d88a447443c72e9223221e3e4c73f8b6b16ca4d52909d2130b7d4c968048e2126494c9e27d8b5516ee3922911cb6524454b4e969909ea447488c7c98e7f1d02452c6ee8c1b0bea4d2c357840317f244448a191c5220637cc6bb822b02921af450d8d7f266a367c9938c1b0bea39fc6f99111238a440c740914302924cd46cf8a1b0eca2dd45bc8cc715d216cc6f68f63157e47246638b7516f22e1c652934122fe00247ee8bc71f4a14c471851c99c8649cc8e48c9f22fe2f046588fdca64f3a649938e4318c22b9c99f8c9f195a354c891839114ea)) (q (ReplayFast.packedGroup 6 0x421e6c682650ace421a98acce91db645cc61a9315189d4ab66168abb128e259474480611e114bb66788e7c9f23408c7c852499b4a307a5b5cd4b1ba93efe6168fb0a1c32d7c8704d378c3e34da8cbcabb15d23d8c41487a71872317c7df9196a4db2aec93650e1a1c22dac73f8f93166e353c75a924925d9446e5868fbca62f2b9c93951998b1a3812954d30d02e6057c9548c971c3d43868709199153e1abc2018d931b2e17d46dd9351262e32ac3be8b531d51466698b8a9f23321abc2018d931b2e17d46dd935121c2446c40d877d0bea05245b28b5319062fe47b39111002237cc6bb8c231b3e488c67e8d52a1c31abc2018d931b2e17d48cc8dbb153e3a449a58dd71cba446c2428db321c239746d986af0806364c6cb85f5233236ec54f8e91262e4d449a58dd72236057c9568cab0c3e30246e6887f1c3e45da956cf93157605243b286af08062d946418bf9222237cc6bb8d9f19fa4a8c6a992ad1bf543866c682650ace44dc5b28bf8a20b35fc6d552ad99421b1c1b0919a965b354c6bb5317a3324d2c54f86af0806364c6cb85f51b764d44740911b23c62d945fc8af515e24444894924b8d5e100c6c98dd71cba489c6c68b531b2e17d46f99343157605245ca8db32496390c6e2931715ce3184635814922ea45dc61f92db0e7603cc8b05317a62e367a925cd771be64c7c95b8d9f19fa354a83bc4750bf611fc2c9907702a23bc28f1c6af0806364c6cb85f51b762a7c748934b1bae3e4c54f86af0806364c6cb85f51b764d447408e5d15761d945ca8b6517f244448948c2d244e478c6c68edb25463ec46fd83b115d217d450d8765249604646168fb119ae321c6bb8df319622cb41158605255a367c64485130c3e463c65287370742357c6e6900925e211d466491051aa6438471b8c5b1f3a18347ae8f6f19863cfc0578a591555492e72185ff24964b02956cc2d1f62335c57481490eca319467e92e5187e429c6a987a7128e33c47698ef9255a002467083f925ed466673f8f931bae301c6a38d769a6f057c97883a1171d4a96574810b25494c5e2fd881b1ece00440e48d330c3e4c5c6ab511ba2362dac73f8f93166e353c924931ba5da3ad2938cabb0ace440282ecd151aad3a26744905f20ba2a746329270a237446c54f931b1f2639fc35784031b26365c2fa8dbb26a234dc7408f951cba46645898b1520e635a46de8c8316a644446bb85f51be61df47c98abb080636cc40d92551ece474c6cf8011010e308c76d9173244630d48808d52a3334c6c7c98e7f16ca2fe2880d31319f934de98d8f931cfe34dc54f931b1f2639fc35784031b26365c2fa8dbb26a23a047ca911b1cba2bd45788b13162a444488091291be641cc6b48dbd23323e4c73f934b0d5e100c6c98d970bea39745e18e4318021abc2018d931b2e3e4c73f934b1cba17d45e18e430bf62d4c7c98e7f1d023e5483986af0806364c6cb85f51be6444472e881b261236cc0b18c2d15ee2bc42018d3f1f6a021c8b94c019b1a3c2c4e0844305be44d28ccd19905924d0c6e24d3796ca2fe277ec00d1df94d0e12185fb1b3e39e46c64dc5903636cc5a98f9323a6321c76d91731df94c266cf861f26112f0e6168b53222235dc6f98f931576364c6d9931f1b3e2f0c2fd8d8d0ace110c8434e798ace30b455d8ae51f163eca843d137206a1d025e1c81b16a64adc6a98cfd028a42d476d8c87010e474a816cb0f20512aa69768c109f333f1c3528fd0a61311fc7768fa1802234846998d57031e3e8269fcae718c231ac6168f931cfe44446bb881b0806364c69f8efb267a4c247948f6f263a363491d8d53011e332483c85fb19f20d84991882d257e3e62785cc2d15763c2a99ec31f20d233f499e4efb985a2aec2268627224a30a269fc9c11a7d3e466308aeb21493cce64c90dea333465460f4feb9a66004498c5025a04a3eda6a2cca51a89384e40d8eeca633206c7b4531b9bae352c603533d985a30e4550831f09ea41a498d933ca56f206c95b8ed2a4db159c936906500c13ab608c8eaca693057c4228e929f7f3efc989cff10289446e88d8f931cfe2dac88d86af0806364c54f8d970bea36ec74893130d5e100c6c98f931b2e17d46f98d7f1b564d246058c83153e36ec9a8913f222235dc8a08e5d15762ba498c82650ace384c6cf8feb10d6293c77c8db3226e25bc3d39199146a332436390651aa631046238f32a6333e4c73f86af0806364c6cb85f51be635fc6d5934918162a7c6dd935122224d2c72e8d8d26323e442018d931b1a057c5748c831f2639fc74091111aee450458a8b1315ee2bc457a85f515764a8c6fd8efb0232057c64191111aee2aec2018ca725e609846a98c59130633f449381451ff642d476d8e1f10fe0d3c6928e6719a60f0c5548cc91e6631048928ff09df7390c77d902d19063e4c73f8e811f2a335c1d891731af6246c66190731ad236f40438bc31ea223fc44c9084a05b3bf476d891b205a0fcc8118cfd232e354c66690869f233e446cf5313a2363e4c73f8b6517f13fae2b38af715e22aec7f58db31291384e5748e7f1d023e545f98d7b1732384a7c8c15f15e22bd455d8f911db6003461a8c290cae313c6749030a10f3284363919aa05b1e0c4a48b0d19c235746bd4fb5957641947da8a350f062c348164efb95764a8c6fd811902be) (q (ReplayFast.packedGroup 6 0x2dd45bc8b2f173a329c8fa8e6700121c9c546905521be3f7c6118bd722c6387c87b4e5796a6395a931c34d1e29438e0f589371e31453e5aa83231ed54ca6652932f1a2634b28aeccbd235145ee5ba8b7716f245ea722cb7b16ee2cbc3759324a443327c9105345993e4c941d09330a2f7164c5e0917b1aad395e65286cf265e395c69984a726894c8e5af93229e1f05245d08b9d15ca4cd47878756a647352c5b28bf91cfe3e4c6eb93229cd74c941044f0f957630b47878fb0a647444c6878d471aee41fa8d8cc5723613a666a58e5d0d5e3a645af93229bdb424c5514e99983617d46f98d7f1d322ae45699149228605243b28b2f1af236048888ea122262ddc2018d9315d237b47358c8319622ae460d85f51be62b4c8a491430eca452c6ee91111aee2cbc6bc8d811d422dec5ba8b77173a364c6538e45194e2b4c8a49143090a2cbc6bc8d811f262ddc6c991651db6457490693291b1a159c1329136a2bb2cbc6bc8d811f262b4c8a4914322ca3b6c6538c8315d232c460d85f51be605248a58ddd222235dc7508b7b16ea2e845ce8d9f22a6354c76987271fbe32f48ae91229c8b440c7228ce112ca09948a78d8d258e21146e88ee31bf2454c3938a8d059203cc6a98d551fbe3b0c7f1915f21c539ae88e8aab229e39ac56991491d422ae48a1876515d22aac8a78b2f1af236047c992a31bf6452c6ee91651db603cc10792c70ebe3d1493185df1706442a735d1031c8a39ac1328d9f1b1a32ac51688451b9d37b660d85f51be635fc74c8ae915722b4c8a491430eca452c6ee8b2f1af236047c98e7f22223a845668acb22262dec5bb913d1bda367c8bf911d0bfe3d8c7e285b3220537b6574814917422e7499a87571e1e3efa8bfcab9268232948bf8ded00123c2496b896522b54d2e4058e189cd72bbc62f91809ba321146658a2d1ba14c8e6a58b6517f239fc7c98dd72226343c6a38d7720fd4b5e5b292d69c47388c7a44d719ae2181a810ccb116f62dd4660816d010e408486b520d994e48345168dcd10fe387a8aecc6722ba429a6a5cb5f1a9547862b38abb185a47847f89323069a10b478a4bcd85363bbc44c87af1fc1438662b91e49f43206c30f8fa11ecd352e6a586af0806364c8708bcd17f236246cb85f51cd62b346dd93512696375c7c98b951cba4d0c8948c830efa2d4c2fa8df3157644446bb8af115ea3a04201881b24aa3d9c6cf801103922b946118d2524464c849aa8d531c8631647438efd1f5a45829a1c6af0806364c72e90e11a964d2c5e68bf91b12375c5668d970bea36ec6f9935122224d0c6168f9315763a0457b8af115ea36cc92591411cf243845e68d4b17f23a049a58acd0d5e100c6c98d891b2e17d46dd8df326a2444440d8e5d1bae4d0c5a98b951ece3a9c6c991110bea37cc9a18b531f262aec5788af515ca371440d8f67039234942988091213937167218dc51dfa3bec76d80f322c13a9e6cf861f1f4139e66c685671cf241946cf8a35226e1e0c67081eb15c62c346fd8d7b06e23a9a77dcc6115ce31ac77d933d153939ae72e90e11a961abc2018d93179a2fe46c48d972696375c2fa8dbb159a3a44735912923c62ba46f993511f262aec8888e81172a36cc71b8d9f128632ac30f8b8f1b9a21fc81790e1179a352c5fc91110d5e100c6c98d891b2e17d46f98e5d172a3a049a58dd7159a36ec9a88e911cd644a48f18e371b3e187c5c78dcd10fe32ac4a18db31f262aec5788af52062387c98a502f9b1a09942b39137205e121451a913f20ca492461a92591db538de6d98ae91f26364c71b8af115ea3bf476d8ae915762bdc5798e9d2002246c9518aab1bf645844868a59116209840798dcb1e85478e6418bcd17f22b342fa8dbb26a24d2c35784031c86329c6f991110a62399c0048a8d1b9a308c8f18db315d22aec8888d771b263e2c6538f9302be387c9798edb22e6354c61a91009f17363413285671f1644da8f1cf071b3d39ae35784031b2643845e68d4b17f236246168ccb1b2e17d46dd8acd1d2237cc9a8934b1bae3e4c72e8abb1d02444457b8af31cd6478c5749141255a367c93690e1179a352c5fc91110d5e100c6c98d891b2e17d46f98e5d1d024d2c6eb8acd1b764d449568d9f0d5e100c6c990e1179a352c5fc8d89185a4d2c6eb8e5d157636cc29890870d5e100c6c990e1179a352c5fc8d970bea2b346dd8d4526a149b6721926d0bfe363482f861f0a2640049518aab1e123d8c6fd8c1f19c2331448688b11ee2164c0be8d5f1aad4ab65748c2d1f262aec57b8af31b264ab473c8c1f224a363495190011bf629646b791971c8535be217890d11620984298909d1ade3dc26a5cb5f1a954bde6528f919a8e342a5b5cb6b1815352e73f8f931a9549565a992549a97375c6a58c069d8b3b4c64e8ec4a15f308c911518d88da46328e9cb530efa474a98fcb53263d49b661685ff24d9400666c8119200237ea95ece03257a43927b7ce2714692a766328c2d153a058c743931d1ede428485780ad1f2224ca892cabb0dd2293c8928ff09557259479fc5171e114d5e42c8ee0a003042c41a92a31dee4004374505f98c2018482f931d26ae3dba71bcd8d04ca159c89b8f8b9f160d02817c9650a2e44dc784902f0e81458662f8c6b249244fc0a4916125b5465e6358c2d0bfe465c744ce8900c1) (ReplayFast.packedGroup 6 0x2b9417c92b89b0b2efc7bf4dd39a0237a281ed03d1ba62d746c24e919d6e3a426c0cd0f15a635dc6ea4d6b9b7e368c3024da5994a437c3938e3c9af73a047088e5d173635ea8e8ce8123a239746d28e109c6b29cc88cc81d1afe44647518e349d033a0473f8f931ad636045c64aa5954a2a845288aa721213ea66d18de9967a37a472e4ee997c63ba279eceb71e7a3ea47b18d93180e35dc5698eb71d22301c75b916f254e33445688b5716c22d945c38d931b2e17d46bb8ab7185a3eec6a38df320ca375c6cf8f931b1a322465283971db6321c4dc930d1eae433c3938f351c7a2fb464d8bd11f4d4a9e75b916f180e35dc5688b571b26365c2fa8ab7185a3eec6a38d5320ca375c7c98d8d072e3b6c64389b9254d3cf65289350a6372cdc6a7931a9d33401437452a7a54e3b4a7d4cf631b26301c6bb8ad31b26365c2fa8c0716ae3adc9a88b65170e37cc6cf8c89194a463c6998a8d1cce38f42a28fa89ec7364c7b18d931d323cf49914e999816365c2fa8e989ec73d8c6c98e6f1b26445c6874f639816365c2fa8dab1be635fa718d2a71c6139be75b8e9122de2b447378c6515ca30b455b8f63180e4b948538d770f4e3a2477c8fbb1a8e41946eb81e11b1939be52893509d172b9456b8b01160a42f40f78e8a9d132b948e45127a24e2cca569cd471b2e390a79ecd0f1b26445a6a6cd4d1d313d067a089351e793a666d58df31afd445e6d58d7f1b2e445a991ceb726463adc5688e991b26301c6bb916f1f2639746cb85f51ec62b4c75b8e9115a231945728cfd214e429466687a71d12251c6788c2d156e3adc8b78d551aa63ee48028c9d1da639bc614844d00122a3469292eb19ae2c046d38ec31c4a4d445ab87fb1cd243446748c8d1eba33247674ad39c86351a991ca5126a13d8e80289269d1330b455b8ae51d123d8a74ccdd7180e351c6bb4e259c4a41bc6a5cb991ae5397635784031cba352c5978b771836444c2fa8e9926462b4c8888d791b0245246bb8f93228639fc50d8df318b64ca489d8683229644745738e59222644ec8a5911d15922b4c8a49143143605247508b151626331c5d08b9d1ac139666cf8cab1caa21bc72c83a11c42383c6a98c5723ca1f6c8ad514b983617d46f98ad32292452c8888d7716ee329c7068009151a37347618e551c1e454c6a95269a4d2367a994cc5b183617d46f98ad32292450c4d187e1229637745978d791b023e4c73f91111d422bdc5668acb15e6444c6c99329223a37b48898c1b0bea37cc62d9329223a2cbc6bc8d811b264b2c5aa8c1b0bea37cc5699149228644447508acd15963c3c6cf86cf264e32448bd52cb9b1a2cbc6bc8d811f262bd45788ad32292450c15792cb1db639fc4d1913522b6161491391030fc2452c6ee8af715e61aec76e8dfb13ae453c96392789bdb3c3c3418d9f1bda2ddc367847f0b2641747b44ded9b1a489c89a910322b63b743ed92c71bf6049431f8ded0e5e08249498f6a9bdb2cd48068d271bd944d622189c1226949e60928d2124f14ca6569914922861f845978d791b023e4c8888ea115ee2b345658af316ee2de46c98f0f1b3e32949948d8d0d0605e469692270012440c8288edd0c0e18fc6fd4c5b983617d46f98ad32292450c3f0848502922cbc6bc8d811f2644447508af715e6444c5bb8d9316a6316c88e91f5226e320c60d85f51be62b4c8a4914302922cbc6bc8d8122223a845ba8b7716f244546cf92e71b1a0ce49805137a26e2d4c60d85f51be644445bb8e5106722b9c6418b5319622b4c8a491431436452c6ee8b2f1af236047c98e7f222235dc60d85f516ea2de462f847f18262a4c0088e5b1fb2437c7ee8c2317ae3e9470f833916a611fc6098d2109ee0044611872f2012211461292c71d263d2c65093449c3f456c5cb91e51c3e32846a94e519b3e11fc72851379b1a4b9c6cf8e510bca33846fd91371dba159c88151f5a226316c88e8d9316a6306c2fa8df31afe2b4c8a491430fc22cbc6bc8d811f26444457b8af317422cd489e91f51b3e4ccc8888c1b0bea37cc6c98cb116a647d46cf8ad32292450c1578b2f1af236047c98af115ea2dd45bc91451b1a4b2c76d8c87137243445e08b84a6674ccc60d85f51be635fc89e8b5315a645248a18a1b229637745978d791b023e4c73f91111aee2dec5bb86cf24e6058c8ad80d9245239240798cad1db6448c61782d718294cce6c6922722063b746fd80a10bca18fc7b5872f2016403469390931ee62a8c1b690c0a68b07fc864527395ce4b049398cd3268a354a8a2cb5319621b3c8bd51f595a645248a18ea1159a2b2c7874c5b9b26306c2fa8df315a645248a18149165e35e46c091111d422e845ce8c5b23ea45146c68d9f15ca4ccc838925b2205316e6c98b53183617d46f98d7f15a645248a187e10456452c6ee8b2f1af236047c991111aee3a8458a8b1315ee2b345658af316ee2de489e903b1aa6316c7878d9f1cae32946c6922722060e4476e91c31bf63b6c0508d71190e32c45bd8b75010e33049954d7199fe340c71e8531116235c2885cca11acd48165879204a1ef3ef40f78e7ca5cf2e845ce8c5f15d64b9c853525b97e635ea981c541260639045e4925a984b0ce45a98c8318494c065a98cb126022a4c86f804b1fb9309606c88451826309479d51f586722d4c6418cb116f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c46ee8d2324163d5c8a4530ba61635fc90b4c9396a6324c7b48c0d1f0647c460980111b622e2c5c48ef119e22bac62f92911afe37749058149217547c67388aeb18be4a446bf91f12462052469190a6a61739c49188ddd1a464c2c9054f699bfe368c6498f691a0247e46108bee9a03324c7b48f831bfe368c6808b111a0e2efc99c8149236a362c7708cf123bd34066ff8da31c3a4ce40a48d031a0233c48ef4ab395662abc7de4d01a36a0a6c6c58f7a9ceb2f0473a4c219bfe4ce40a48c5f15d6308473e8a1b015a428c011818b1a013da675191ea992748cc7c18c92a3f33874405878923f12c165868b04992746d46928c931ed2129c8fd909ca36b07245a98c12a3f705b40488bce9927362c5c38a9325762fb484e8c930a622f3c5a98bbf1b0a060c7ee4bf99d464a427c1cf8318194a465fe8b3d1665499e5cf8b9b24cd47fe70e91a91a0e2c44681928705363dea943c9151ab236542ef92871ca546a665c8bbf23513e0e7c191ff0672316c2018d9325222fe46c681f923f530865cf8b9b05f232028fdc5f51be635fc90b51d7973e2e6c8eb4bf99bfe4ce40a48c5b0806364c5cf8b9b15ca35cc6ba8693214e31247ab92171afe37cc2fa81f9243241d2948d1ff067239c47c1929116ca34145fc8e7f1f2607e42fa8df31afe2ff459e8b32a5234a446ee920b1afe48426b5cb6523f635aa6c7cb651ad53a066c78e809b7f2d9466d8dbf0c0a30847038ae31b46378c70e91b517e235cc55e81a917562c4463a8d0321ba33c4417869317de1684502880b1bea29448de907d158237244058a050b4230847038cad236e1cdc6af8d3323560c2c0038a8d1aee3dec6a38ce5181e366c3af90be9b9337246cd8c0f226232a48d78beaa263381c6858d47237644c283ed1bd1bea29446df86051b4646d45f88ae31bc606a45d58c7521ba20bc5f78e1d1622340c4058d73140a16843498cf118da2af461d8c211c0e37246cd86a51f92164483e8cad236e1cdc6af8d332356001c5468d7719ca351a83eca511c0e342c6a391bb2262314c6548fc1235e2b145f54fe796ca1abc6cd91bf20dd47465b28bf0a27f44fc8e84e359c6a3f9a88cd11920f93a8e7518d82979f2d945e74fa596ca3e927d3cb651f4d40665b29018a23b2d947f1514b96ca36fa6eecddd23a14ca65b28bf898b72d94610529195ca368c6918149214e31245cf90711af63d5c90c8e62a42f2ff459e8b32a4232ff459e8b32a3ab2aec8ea51df98be2bac8534f83a3fe0ce45fe8b3d1f06477c606921116ca2ff459e8c1d2672052461084031b26485c72181f91b1a4ce40a49311252148469088e7f1f2607e42fa8df31afe2cca90bcb651842100c6c98bfd167a2e7c5cd8c5f15d6429c5998d731afe35d46f98693242e17d28efd1d11f0647fc19c8bfd167a37fc6ee8c0d246639c462f8aeb1a46429c0a4920b1afe2cca7c1d1d123fe0ce47c1929b1b453e0e6ff8ddd181a39c49218f831636347c0a493109f0747449218ddd1f0605249884f838122379a68fc16d1c31490e8e892431bb94b8e8e88ddd241635fc8f5514397fa2cf459951ff9d4647fc6c191eaa3ff47fc6ff93390292368c5cf8b9b22862b94971929b1a3e47fc6ff8da322864b8c94d8ae51662396c6ac904d18fa3e0c9444d1f80122fb46298ca9214e2fbc8f3cd7305f235d2971cb6515ca2b5c5fe8b3d1bfe4ce40a48c210806364c5cf8b9b25c6479c5b28ae51bfe4ce40a48c65214e2e6c5cf8d731aea2bf457f933515ae30842018d931be646bc2fa8c6b03f24b6c68f9074a3cf35fc8f552e39fca42046bf8df3235e17d46358c5f230a07e4853819b1ae641d46ba8aff15fa347c96d51eb97fa2cf45994d1f955e2aec10f925f95822b147e05143a3fe450c8ff8dff1b464a6c7278bed213a3254298925ea287450c81591571bfe368c94b924ca2872d946ff8bc117fa2cf499c81491b4630842018d93173e2e6c7f290811afe37cc8d785f518be2bac0fc90a719e235cc6ba82f90d262bf45f78d8d22862d946ff8b3d17fa3f948408d7f1be617d40fc8f9316aa368c610840317162e242e089151a5e36c468f8f3919d613a42e491571db647ac9719202a2874a44770502b97fa2cf492b8163235e40aa8ffcc0d23fe484473f8f9303f217d45af8df31afe2ff46878b3d1b5530367518d83181947fe5af8bfd167a47fc6d58d0ea3ff35fc8ff8d7f23a22d946ee91432416286c0a48ae5214a066c90e921f23ce087c8ef9165243202b467c92bb214648ca8ffce6323a244645af8ddd24162ff490e921f20fa47fc7f2514398a6319c62f92332486393c5f6529d951e4a728a4d0711af549be55b8c6124dd35e632d9082a397330c8e551118a2e42aa9abcbc126ad33268b28da8a5bf31a44a392de9bf3329c6fc4c8d84ba427a582cc7105f20ec486e4aad96022c1455652b995ca4ae2614c8210c5a394a556cae515594cfe6168fb09ddb3bb45c1933e955b30e40a490a7217a312462181ef21ba2ab47de52e5876230d42728c791c09445e6559096a46b30d400692349cdf489c6c6523598e6239c91a4b3f9ed62cfc6094bf797ee2ebc79653238e5605245728693214e31246238f35a1ba2b7c7d84f5783524a3a953d09f078642528b7d09f100e3de291dc16324752a9e121861f1aad424684288fe971b) (ReplayFast.packedGroup 6 0x58c971d23d1fc9494e92992e2a5133f9491ecb5f223144ee89d8bfca5c7377497187db1c9e324c5cf923d0bbe396c6ac928919e2164c0f191eb1afe4a1490d87db1c9e324c91e85df1cb63564944859319e2078c8f58d7f250a4b8c5cf8b9b1b4648c45f78ebd1ae635d290dcdff24363af48388d7aa47b47ac6bf87db247a371c6dd910525c6121450d8c9324fa46bc6af8d212512362c7388df30bea07e46d18e1d15ce1f6c93e8d5f251630648d88e4f1926316c2018d930b8224546c590411b2a46d43678d8d03d62cf46f985f503f23e4c6d1924515ce1f6c93e8d211abe393c6498c5b08060a6c6019221183246c40118bef195a47fc84a87490b163b6c7b58abf1a612cf688e8d03167a38746818ae7192630648d8818b17de32b465c88791da23cba59ec18b17de32b48d44e71a36a1b3c7388cad212a162c90e8f6a9ce337fc7388ddd173e2cf48a4921a9dff0e4477f528b9926473664f91cca4fb0c2c7708f7b177e0a6c7d35105992633c42c981e3167a4a146bf91ea9b7749746bf91eaa4bb316c2018dfb24b92cf66ee92e301ba393c5fe8d0f167a07ac6dd910501ba393c93e92272516485c6ee8e4f21c63b3421691232651485e90b91031afe4ca48d78d35248e16e41278f4aa4fb44ec5fe51059cfe3e4c0fc85f523d637cc6bf4dbb9b76489c8828e4f03d64a2c6778d3524fa46bc923921d265949f67279211243610b490f927c9b772ff488c8fe4a4fb438c10f523d8fb6324c51d925100120e4c6928e031db24044492923d24fa1f6c6dd85f503f23e4c73f8c5b0806364c6498db91b1a393c51d925100123b6491e8dfb03d6356472d8ca524222ff414d8e2f1ef62e0c67881e31ed63314766932915e62b2c57b913f22762dcc8f08f971c2239748ec90731f292dce3f08b73043d49f67d38b5f24f93b367278b9f173637fc99c8da317de3af46b98d749b772ff459e8dbaa4fb2f2493e528d91b24a347a24e4fa48a316c2018d9317fa343c59e907503f217d46f98d7f16be36aa942cc5b0806364c6c692849a6b316c2018edb24b949165af92451a6a2d546498b311c9e32ac4378ecd1c921cbc0089009184609a4641929522123a6a727ce4f17fa47ac6bf902b24a64932815ce81205644647f24e4f992634d472792bb24a1491635d8d349d032e7c7405149905e4522923cc5b0806364c6ff8df30bea07e46c68da317de499c6318f931cfe377490583a320f2007c92392451805491e6ee920b0746316c2018d931bfe368c6f98e1d17de17d468181f903163e4c6c68e7f24ce491a922c02324893a067409157246134d65af8d34a19f49dc86b4b3b9926329490e8cb119122cec86890cf1b4a349475792511cce2f4412e9282955f318c7ad4ab198c6428a5c5ca2d222d48765af8b531a69446e61d911aa4232d7c5fe92111afe48746ff8da31a6a44645c58ab1155e4a049088d7f243a37fc5588c931a6a368c94d8e4f24a14a0694a8fe52056455c94b924ca52b2d4c6498cab10de4a548974aaf95621aec69a4ab1a42235fc90e8dff1be617d40fc8c5b0806364c83a8d351f26368c70e8ddd24161f842428ab515622abc9408ce10fb617949209156a50348446bf921d1be617d40fc8c5b0806364c83a8b8b1a6a2d4c7c98ddd2416121455a8aaf173e2e6c9408dfb1c8e36340f58b88a48337ec9208c031dea340a5c4cd731aea2c340d486029c8f391c6494b8b9a6a2d4c64992111afe37cc2fa81f918b6100c6c98b8b17122fe46c686cf08fe164c6098d171de12fe65fc8d35242235fc6f985f503f2316c2018d93243248446bf921d1bfe368c84b8bef24ce37749058b9f17363af46b98d74a433486483a4ebd98e23d5a5fcd2111afe48746ff8da317f24a5c8ab4bf9a42235fc90e8dff1b464a6c67c92111afe2ff490e8dff1b46425c5f78ce9223234d46f985f503f2377490583a318b6100c6c98b9f173638048158c631fca47a46c692671eb631c46b98d74a3d3324c655847f23d1425e5fe9119242235fc90e90971fca2fe475e91dd2056455a5fccd3516a62fe42f2928097f334d45fc8c5b0806364c9088d7f17fa48746ff8df30bea07e47058d8d2232425c7f28c93195a2d4c6588f931b4637749058485156a2abc6448dfb03d6078c76392111afe48746ff8d351c162fe462d84031be617d40fc8f931bf6364c6c681eb1cfe368c70e8ddd24161f842428ab515622abc3a48879249a3bda763d15720563b1c5f68d330012393c84a92410c46341c5df90549def3b6c83c8d310472300c77b89b51a05382e6498cad0d9e23b423f8e0a97f348446bf8df30bea07e462d84031b26486483a50979a6a48446bf8df30bea07e47c98c9318b6100c6c9886f0d4e320c0998d8d1db6324c6568d3516a648446bf8df30bea07e46ee920b090a2ad45578c5b0806364c0f190970e6e34cc86f801119d63b34609907519c226644a4521ba24637cc994921a9927324c606cb5f1a69324e649847f181a2b945fc4c0d981a2e7c5cd930b1cc6316c2018d931a462ff459e8c5b0806364c7b48c0d1f06475c5fc4f83835230346ff9339251e31246068dff26722fe40a490a69ed336340fc85f51be635fc5994d23a0ea07e42fa8df31afe485a985cd731ae9398e35d8c92981b324c60686bb08fe398c7388ae526162e7c62492171afe)) (q (ReplayFast.packedGroup 6 0x46666878e911036474a8ffcc93243e100c6c98d970bea37cc6cf91ff1805474e6878c0b23a63a4263bd21f080637742a08ceb084a26e467f8edb18ee0e5c61a91989d3348c45288aa1236a44fc74c4e8b96be378c7d48d471aee301a811cce11c9d47269188a51156e2b943aa8a4f2392408c7f88c431d15345612182751a72345455350e38a26355a90bc9ab21052cb65968c0aa293051c5e0829b1ddd3b4672e8de3184e377467c8daf20de285414d8f7aa6974d2c6ee4f6b905e37fa8ffcc93243e100c6c98d970bea37cc6bb8d9f1a8e49f46c68dd698073a0462f90a6967b09349574e71828e378c6ac90fb20e149f63498dfea20b1aec87d4dbb9bba15046ff8dc7228639026e3c08f12e231c47ad4d7b98ca2b948534ebd99e237742a08bc117523b246548e4124370be46ff52bb99ba244a77fcddd0cea182470c4d79978a32ec6bc4ec9853635947168f789a8346dc6a08f78a277357c7d14e0d828e43ea5b4cc9316d21c9c70652319926378c7d4921f0806364c6cb85f51be635fc90552338392362c27d8de321f641c26d0cc931b413b9e6f18fa91baa343c5984c819926378c90f84031b26365c2fa8df31afe3ea49054b9b9926378c7d48b6116c64072561cde3031e41c27c3c27520e146065738e812301316e83892118b423862875d0eb1fed2cee6498de31f522cdc6a78e171551393e48a8de321f641c26d0cb6316c240729a5c78926952ea66ee80911a3d2e9e5d38ba9178237746d08e191c9a14c41858e03213936865ab84251b421eec39e4b9f9bc63ea46b152678b0a37e2945ce8123bd352e73f8d4aa38f471c72e4e7f9cba34148e34dff9cba378c9598c271ae9487e6f1913f1b1d49766cf8dd51a1e2cc2944d08125114a167f28b309b732cbc59c8c051a112eb66b98d0522954c6e38f817d16a23dca60ecc931bae307498d4d85963638646ee5057992621645e0894d093643546ac90571dc22eb46c2520b96662cc292bca5116662cc2964d2c916854bf66498c8318f64bf48974e8195a246b28a1cde308aa41c2596cb2d1ba946b664981491bc644fc6c784031b26365c2fa8df31afe46d44938aa5200940f66d8903d099a3ce296cca5116613abe6578cad1e57302c6cf8dd4954b378c7d48aa4a13711547be5109849a32e4657831117ed4ace6f18b9920e146d66498de3227e363c2018d931f52449c75b4aa596662a928e3cc27238e41c2804cbc91bce37726dbc7af0a26223c96890fd9a82355a589cb132532378c6c74fe395e22bdc28c51f79ad62c565898b1523ed368e23b8a5d20912b1667488e71cd20af46d44aed95da0be463390a69c2717ec7095123977e05b477051959faa34bc66e883c9eb323fc15c8f58981b30348ca8bef2246363a619c7c5186638128e8ce5d173235d48e88d05184d30f67298f2d097e32548ce4acd88ee44745df816d1ef13ace52e82f720b138ee5688e3a9d4b32ac7524e618d7639828c6cb13231940866438bbf20413b1612e8ec4a5f72d5c21292fa9d53090c7544e97998e33cc74b4aab95de2ae4555523786b248da8c3cab7230d45ae577859122d52dfe63881a916fd438657390e09f1b3acc7c65351959a4d42877cc3d21dd43e656290f8a1d72b148754b5196a2424a66ecb5119b9338e57a8ce2a0e330346d19070984f368c3025079a0f2309a714caa51c514b6e57292daa51b13dc946528785b24a1a8d4c789235135f61aa8d7c9ceb1aec73a51d39906474a5b2cb651fc549965b29264a53f1cac94f4ddb999e376a6aeccdb1ab949be2ff926ea5472ae495152a595724a928bacaeb22e9457e651915e9a7b1d7c69e51b195ce46c27dfcab71f7d45368a68de8a57f1e2495f5289a51243f28c2caeb23094a269448aa4a2db3adc8b64b319d6e4d42755c5a11ca53df64058a050b423df46ad8e529eaf1a4c7ab523da47a3e3a916ce5d1bd24ce40a48ba1173a319c6b98d7505f242ea8f4ccf11e39406680990191972430a5accb5916b63b3a8becc83084a45f26a5d14b1a964742604d14b0c0a341c6d1521d9be6367c6034c0d9c22397672e8c9399263032922c59317152ff65468d951e59494e631818b1ced324e649925310de32ac5fe8c9324a621bc922921d1906302439b8d5f1a6647a468e8fd921be0c2c00881e3245a3aac7b38b9705aa2efc7bc51e9a4a6320c90e8b5f1962324c43791e9195632245988737074237346998db721be4024693901110fe0e2400891b5256644bc74d8f67221227b425382d506ca426c7958fdd010e104c28d8eaf1fbe0cd47754c09a43a32c4649925310de3224604911725b2188c5498fdd02ce46b25fec7db1d4a46d44e1894d179d494e649925317fa450c6bf8e811bba495c90580dd0ca646bc6528db924a24a140048727151a0e4c6e68d591db23f646ca92b324ba487c6ff8da31be617d40fc8f931cfe2d7c945867324ce2e7a945cbef03c64a2c84a8c1911ca0f0c7bc8bbf2032393c9228c99197a2e5c59d4e4f9e5a3cbc67488f52022393c221921118b6426c83c8eeb11a608e467a8f131f0e159c5618577043d2e7e7278b9f17363b9c640521fa43e324c92b9233194a48c489d8ddd2416393c91380dd19264844764821f19e227bc49b928b212a30646668efe97fb2ff47409257257646ba5fecd7f2285495e92b8bfd23d7) (ReplayFast.packedGroup 6 0x5cc7a45313a43e100c6c98d970bea37cc6bb8d9f1aa63a0495c51ff99b6378c90f84031b26365c7d48c0b16d637548ff8e42a0f3378c6ee8c270ce641bc8f9801f095210b46748bbf2012487c2018d931b2e17d46f98fa920f2329c5968eb118161b2c6ea90692572367a83cd2311bc6487c2018fa917da1c9c5468c23174e3b6c83c8f931bae307459d8f9116d62aec2b38a271e92429c61b9312974f330446c90e49d6348c46f1921f0806364c6cb85f51be635fc7d48ca7165a302c94489fb1baa367c938898318823ac2596d21f0806364c6cb85f51bc63ea46538c9d165931de63881a921d14c3e63883b121d145468da913f22a13b7e90f84031b2632a46568ad31a15454604590049c63378c7d48ee300121c9c6e68b4323553cf66498f3ca24f324c8934e259c4a39726c0cc931b012b4e6498ad29a9b324c6a64f6399263d8a83bcc9320ed385e6498e169a8b324c6a24e3f992638fa6c4cc931b112e966498ba498f7324c63d501d99264072821cc932085305e6498c16a0df41bc72e5159a2b239726cbcc931b2d38e66498e389fc3324c7f050479926411a5d1cc93174535d66ba8e5c9d73324c75c4fdb99263f6a883cc9315ee2bc48838c169baf324c6eb4d3b992639b2738d231243e100c35381331a19424672e92311bc6309c66b83b11ea242446ba4ee79aee3b9a8cccc931bc63ea490f84031b26365c2fa8df31afe42046bd92849d172f1c87252319cba324c9188e8b1bc6309c8cc906f1ce2335490f84031f5244fc69d8b5f1ec62d5c3fd8e309a77324c90f84031b2641d46f18fa916be375c6a38d77180d4b560bc909ca46339746f18c27233241bc9188b5325aa1f6c59f52d59cba2d4c6f18c27233241bc74592d51bba2a4c0e48d2517da427464a853121be0b2470c51999926378c90f84031b263ea48cc8d3b1ce23a2c918915119e249f45d48cc71dbd4546738921f0806364c6f18fa922a2324c6f18fa91a763b7c0a28fef243e100c6c9919916a648c47c990750d764c3c2fd8d8d167e466435d8bc11d162ea45a9923114a21cbc54981c9201a34bc6c58c771cc216fa987d21f0806364c83a91990d762f047458ba91f262d4c918881b14a23a5c69c8e4f152636347e98d2f18ee2e9c9874cc7903641d46c685fb1d2d45466bd92b922a241d46638dd51aee324c9188e712572487c2018d9323322d4c5728e8b1b2e17d46ee85411aaa354c95b8b411dfe4b348534cc7a3322d4c918881b198e3a2c6ee8c0b23a61df421293050a6238628a8cc9323323a2c9188dd722a2359c3be8c8325e5398691b8cdc9a77324c8cc8e8b243e100c6c98ddd1a76375c73090749a77378c7d48d471aee358a8cccb5f192646647388ae51d16378c90f84031b2637747d48d3b1a1e385c6ea907519062d5c6bb8d1f00121c9c6ac917d21be386475e8de7214e487c2018d9320ea3a2c7c9923114a205147f78e4d028e31dc6c64d3ba33239c4572923114a22a848da913f1d222adc69d8d77235a39749188a51156e39c46f18c271d12311c8e451ada35a324c7458e712462487c2018d931b2e17d46ee854118ce31647208d551aa61b1c77f51ad95a23fd48d69191214a0d4c91f4d3b9bc63ea46034de7992639c47459231243e100c6c98d970bea37742a08c6718b239046a983610d8e043476251c9a56647246ba5199992639c47458cd5243e100c6c98de31f5244fc5af8f6320ea375c6a38d77180d3bfe91883611d1632746f18eff213e2a347618f5f104241c2738cb5f1ce14b5696a8ddc9ce3324c6f1921f0806364c6cb85f51be63ea47388c93243e100c6c991991bae41d47459231194a187c6f38dcd1a762e3c6498e8b19aa378c90f84031b263ea489f90c71e7a353468750c79926378c7d4921f0806364c6a68c0a9bcf3a2c5d4800924a23a2a738cd9f180d347e7458ddd1dc64d5468f4e319d1637746538c831c62437c29887271c3214845f650b7964242da8cccde31f52351c6bb8c069d17324c6f18fa916be3a2c6eb8d471aee301a65bd27d18053a2e6498e5d243e100c6c98d971bc6309c7c990751d16390c65b8c931bc6487c2018d9316be3ea46a69198996f41bc65b8e5d1bc6309c8378e4f1ce132de9598de31bba41c43fd8b57178247cc42c84771efe17047e98d2f0e7a4c3465b4be38efa3a42727cde30f5e41c2738ce5d12521fec6358b572462294461c921f0806378c6138ddd0a822f048f98e711c9e3b8437b85c104123f546978d270e7a16fc32d82bd19ba41c46ba8edb04c2046431f8da3186a31e47b88be307d638646f392af1c82431c631925319a204fc87584f4a333324c8cc8de31bba487c2018d9320ea2d5c9188fa91a1e3cfc5688e991bba36bc9188a51154246d489f902524753a666058c930a2e48c45289187156e2b4474c8de31bba36bc5738b5f1542487c2018d931b2e17d46f98fa9236a44fc6038ff51b3e13d430f8ac3171e42a4699896f20463c0279fce91103613ec7098a930392362c79f8ddd1b5e318491d885120c6324c0e48d8b1526487c2018d9320ea13ec6f18ddd1f522f049198bcd19e236ec6f34f3fa3a6109470c8bc1179946666498ad11d32378c6ee8daf15ce487c2018d9320ea3e4c5af923114a22a847d491b5227e36346a68ff5159e13d403a923b18ee466455b888b1e7d))) (q (q (ReplayFast.packedGroup 6 0x2efc7e38dd7167634ec5d49270a05305146f18bbf1bba47cc8148dd7167635ec938814515ca319c85352719f2241c4447827524e135ee6f18dd71a8e3f1c69d8fa9194a329c6858d7b16d540a63b081451bc6402486b8fc7243e100c6c98d971f523e4c6c6902921fa35ec95c8b2d1c86442c5b55029a012435c90f84031b26363450a8e4f1bba47cc5df90292592448c1858e03260543f650a8e4f1bba47cc5df8fc7243e100c6c990fd18a6378c6ee91f3177e402490f84031b26365c2fa8df31f52448c6528ca70b82367c5d38dd51db6302c16b8c73164543f67738ad31a16187c87e5303a5ba3772964cfc7243e100c6c98ee715a64b246855029828a2b9463390a69b234b746ee52519bae2cec7c88b431b9a00249284deb9b1a342c6eb8d469eab3cb45ec8f549f8f2b447e38aa5236a44fc7fa518d801a30d48c64aa5a43e100c6c98d970bea37cc6bf8aa49d1f420c7474feb9fd636446f54feb85363dea87eca150a2643f47704ea593564212740cde31f52487c2018d931b2e17d46f98d7f21024a12908cde3242241c27e3cfc72696450c6f1921f0806364c6cb85f51be635fc5688aa515ce3a046358ddd1f5248c48da913f0a823a9456b8c5f1fd6041480492571f6e33fc55d8b0f2052287c8524feb9d4a317c7f584f515ce4c0c8518de3243e100c6c98d970bea3ea46b18cb71aee351c6a98dd7194636bc6c64fc79bc6487c2018d931b2e17d46f98d7f15a22a9427a8ae71f5248c48da913f2606495c5678fb718722aec7e34daf9bc6309c6ee8daf20de13a450a91a91c324a1c7684ea59fd6378c90f84031b26365c2fa8df31afe2b4455284f515ce31ac6138fa9246246d489f8ea518c2495c6b1920b159e3eec7db8fb9200a30e455d8c2d1aee367c87c8f0b1a8e354c64f8b431f86375c6e68c551b1a1cd47e392c12606058c8164ea59bc6487c2018d931b2e17d46f98d7f15a22a945738c6b1bba3ea491891b5227e15047528ab91d36041480492571f6e33fc61c8b0f022640a274dce9b1bc6309c6408f9920de13d4573921f0806364c6cb85f51be635fc7d490a12606314c6b1920b1b3e2d0c6e6934920e140b679684e920dd3f1e5738c6b246244fc0828113205a3f1a9a4c73524213a6e6f18fa9243e100c6c98d970bea37cc6bf91329d4b378c6138c811f3241bc6f1921f0806364c6cb85f51be635fc7d48b331ac644cc7488d9f0fb63a927ccd21f0806364c6cb85f51be635fc5688aa509ea2b9c6ee9231236a44fc6d790ab21522b3c62481051f3132067f58ad11bc6487c2018d931b2e17d46f98d7f1f5232045998d63241644cc74892551b3d4c0e6ee85411c824c0c5584c819bc6487c2018d931b2e17d46f98d7f154a309c7d49231236a44fc55c8c810a2e29446b18fbb226641bc6bb8d9f1aa632ac5a189430d8e373443f92591d364d246868c3720c93fae7408cfd1bc6309c27a90e120de37748d89303243e100c6c98d970bea37cc6bf8fa91fd63abc8388c811ac644cc6cf92111bb22d0a7f5c4f5262e378c61390e120de37748d89303243e100c6c98d970bea37cc6bf8fa90bfe469c599920b1b3e3a446568b4304861f6c7f552118622377488492111ca53f467e890f5206d41e63ed8ea49ecf1df440d8b531ecd3bfe65691b69a9b32a46b2519d9fae34748ce529fa462159c2a08ddd21ae402467f8c6f161e3dac7818dfea1af36145df90d71bfd4b667218b6aa1af36147b592311bc6487c2018d931b2e17d46f98c271bba3ea45868c71035243a427a886b24a6435c52892d915764a7c6748673085a12a400f906f23e6353477f8d9f1a1641e46ea8d4715a62ba46878dd71d623a447c992dd0fb64a3476d50d7a46206a46388f6b161a43a427a92530ec2378c8388d85243e100c6c98d970bea37cc6bf8c271f523b9c86b92311bfe06a47b58b0d1b0a2aec7328e8d1805435e7fd8b2320f233a4339842d0952007c572906f2512435c92e528d9c064a327fdcba91bc6487c2018d931b2e17d46f98d7f1f52314c6338c6918ba497494482751c6235dc6a9853f24e34254989cd5f06164c4a732cb3b1f26487c20184a91cca49c277fcde3243e100c6c98d970bea37cc7d48c6718ba367c6858dd51a8e354c6058dd71dfe3e4a938cde3184e19cc83784a9243e100c59d8f931db623646ee8fa923e631ec86a52d9a0123dac96c92311ed61d8463b8dfea5b34b645918c711bfd4b669188a510ace2aec7b58dff161a3a32989c27508ee3de263bcb0d18ed300e6388c770ec22c8a8ffc8071ef13b9e90f84031b262b4c7734b239eb62c8c78e4ed5986a3b5283ccd4d1bc63774613867320de47cc00f84a9085a33a45df900920f247fc6019231243e100c6c98d971bc63ea49898dd51a1e4b64938923124a613d463b8dfea4e32b4c7218d0b1ace4ae44c1927105c627ec4938c411ff63a7a6a6cde31bba309c339906f23e6007c254842d19d22efc7d4921f0806435c6058b6b1bae3e4c76d8ebb11b22e9c3ac8de31f523774613867320de47cc674921f0806364c7a685b91a99435e6448ddd23e62efc65590d71f262cec4a1912f10fe37345c850d79966487c2018edb1d76330446c8ba7190a435c86c817319362d6c87780411e91300e90f8eff1f26375c69d8c031f213bfe65084031db63aec5d38c850082) (ReplayFast.packedGroup 6 0x15046f18ddd1c82402467f92b314a23fb46138ff320de47cc70c921f0806364c8868f931db636347278a1507f23fac838510da436378c6ee8c2724621504720900919fe3fcc83791f31f8e34ec6528f8724a13fc66858d471bae3e4c6c68edb1fe2330c8864ff1a462294455d8de3184e35d41d88ff0a61f302c5b58dd51c86367c6f1907104ea344a90bcc2d1576159c7f8510d977a37748f98e4f142a485c886521b8a8237747209231201233fc58792b314a2486c9878dfe9fdb3fb47f7918c9bd74acc52892310a823774720900919fe2c3c6f5921b261e37fa6f5cde3184e48c42a08ddd1c82402467f8ff320de4acc5288fc7243e100c6c98fa91bd630d47188f931db6083c8748de3184e48c42a08ddd1c82402467f8ff320de4acc5288deb186a487c2018e311f263b6c10789431956462c7b58c771aea0dc488b87371b9a3f5c68e887f01e636d2874cd0b15a6329c6c88009151a308c97e4e319996378c6ee91f31f8e375c69d8f91194e3e1c7184deba4624acc5288abb243e100c6c990b51fe2159c8c5815f128637aa8c5cde31bba309c91885411c82402467f8ff320de47cc9598a51161e38647e3921f0806364c8c590e9243e100c8c58ccb1bba47cc7e38d5d1bae34ec6538f9106e238c2874d0711aea4c3c67890e91bba47cc90f84031b26329c6c89251151a3e4c6c68c23237143a65698d3b1a16363450a8fea9abb364c7c98d8d1db628546ae4c9b99362a327f9cb0f1fe541a66708428a56715046f18ddd1c82402467f8c6f24622c3c7e38fa9243e100c6c98d970bea37cc6138ee72566377470c8ba91bc641c413a8d12a567497490d92b31aea429c0a29069261e43a45478b3b1eca2a948da913f18563fd27b2cad11ec92cee2a08de31bba402467f8c6f184e4acc6ba921b24622c3c853814521d2335c8da8aa51f52487c2018d931b2e17d46f98d7f21023e3c9878f8d20d2189c4938b3b15ca435c6c68e4f1c3241c45028c6715ae3f1c7738ba91f2631b47fb90db1d02378c7e38ee71bba402470c8fa926aa31ec0044e819d020e449a38f5d22a233a40ef906f1d762854266927f1ef5429e90d8c6715ca429a86bd21b18ce48c463b81452175344e6528d651a2646da804d00921ae487c2018d93165a486c9388d8d25663f1c90f84031b262e7c9648de320e22cb490d8cf11f8e487c2018d9321fa378c8388bc90e6e357c1858acd1af543f687e8cc11bc641c45968cf1177e2ea423b8f790b82021c87250fd9dce2b4c685851321f94b2690f8403165a486c9388f931db6378c6138d75160231c483892c919e2364c6cb85f51be63ea45d4931917522cb46788bbf179232945dc8ca516861cdc6af830b15992ee6989909517723de45cd830aa63349746cf8a511baa343c98c8a51186a48c455d8aa5236a44fc0af8fb3206a302c03a82d71866401298cd3191d224bdc6058ca723fd2e7e5698d77173d4bde61a8c6905ae4bda98ccde31f52487c2018d931b2e17d46f9925d08fe448c1858d2126314bde9188abb0f522a948da913f1f663ca43379004a6272efc98952719f8e375c69d92f724e143f64478d56a59335ec6f1907117524b245968cf1177e377423b8f790616380c96e4d4188ee3502964cde3184e4b248378fef165a486c6788bbf243e100c6c98d970bea37cc7d49231192e35ec5d48ca51a1649746a38a511bae48d47c98edb20e211dc7bc85c1010e4392964cb2d243633c46f1900921ae3f1c90f84031b263ea49648c95192e43f464b8c95177e378c90f84031b26365c2fa8df31f5232946538d0b24ba367c6a38a511baa375c6058f931b1a30b484850fd9dce2b4c69d8d771a163e4c6c68dd5195643f460552c99bba47cc596921b19e2402486b8bbf243e100c6c992711b1a285496491230616380c96e4b2da4622cb45868dfe965b378c80490d7177e487c2018d93184e3ea45968ba922de30747c98d8d1c9e40a476d907108ee359c6f19009165a45bc65f8a511bc6487c2018d931b2e17d46f98d7f1f523294653925d251246647828dc6997f25c461390d7243e100c6c98fa9183a36347c990291db632fc6ba8c71177e29448388ffb1c9e2ea423b8f79061617046af8e03235635dc6f18ba9243e100c6c98d970bea37cc7d4909f236e355492e89fb25723c1479b4d679ef241bc5d385c0a05340a46f18c27246231cc9598d75151e43a28b7d02924624c3c6ff50859ab2435265fccbf17522efc72789ab210a021c86a5083a10a420c00485c122dd2cb68148fc724623b9c528930f1bfd43f65288c2d1c9e2efc848d2311576487c20190b51fe23b6c46c83f9212140a66f190091f8e487c2018d931b2e309c7d481450ec240a48378dc721fa2cb45698e4316d632846558d672572342a87ecde320121d84613902920de371c0a290d721fa2b9463390a6965b378c90f84031b26365c2fa8df31f522cb46528ca725723caa87ed21f0806364c9388d8d21fa2ea46bd50fd9f8e487c2018d9321fa378c7278bbf243e100c6c98d970bea37cc7d491ff18163a046ea8d9f16864c4c83850fd95a635dc5cf4d7b9f8e487c2018d9315a635dc5cf51ff9c9e2efc90f84031b26365c2fa8df323fe367c5cf51ff971637346af8009061647fc84f4e319bc63ea46a38f9116d635dc7184dc798d2371c6ff52719bc6)) (q (ReplayFast.packedGroup 6 0x3034634925f1b1e0abc54f81c5258a38241478ce3159e15aa8a1ce071afe42046ee8f77229635cc50291c122862c2c3428c0d243e302c5b5934b1baa375c8b38ec119e20be47258d9f122a259c942844f2091450e6ee8f771b1e381c2368a8f26aa4b1475c8c35185e450a93ecddd1eee452c6b98d8f252e38746818c0d18f2487c1d18e071646311c62e8c6918ce4d2c8b38adf24fa11dc6bf8ea31be6306413a85f52442216460b527d9f624a229a5ce071172071475c9143a2564a225b2cbad20e13dde60a8c35185e4712695c9c310b2392c6958f76a6ab487c6a58b7f181943b660b85f4a5e718b45d69070a62f429c50d93169993429c7218ad31992305a5c7cca719062d846588c890c3e250c5c792f30e6e0e846e690ed00123f7c5f6935517a22d92853cde31bba429c8a1934b24fa35647f98e19177e3de423b90709fe7378c7f98fc7140a41c27e3cfc717523b9c5288d3b24fa356476f8ae51bc6429c9a59143243e100c6c98c2724623de45de90711aea3acc5f98d8c975349f46ac8edf15ca2ea46f190a72696450c90f8403184e37747d492310a8232a48918ce1183a429c6548ddd168e001c70192dc968f429c6548de32696450c6138ddd168e38647f98f2f197635d47ec8c5b1dbe2b945d48de3214e4d2c8a1921f0806364c6cb85f51be635fc7d4923109d248446c68bf325113f666f190a7195249f46ac934b22862f247f98f2f197a41c45028f7917062f046a687271a4a3f645cb8c9921a130766eb8c1d16d62aec96e8a8d1b2a316c5a3921119d239c435381331c3233fc8378ff3161e1a947978cbb20e235d45028bf31ef237045e08edb08523dbc9724b47968e49f2891d27d1ab2429c9a591431bba3dec891829b1c3149f68538ddd00121cd493e8ca925b949f676f8ba91bc6429c9a591431f8e487c2018d931b2e309c7d492311dce390c69d8a5116d63e4c657921118b641bc6748e710d4e04cc6c68edb24fa110c85a92629dbf429c7e38edf1bc64d2c90f84031b2635ec92e8ddd168e002496e525d95a64974685931320e135ee6bd8ddd16fa3862552c29b1ef52d1e6f190a7177e4d2c8a18d591ef211dc838525da14e3f1c76f9143243e100c6c98ee715a62d0c6854b7d9bc6429c7e38edf2696450c90f84031b26365c2fa8df31f520a6c6a68ec90a6200245468b7d20a241c47f98d1324ba368c52e8b470c0d2ea67e38ba91bc6487c2018d9315a635dc7d48d629753429c6ee8ca925ba429c6548de32696450c0048a8d1ab236545d48bbf19723de47978bb520e12ea68538ca9151a365462d8ce9001235641c98de319e62ea47c9934b228633dc7e38aa5243e100c6138ddd2462150470c8d8519fe2c3c7f98f2f18aa32f465d8edb20e235d42368c2f140a2a3c7bd8e0519c212244d38e27204e354440b85311e623bac8a88ced1e493fce6f190a70b4241c262dcde3214e4d2c8a18c5b1bb92ea66f18dd71a8e35dc7d48d6298b73cb47298cb918b5429e7e390a717523fcc3d487612566294461c85411bba39048048cff18de48c45878c6d154a3f346348c2d1e1a1a94531808f1f9e3f2c78d8fd118a245443338f269e1b378c6138f0d20dd2ea66eb8d3b17523e446f58ca524a13c3695985411bba39048048cff14a23fcc1a684b51f9a3c347278c2d24622aec55291b5227e3ecc56890049c9f3e4c528921f0806364c6f18c272462335c2b3800d0762363476d8d751c9e0fe45de8cc31d1d3c3690f84031b26378c613923119c23c348378a151b1a3dac2b3842d1e293c366379231161e2a943528a63011e3f2c8a88f0c9f9b3e4c7f98a4f24624acc5288abb0a82378c6ee8e41201233fc6378b0f1f8e3ea490f84031b26365c2fa8df31afe42046138fcd1f26429c6f18fc7243e100c6c98d970bea37cc7d48d911b3e342c6fc92b314a248c400685411bc63774720900919fe11b46c891f318de2c3c70c8fc7243e100c6c98d970bea37cc6138fa91b3e342c6ea8ad31a1e302c77180091ab241b46f18a0520e141b68368b991aea486c7bd8cf11c9e43cc6c689a71da941b66f190709bf337545698edb1a1e302c107921b01e637e27e6d06f0d4a298c7e68fcf20da389c91a8edb1e06338494f8d8d1c9e051c23f806d085237ec66b83b1254635d47488bbd198636047f28ba9194e420a781d0a72566378c6ee85411c82402470c8fc7243e100c6c98d970bea37cc7d48f031baa35dc6cf8ad31bd64b645d48b431b9a357c004830b213e2f9c7bd4f039e062ea46bd4f03981615046ee8e41256648c48048cff0d4a2c3c6378a631f9a38646bd8ca714a2378c6138ee3001235647818d75177a38ba781d2311bc60ec48388f03140a33c47bd50a79fe605142a08ddd214e390290dcf931fe6293c91892b314a22aec90f8403243536466f18ddd0a8239048048e191f8e4b646c88a0520e136466f18deb1bba47cc7c98ff3149e48c49598a5115763f1c90f84031b263ea45a18dcd1abe00241858d911ef6360490d52d9a43e100c6c98d971bc63ea46558ca525b1486e3ed92b51d2137ae6f18f869fe748c42a08de31bba39048048cff1c323f1c90f84031b26365c2fa8df3184e3ea47f9906f23e637ac90d930f243648c42a08de31bba39048048cff256629447f68c271fe641bc90f84031b2630b490b8ff12462) (q (ReplayFast.packedGroup 6 0x3e4c6858bef1bc6381c2018b7b16ee2cbc9099201240a33ac76d8be117ca3dd47a28f7f09b2083c7354be196f62ddc2ef84f71ab2406c7bf8be11d952c9e7d4916b1a8e375c6858bef183617d46f98de31436381c2018d932226343c5bb8b2720ea49a47d4916b1a8e375c70384031b262c9c83a8bc125364bea934cad318c646c491d8ae71aa62aa491e92e32156328428b8db9245a1aec5aa9268a5f72e1c5ba8b7925f62d5c82a800925aa3e92593cfa91bc62fbc94c8d071c0e100c8b58d471bae3e4c59388e71db633040478e1d1792340c6598a1b1b262dec5ba925315a64a6c6658c85194e326c7714aef98c62bbc8554ccba5c6444a593cfa91bc638745f792991a0e2f246818bbf196645ac6a38dd71f26286c70384031b26444c6878c1b0bea2dd45bc8b5f155244647c78b2716be3ea470e8bc91a0645ac6a38dd71f26342c5f78c1b0bea37cc6f183a31436381c2018d93199631a49298ad32076354c95c89fb1b3e3c6c6528c7320423b6a593cfe524a62b4c94d8ca71dc640840048edb20aa31cc5a98db91be635dc85383a313461394473897112ca3c8c5938f1b1cbe31746338cf11aa648ac6cf4b719ab22d7c7d4929b170e2dd45bc90551efe2dc48d1829b100e42741c98d25202224945c9521390b23ea494b8bc116ea2de46588b570ff6484c6b6901f201a0c2c730516b9aee444c5548d0ea40331bc9004d0b9f522fbc70e8d0b1792340c4b891591bc6381c2018d9317422e748b58d471bae410450a88591b1a41d45bf8d731ae941066858cf925f641047d4916b1a8e375c8a68e070806364c5698bef1a162efc67c8c1b0bea37cc6f18ba116ee2e7483a90c31aa64ae46cf8e191b1a2dfc6b98d74a083444c5548d0ea2d735dc8898d0f16be41fa95ccfa91bc605248b592b8a187342c5df8bc919f232747198ec32082430a70ccca5265e34cc7194b4d96ee2cbc6e68d59209a42546ab8f7b195628543ed8c7e9a173ea46838d0b17de48b453191591c3a2c446818cf91c0e100c6c98de317422ddc5bc8b9d05362d342988b5f213a00246ac904f20a2181c70c8f7b1c5a164c6f48d771a8e375c6c68b7f1ae635d26f4d1131552343a716cc1b0bea37cc8898d0f1b3e2aa25a6d14d1c0e100c6c98ad31aee2d3270ccb2f1c312d368898aa91a1d342e7d48bef245a298c8ac8e1d1622340c8a68cf91a162d3470384031b26351c5698dd7194a48247168d64969b35dc8898aa91a1d481e5af8b77165e481c5a68dd3921a3ea494b8c9311622f2458d8dd31f522fbc6378de92672121470384031b26342460d8b39166a2e747a58f7519d233ac01d8e4b1cba33a44588b1b1ba63ea45f78c6f1bd24ce41d18c1b16f62e8459a8b77173a402c8068d2720263bac3fd8cf52126337c4f390c521822114992903b18a6327c78d8f1d0046390c8f391689c970e4c1048e4b06fe3c42725d09d1c963dec8d18b6f15c633d47e48fab0046414c76c8e431cda424c5ff8f932412337c6028edb138e2ae46c682651a612dbe1048de926720e8c5bd8b7519622dbc7cf8c5323d23dea685ce070806364c5ba8b791a1645a45698dd7170e41d49048bc106162d5c80f522d95ca48b2861cb7b17422ddc12e8ecb1d9e02d48615085a10a3de28b5cba1173a0be49624e198ebe1f6c5a64f5599e233a47ad52219f5238746838b111a0628548ac814708fe378c70384031b26444c687907525322fbc9108cbd0b923d5470c8fa91bc64a645f78e1d1622340c50d8c1b0bea2dec5ba8d471c86447c870916b2476354c6dc8ca3021a38d464191789c3335dc5544f559a9a32a45468d951ea948867d48de3142a456468381471c0e100c6c9907525322fbc3528f931c3a2c44681847f00da2ddc5bc8b2f1db6480c88f92211aee2b4c2988d4d0012413c82886071fe72d7c5a65221a2262aa4687521d9f52378c50d911f18be39da962cd731ae92aa65af907ea34346bc6bf8b331836390c6a3521f94a22a8490f8e071f6230b45f18ea323422d7c88c4be396662f8c8994b178046062c58b4c07965e301a7cdcc891f35385e8538abb267e45945568edb1a96100a6a7c15f24452cde59b8d4f1c2e2aa27a9ccaf02663cb26a4c78910164472608cd4918212d7668e8fd7233a2d742838f529ea310947454d1b9e5a346c7a84dd59baa343c598522b84ba48aa605c5a105b2394a704d0a702922b94852524f9aee429c0a48df3249d450e853814915ca319c8524ce79946043479752d58a624272895ccf71bba381c7bb84a905ae3ae48959132a3831fec5ab8e3aa4fb3ae4721534b9b26100c674834910f2093c6d48ddd1eee452c291921f181a4d2c9aa882f22ce49f458591c0a697364c2018ce9069221e41278da91bba3ddc8a58d731b1e38746068523243e381c75c85f51be635fc9a5929725aa364c2018ce9069221e41278da91bba3ddc2918eb90bea37cc6738b1923ee450c7048c0aa5ab341c8e08d0325aa341c94b8c0d18f2487c1d18c69185e2c8c9628cf105f2487296ad289186a4b148b2927d19e20be490ecceb177e17d490f8a1b1c0e11dc9298f79061617046af8e0321ca325c8db8d0b243a351c96a8e42a6973ae42fa8df31afe381c0e28a512415459e45c882f22cd2dae73a8e90981737cc6bf8e0724ad382663c8d930806487c61d8c6d185e) (ReplayFast.packedGroup 6 0x3ea46528e3f00122fb2745c33d1d15469e8d3842897cb429c50d8e1d17de494c68151a78b9e1e0a59ecfe7181a2cf460451139792341a7d4cfa92226469c5f28dcd211e306c2fa8df31b3e2aa4687514197821aec7704fa99f5238748a08b871bc6286c62f8e771a062b94851923d234e47e45f28d5902920a6c05692ed1ef548f68a0923d22b21d7c3ed8b8715ca2f94828904f1f52378c50d8e1d16ee2de45978c5f1cee428c6818cd305363fcc303523d970e2b947d48de3143648f46dc847f22822e1c5728fa91bc6286c0a48e070806364c8898d0f18be428c55480ad1aee39f46a38ba123bd36e66dc914118be44428efcd8d1bad2e1e5c38fa91bc61d9470384031b26306c8ef8ba11eee3e4c6c68c6d028e285423f806d20ea45646fd911f2546390c5ff8db898db31b48ef8cf11f52469c8fc8be51ab23b827bbcdd71a8e35dc7bb4c6da3be2e846788fa9234e47e45728ad7170e2f946ac8e1d1bc62b8c5df8d0718da2c4458e8ab31a060a6c7bd8b811a76317c88f918125b645646e1925f1d052e065f28d591f52469c8fc8e1d177e341c5888d0305363dec5c08ae31c0e100c6c9922097432e845ce8693258948869108d8c9b87381c2018d930fb628546dc8d8d1bae2ffa8efcfa91bc605248ef9141970e381c2018d9315a635dc7bbd1131552343a6eecf771bb92c5658a8ddca3ef47dc6ee4e119c2230242428fe29c231abc70885412282370a963d2c71bb937c66f88ddca24344846ee4c15982a37725c3d1a71f5247bc6548b8717ca41346e68e5b16ea2de45978ec317da1c9c5a9905522c6437c6418c99211e1f6c71d8c1309d231f264ccfa9234e47bc6548ec317da1c9c5a98b7916ea2e1c5f2905522c6437c6438c8319322a346ca903f209a35646e68e5b165e423c5df911d05363b5c23f81671e5a3cbc4078f6c9d872d7c5f28ec32682306c2fa903b249e444c83f8d0e9d87444c6878ec316be41fa761d1a71f5247bc6548bed0e4e0e4c5468ec316f62f946e6908f183617d49274b7ba34e32a45c38b7b16ea2e845bb825d22d63b3c76580412032320c7ef4be5a34e3ea40048be5195e34648f78bec9a3334646bb91131552343a68ccd1922b209ec60d85f51f5237cc6f18a1b1c0e100c6c991131a1e2b4c87090a91aa6145c91e8aa91b72395468c91591f52447c573827b234e378c50d8e1d18be48748518d0319a6457a72acd9f16ee2f9472a873704f62dd45bc916b1f4a32c45a98bbf1fb92f9668c915904f6381c2018d9322262f9498b8ad323d642a25f2cd7722262aa468753179f5200248d38ca923de2fb268cc009234e3ea468c931719522fb298bcb5f262d435665c8bc70936435298bcfa9234e346498b8ca317ca432c37592011f492f968d38ca319622dec5ba8c8317ca3e7465c8fa4a62f4c5c70384031b26444c6879119234e306c2fa91131a1e32b4927907ea23344645698d7720fd480665c82c9240144667d491a71a321cd443f862f2226343c60d85f5165e41fc88c923d249e078c5528db90bfe3f941888c831e92394c6ed90c911ea3e92552cb5319622dd45bb8b79212a1cdc6af8fdd0616469c7d48d19177e1f6c5528fa4a62f469c98b8ca3195a49da98bccb1234e2dec5ba931719063e7465c8fa517ca381c2018d93183617d468591131a1e35dc83f5317a226343c98b8d7720fd49de8898d0f183617d4927907e97cb09ec8b550cb84f618bc8d38b7b16ee2cbc865531784f618bc8d38e070806364c60d85f516f62ddc5978ad3262e354c8658fa9234e34643758fa519720b2490050cb9d963b3c17590caa4032efc86a50a9a34e3ea46f18a1b1c3a306c2fa931715ce447c6a990a919a604148af8d029a17354c98b8ad2a2d7469c375915e964f327464651a7a34e33ac59391591f5245ac6a38dd71a162fbc70384031b26378c16487fb1a0e480483a51a7a2d6381c2018d931f522c9c8ac8d471bae2fbc6f18ba1173a469c42c8a1520ea36345bf8d731ae9469e8b58e070806364c7d491a715a62c9c8ac929717ca177c27b927717062dc25f2d16b1c0e100c6c98fa9234e2b4c5939159252e351c6eb8f931a1638746f18be51c0e3ea48b58d471bae3e4c5939159252e3d147ba84ad1d7633a42018d93234e2b4c6858bef1bc60e8c58886a31a0e397c5df8cf11dc20c2c95e85c097cb340c5e48be517d2341c84e80090e4e35647bf92091706481495851a79f522fbc6f18a1b1c3a469c9298d02a34f3ea48b58d0b183617d46f18a1b234e3ea45e48d0717de318c5939159252e45ac6a38dd71f26342c60d85f51be6378c70384031b26444c6878b7716f2484c83a829b0dd648b4900920519d63b6c5548d9f193e4be464f8fa917de2f246838c6f164e456494b8d0b1bc60e8c5bb84d91afa0e8420590951eaa3d3297ccc8725f22e0c86f90d3219a01a428f87591c8a2d343038167240d4be69098fa91792341c8b58d471bae381c2018d9320ea378c5f78d0b164e456494b922d183617d46f991131a1e2aa46cf8c9f247a3e4c9028edb240233ac3758765165e2d7c64392f9157e2d4c6dc92a3256a37ec5f08dd2a5f332c45ba8b7925f1469e8d88d52a4273ea45f78d0b183617d46f98de314362b9c9168ab119a6484c64f8d9f234d484e593915910b22f047d48bc91a0e4a5c8b58d471bae))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea45f14de39bc637da591cb2f164546c697691b0a0af3ea482b4b699f522da27abcf57214d497e92f90a69b433ea46d0520b9f52482a6b1cfa91ac52dde7d492569d5f3ea47575253a5da494a576cde315d9331e6638b36a5133ea49445205a40a429a99fd33f214d4b965bb92e4a46b2ddc91a5323a646429a947d28f214d2c1658290a6a53b4a748534b7f96fe429a5c6cde3171948ee976923a9f433ea46498fa09e7b3ea479e4aad955a429a937d26f214d37c65bb8df0a1c34bb48704cfd9bc633f2988cde3262141de7d490769a8b3ea46a251d5a3aa429a555caa915554b0e55492c2a5472aa495152eb9f262aa49754c3f987e429a7dfcfbf214d2cce7d48b32a63b2e1c98e52a595524a9299acde32669455691e9154988b311485352cfa09e4b3a96dd2db214d489691290a69797413c5e55227a44e429a8d9d2ed23652e967d48ba4a5334a648534c7b9f5231ea8c2cde323092de66f18cfca0873ea48214fb19f62429a8b2d165214d437686e90a69db73b6c7c95175a2ea429a73bd2ed1ced43fe7d490fea0eb41d459b4ec19d822cda7f0cfa91fc1411e7d4904697473ea45d14dfb9bf63e4a6c6cd8d166d36ae7d48daaa1033ea484051339f5244ca883d04f220d3f067e090a69f933f248534fbd9f7a429a8bbcb3722ee429a73ecde31cf92fee91e8bfa964b2de459250bd9bc642f285dcde3217542ae97690aaa14b378c8524f5d970e3d727adcb2f1eb5428e97690a2a1434bb48504f19a09e146272fcb2f1cbd3cde5978f369c0b2ddc7024f29970e3ca2791cb791e453c865bc8f209e3f2ddc78f4c4f96ee313a78ecb2f1e393c6e5978f1aa2b3456478c4f17a2b23c5a78ad1591e293c4e8ac8f129e132aa47844c31a09e10a277ccaa91df1386e7d48c9311053b965bb8d971d7236a47728c35072e30245908e1aa277168489d8c30a6a32f7c9a84af7a09e2bdc5788ff2a0a33ea439a800720a2406c5a78b5920394ba69768fa915ce2ac40898cf718d6365c2fa8df31afe4ba48cf90a715ce31ac55d911b1a95467e6c4919ea5d33ea48538b0f24ae30e4974519f9812363c5e48be4977b3ea45de8fe09b6f429c59b906f1fce38946db840316fe467a778cd331b623bc268ac81b1a293cce0a38e0d1d2a3cca79ad0a718e230b4395882f1e693bc62898ef0989b31246268b029f5f11dc7d74f8596ee413c61a8abb153e31e45478b0d09ca4b943c18f85234e25ac6d6906119c52bfe5bb8c49188e38126bcc7051af13e467218f909f273e4c59b50af97823b8471c830aa3bf477c6134f678efa3d9c64190af00212c0e8538de316062bfc87b51fda5da47f2603c9dd1599375e94d8ee09f0f3e1c7704b37966e375c6a38d7716be301a6dbcbef184d44865bb8e1b1c0a31cc8904bdf9f522cca7dbd04f1b1e29448e882751f6e2f7c8538fb704ea223c8e88d8f199e294467b8c711b6e3edc8828e91209e3edc13a91d11b1e29448348fa925da2ccc6bf8fb704ea363c6b18d77155e3ea467b8275111e47446c78ccf1ac635dc5288abb16260ec490f8c092226355c989929b17ca4682557cc17155e0c2c6af910f239a468460c911f23612abe7d48b2f178211dc8e88c711ac635dc87d8f79028e33e494d8eb9234219cc4178aaea0d330348fc91710e6e37346af90689b6f3f9c94b8db704ea223c8e88ccf14a22aec9aa83b11d72487c6ab8d5f061611dc7544db7982e4d5c6db830b1d72357c395882f1aae437456f921e97bf30348fc917117be1cdc6e68d5f20d23f9a754d297142a3dea5efcd8f252e09d48b88dcd1abe1cd41858f7726263e9423b8c0b1ef213a46df8eb8a0d30c2c7bb8abb161a0ec49898fa5181228143528d4920d23dea7bbce07182d44165bb8fa9181a365c13a888f14a2090c6ab8d5f0616441491a93551b523ae417b9076a20b441460b4fb79f524bb413a888f1b1e358c6bb8d470bea37cc6bf8b331d22090c6ab83a11abe38847db8cf923f24a6c7bb8e4317b62f7c5ec91b11f46354c5a48c9f1ebd3ede7d4888f04ea17d46f98d7f16663a441218d571abe0c2c6e680091f6e32945f64fb79f6e32b423b92e11d513ede7d492ed181a223c13a85f51be635fc5998e910486355c6af830b14a22a7c5508fb71b1e358c6bb8d471eee390c5028b1723623de46a98b83193e3aa2778cd5716963bc27bbcfa91ac635dc6a38be51c8544468538b7f1a954b7e5c38c2d25bd2bbe976851715dd39be8538e6f20e9477e70e8ba1a226340a6a4cbc11a923de2703c4771782381c7bc4fdb9f522d8c5b08fda9fc7413c7f14e078f12202c7d24ecb90423b2a6dcccb9049a3cb26eaca511baa37cc6cf4ff395760ec43c14b2f8746429a5bcc9a3214d2dde15790a6a09f1214853515981ba429a976ca1b214d48f635e90a69bc705248534b878456429a554c765214d3ad627d8f329c73380c7714f3396aa384a871c61f21c5433e2128b5717da433c7998726a19f2f1c5ab8425219d3b4e7d48c7b00123b4a6eacfa91ba947be65291ef1f5238e465287371b9a002475a8aa9223938e68b88a6912f238e28f7c3a122e225e41c9907123de2fb2554cdcd001218245f64eb58cea3592977cc35156e4bba762c3611d892cde7d48b36980b29445b08c0516c63ad260dcfa91b414c6e31f931aa11f365c2fa924e9c7f) (ReplayFast.packedGroup 6 0x30345bf8d4a98cb352c632935518b22f045b48ce91a9131966a58b650e56358c7788d9f1be617d46cb8b15182e11dc5e08c651ac63bc46cf8df30bea305c6a58b6508ee1cac58a8c71105e3cd486e8b0b1e2a33a43398fe710b24702632cc0d1f4e3b247bc91f70b82245465c92af1b2a33ac3348f2d1b5233a463c8c351c0935267d38b65162a11dc7648f7923ee245465c8d9517ed31669aa8fa7161a2d9458a8af708ee36fc7bc830b1c062fb25b4d3551ac63bc46cf8df30bea365c5e08fa716ca2c5423b8ec91ef247dc2e08d59255e435433492e59fce4b946d44f1597823bc47518b151646477c8a59351227a38e41858f7f19c23c526fec88d0ada3cb4797880f1bf93bc67788df30bea2c545b48c4918a6319c62c8c0d18323e9c64680090e4e35646a58b651eae11dc6a48c1696d3352c3498de29de335fc7788b69251231946a54b699afe3bc46a58a510d262da457290bd033645b46d58d0e9de34c8c6a54c1196c62d846084f61a1fe42ec7514ae99b3e17d46f9531ba53a36a28c3ceb90be92d0e2fa91119be635fa8c0cc5f23013df642c8bc110ee3e9c7be8e5323ee15b424d92be9f4f11545b24db99b9a1cd46af8db91f4e302c5b24f479e8e44445a191872636328c6548e0115d14c6e8888bc11e8e2d9423b8455187e3de448a830b20363d1c5b2845508ee29748888b43230e2f0498d8c8f197247dc76485a11c0241245a48f6115d14c6e48a8d950b823d1c5b2845522223cbc2d08f5123ed30fe3c4880b23ed2ba69278d629687446c6568b431b9a357c1858e0716c9461e7f3851714a2461c870911124de3d1c55b8ae91d4630fc6f98c190bea0d8489986c71e12365c44589db1d722fd497981190d4e057c978931a987f367c6b1531b90923d02888caab1e8e3f9c5289075182e17d46f9911119c2222c1a989db1d822fd4979811904c24c6c6af9171187e461c6cf8d62987f3d1c5558fe72222222c76092f320ea276c5fa826119c2046498d8d5f22e20d4c60b85f51be635fc5288d631aee367c6a38c3f1c863bc489951119556305c2fa8df31afe41d47a38fe714a22adc57491111ac644cc6bb8aed1a8e2d645288ab715d2145c7844b599c862c545ac8e391b3e001c8cf8d4b1b522ab461a8fb095573f9c5558ae914a23f9c4b29111156e36cc7a38e9519922c545ac8cfd162a294471c830b1a962d9458683b115ee11dc22a8c311ef21a945df8c0899fb44cc6bf8ea31be633f42fa8ef9254630646cb87a710522fd46468e09217a18fc0048c4519e235645718f78999329447f38ae912ca444474a8ab71ac635dc6a38db31e8e390c8d78e0115a635fc8998cc914a2446c5a187371b9a3f5c68e87351a962c341d88f8515ee2d946188da91b1e33ac65e813323f230f2664cd9f1df24a8c664924f0f4e2fd464283610d8e38248cd8c47244a3ae28cfccbd02662fdc5b24d0588aa2f047708f790c02281495f911ca2232adc4a38f089e8f30347f38f4719c2222c1a9896513b644444b2888b14a2359496f8cf9095e21d413e897114c6477c8a58af51a0a3c7c8cf8d971d72305c7c38da8a2232bbc8888fe715de445c7f38d8917822bbc5288d6525be467c6cb8bf5023218fc13091a5061624541048d5f1b62349c8718ac51ee233b47908af11b1e358c7a78d9f253646ba88bceb9233d444660b919e9e8f29446068d651fce4b7c7a38cf9095e21d44b88a63233e477c6cb914b15ea2bc46828f151d723c7c6d48f87182e441c1d88d4a9e8f29447f38c0d15de467c5b291d11e8e294455b8fe71ac630346b28aef222246bc6cf919f25be3a546bf913316ca223c88d91171abe0c2c6e6887f07421cdc4a182f71c1a46727a3ceb9105e19cc7a34ef1962a38e27c3cd891782051c15e8f4f1f0e3bc448a4f4f9ac63a8c6cf9133215e46ba78fcc3518e63c7a78acf1514a21cac6a54f159e2a20bc6a54f478e563c528ced1d11a3a365c60b8f8508ee4a6458683b115ee36a480b8c311812321448d8ceb198246747a385471e9d444652892df15de3a5455b919f1b2e35945ac8ea322662c5471c830b222239ec6c48eb9258648da73dce390616365c5288ab715d239ec5fa88351df1444652892df2266365c60b9235222236a475c891b02be2fb4715912ea46f48dc5fa4d898f5e2d9258ad29b02da024458a8d8ea51f0ec49474d6598ce378c17c8d4a96b32d944478275212a1cdc6e68d5f16b200241858d6515993a5674a8ca5193a329c6c49133183233f47514e959ac646bc7008d7f22662bb66558ca1249d467e2fa8df31afe294496f8d63226635dc6a38e43233e445c5768d9e9b1335fc653913295db2bb46a551179286445c88dc27516c9467e39b8dcd00123b8c5acc16d0122447280ec18f16c92d3e2898eb90bea37cc6bf824316663a427f9ca510a263ae42fa8df31afe090c5c38ab7247b2ccc7484b8794a2250c7d88c2d22654a8628992a09c1b1ebc7064aa99782051c9798ee098cb31943498de2992730345f2802322252cbe5b290d50b4247da84ac27521293efe5998e911f7e44ca6fbd13d17be3efc7484ab196663a4270bd1af236230628d3c2f918ce378a737cc710e563cd4417913d21ba2c2c6044b379cde2cda977d2ef214d413e82791a69f27385c7c952eda5da2ac297ecfa925f9403e80790a697c7)) (q (ReplayFast.packedGroup 6 0x397c8e88d41161a4702647cd63178230447bb8d9f1cbe489c7578d41a2362d9461f8d409eef4c8c6a54c119cbe30345bf8d4aa50b42049425079a0f23042624d0e11831397e6a58b6519b611dc72f8c0d18923e9c61f8f771be617d46cb8c1717823de418585c1122a356480d8d95191e3b9486a92af1fce33ac3348fae991f397c6068fa716ca30fc23b8f771be617d460b8bc11ef20c2c5288da09dcb37cc2fa91af16ca47dc2d08ce71ca6306470b8ce921c23b943a48fe69d971d247728a511b41339e37c8ce719461bac6478eca9eef397c6068d7f1eee3ea492b4e5f9a9631c44178e5f15c62f0486e8c170e5617d46f98d7f16ed397e6a5882f19ee2d9472f82751de242f48d78ae718c63e4475193231cfa3d845d64f919a962d9472f82751de242f48d792531f22305c6cb8bb3175e20bc638847716ee3cd439590dd1616477c8a58af515e24d4489e8e6f1b5232148d98cf9095e3f9c42c820f0b0a3dfc6ac926aa36746bc6318ae71eb64bb470b91b319d2334c3638e231ebd42f66b193111b3d397e6b18e5f217a358c72f8f91182e365c7788d4b105e33dc5b2847719f23de46ac85df22b2367c8d78ae718c612bc6498fe71b1e216457a8af11ec23cd47378da91d46161489e820f1e8942f685e8f91182e3bc46a5882f18e22d9423b8c3b235e385c6358c6324a646c437c925f1e6e3d6c67a90b315d642ea859c42d0ce6007c7518fe7216621641eb900321f6439c7e1830b122a30dc6c39049241644cc5a29222a17b4c446cf5159905e2b9463390ba9f2335dc6b18ef11a9620bc67b8d470bea390c7c88df315ce35fc6cf93231cfa43fc5d6c0ad1b1e324c9764e5f9aee352c4178c7116ca397c69991cd236e2eb46dc8c971956456485e91591a962d9472f8d33236e32ac67b8c931b1e43b46a58afb16ca11dc67c8f790b8234bc66d8e5f1a6646dc655915919ee324c6c7912b095e3f9c64b8c95239a2eb46dc89671aae20bc6388d97182e36a482b88590b0a47dc81c8ce91a562d7281cd03919b63c7467a904919b22d1478b8c7f19ae2d5439e50ed8bea37cc6bf90ff1e6a44f285ece171eb646c46bf90bd21da354a695c1ff1a5545666bb8d4b16ca259c72f8d331aae46dc6558c97239a2eb46dc9039105e31c423b8cdb1a8e2b4c72191af1c02364c60b8d7f1aa642f47ad8f1d19f233d43de8f79209236742e08cd9168a1a447ea8d2f22b23c5c63f8cdd19c2335c5aa8912a17b2bec2168673251242f47f34e5f9a962d944b3882f18e211dc48a8f791dde33e4670839b1fce19cc7ad8e5f18a633d484a83a1202e33648ac4db99aee318c62e8e011aa545c66568af515e24d44627917119d236e2737c4a91e3d44ee7028c2f25112cfe5aa8323167d3dde6b18d4b16ca4c8c6cf89791dfe37346af830b1eee44ec6758b6512f23bfc6568d4b1cde36e47898ce918b139be6758d4b1fce3ebc6bb8fe716ca25e477f8dcd0e6a32b46248d47197a39bc5b289791dfe357c1858dcd1c0d39be60b85f51c8643846a98821187e3cba89dce0720e93dde6b18b651a964c8c6cf89791dfe357c1858dcd195a3ddc2fa8df322753ebe6d4858d15bd3c4e3a48db8a277358c6a5932316ca11546cf91b7187e352c3958b650e6e37346af92bf0e6a0c2c8fb85a1140a394c7bd8ce919c2259c89d8cd91e25470657b8dbe96d31a4c9454c599b522b7e61a81c5244b31e47024ee3a5363b8a998cca512ce4cc2717c97123bd35de6bb8d629be333a46f852679b5236326a4cb550d762cfa853c521085e44725e7cce119d61804618505ba0b6302c8848bce98eb2c3463a86a51f914b966c9840319d213a42e492e49e77320c65786a71e75459e7a38e90a697330c4d58f58a24331c49474df19be22c6c8904db7923604cc6db4b85815a47f2645cc8b178a2e127c8cc6718c63e42624cef122362c545b28c6598ca3bfa5d6cef1194a446c58a8b65236e31966898737159b357c1858acc9de3352c7788ea318ca43fc6c78bad189236fc9aa8fa719522c5423b8f790616380c5f64c499de23a8c63290ff1b1e38748a58d631b3e37cc2fa8d971b26305c6248c53195232746538c0d18324a244178c71085a3d6c78e8b230f7a477c6818d9d1616298c9a59167214d4d2e7f38da9269607fc2c28d2a9893358c7788d9f1be617d460b8bc118ca365c7518c4919d23524606842d0ce612a49448fe71b5221649334c499ac63bc46cf8df30bea305c5e08ea318ca43fc6c78bad08ee2c546248d631de2367c6f985f5182e2f047518c6521fe363c70e914b162a20bc6388e2f14a2317460c8c8d18f60022717cf5b1646477c6818a631c5e21647f34c49981a3e9c7bc830b1c062fb2632cd631de2367c6f985f51b2e31946248c47244a352c3958adf1a96358c7788d9f18ca48946298b6918b12b7e60b8adf17822d9423b8c53162a3e9c7648f7923ee17049578ceb0cd22bfc6d44adf981a20bc86e8adf1f6148966748c4718a637cc2fa9225182e2f048e08bc116ca314c58a8c5d0ce630647f3825d10b23eba8e0cd49181931966b18ef11b3e37cc2fa8ea318ca325c6548ca7181a470460b8e6f0ce63f9c6a58afb217939be6b18ef11b3e37cc2fa91c1182e31946548c0d194e3a8c6a58e6f18e220bc79a8b65163211dc78a50bda0ae39ba8e0cc651952) (ReplayFast.packedGroup 6 0x30a46298ca91776429450a8fe71892367c572924f1c122e1470050a59ac63ce465a88d9249e3f9c7008c4915ce367c5c290a49b4f47dc2d08e530e6a001c7598da0a42b2d949798b151782051c84d91f7197248540a387350ada35646d38e8b1ef62edc79c52159ca62eec5da8f7b0b822454745921496274bcc58a8eab96ca32b46a091b7177e37348fb87351d55312662491aea30f30fc6c984031cbe461c8fc4c3fa3f2365c2fa51f9954237cc6bf4aa195422dda963d1270bea3adc6c984031cbe3ae2893ca9f1be635fa75bceb71f52449a54fca9f16ed2c5667c8b15258e47e461f8c0d16262c547a391af18c633e457392c71fce47f491d8e171cbe37cc2fa8eb91b1247e40568c85162a3d1c8d792c71fce318c57391fd015a33e491d8e171cbe37cc2fa8eb915de47e46c48d4b16ca38341858d871abe473473e9222990b305c6a58b0d1cfa2bdc87f91c51d4632ac6428a2d1236460c8e64b139a9635dc7f38b131b122bc457a8b6525d231c46f991af0bea318c6cb8da911ce313c5808f5aa5d335fc87f935117be3c7c6d48ad315de3a4479992e920e93c7e4738f1e96272bc457a8e5f1b1a3ae46d485f511ce3c7c6f98d7f21fd488e7519351227a2f8c64392229cfb0be473e4f479ac647e46bf8bdf26a24b1c72f8f471d222c4c6cf8b4f23f2446c9a890ff10362a9c6af8d33061600446a58d391cbe2d947768ce108fe3b0455d8b0d17952c4e6338d4b05f2378a8fccd771ac64b1c7f38b1519f2397c6a38d8f23f230345898fe31dde450c8d78e431d72305c6c48147057a35ac6bb8d631cbe2c546a38cf9258e3f9c6c791f916263f8c77791431c863ae460b82bd028e36248d78c0d17b62f64889914918de17041048fd51a5e352c5b28b0b234e3f246cf8ceb12ce378480b890119b935ae6b58bd117a6352c5b290fb061635646af8f59192a46dc6cf8c6705f2378a8a1cd63181a318c5778ae7247647f45999133241602b474892552286367c7b38e169ddf2c4c6c791f9181a2c5467c8e5f1afe37cc8d78e170bea2f9475c8c1717b636240a38bc11dde0c2c6af91cd1a96469c7514fe39b1e47e49638fe7162a33e47f18d7f1be646bc2fa8be51b2e2f248898da91086480c5858d4a9fc7358c67c8b15258e3f9c6c791f916263f8c606914b1cbe30446cb8eb91b5236246398c0d11ce4a5c5f24c73a35e31cc6338db91b3e47346af830b1c1a2d92639cd6311ce31cc0a38d891eb6352c6b982f921f6367c1858d5f21c63682608cd771a8e17d47218aef2476438459991331aa6482c7b38e909fc735dc6068d4720ea305c6d485f51c86239c6f98be51afe4a5e8898b771a96210c56f4b139b1e47e4606914b258e3f9c58a8b1323be4a5c92991af1afe2aac5b252979b1e47e460692c71fce2c4c8a591df162a3ede6b19253217646bc6cf4aab95a2482c5558fb6a177319c5728d4b05f242ea7b9c2091a4e0c2c7b982611b414b1e96392971b1d397e72f8fe308863f9c60892c7220d30466088fa71eed30466088df30bea365c72f8fe303d62fd46708b691ab234145e08bbf15463e92682cd590bbe17046828c111be617d46cb8e5f1fc607ac5fa84431fce2e9c7d2890d15462d9c3a4935496d33dec0658b64954730446f985f51b2e397c7f181eb17ea110c7f3890d0fa2082469385c11faa0c2c6708b51154609846d04d059cbe3f8c2218fe7092634146088df30bea365c6d48b691b7e3ddc67b920516362c446b58c310b82245459e8d9519d6352c5b28c79253a3d5c88484b11d46459489d4c31982237cc2fa8d971b522da47bb8fa7220e397c6df8fe303d62fd47bc80cb16c948166088df30bea365c6d48b69240a452c61891dea40b30446f985f51b2e36a49028b699cbe3f8c2498af515e22da46278abb186a403a902cf77182237cc2fa8d971b52397c9028c0919723e9c8838fe303d62fd42218fe71a0a3bc469e8e17122a328c6ca8f2f10422d927f1cc111a0a3bc48d78df30bea365c72f8fe322963b2c75791df1ce62bfc7f18f771d5e302465c8e732296477c7658fa7220e397c6df8c111a0a3bc48d78e770ada021c8724e779ea639da57fcda9133216342728aff189e2c947918ac7048e2ca407790a319c62b6c56c856b1e322ad45674e77a47639dc62f8ea322653abe7658e5f1d5e30446f985f51b2e3b2c72f92051b523f8c58c8d6b1eee3e9c8838dbf0e922d945028c0b1ab63de2757cfe718ea352a765cfe31b1e30446828ef1235e447c7398b191d9530c658c8ecb9ad6363c6088d051de246bc88f8fe71eee3e9c8838e5f1b7e452c6f985f519b635cc5028f79061624546ca8c0b19d23b2a739cfe71fc63ddc7d38cf7220e397c6df914b1a0a30446f985f51b2e364c6048d4b1ae62c340d48e7315f63ddc65c90569ce711dc7bc85c1122a2cf45d38d9519d636a48848e73186231e46ce8abb1eae06145288ea31c0a30bc9424f779cbe30345bf8d4aa20f363c72f91f9181a2dfc6a54fe39cbe2da455d85671fc62c346a54b699822341477891af21fe3a8c5b48d4a9a0b397c9aa8cad16ca25e46a581a9182237cc2fa8c3f1a0a397c9aa8b6512f2357c77f4d058616489c39b93131a0a47dc5028d411b7e3dec6709106a44f25e477f4c11982235fc5bb4c119ac6304472f92271eee3abc6cf8c8f16ca))) (q (q (ReplayFast.packedGroup 6 0x46da5e4cb6521fe448423b8b151cbe2f247f38ec11aee305c6bf8bc91fce2d9487f8967263644846a58c3b08ee414458a8d471cbe2c3455d83b115ee363c7de8ff31aae357c989830b23ee3aa4689927c9d833b0450a8f7b0616357c8718c1a9fe7397c7f98fb1185a4a1260bcbc91fce43fc8908d4b18762d9423b9051162a397c6f985f51d72305c50a8b0d15763dec57b830b1b1e357c9984bc9a1fe352c61d8b6520a2303458a8e5f179235fc6f985f51d72305c5868abb25322bdc6048d8f26264cc25e4d0ff263644845b29051181a397c5e48cef21fe352c5b28b0d15ee2aaa5e4cec120ea2f2457a8af1227a4d445ef8f1f25be0bdc8718da91d22357c83b4bc99aee305c87f912116ca41446068b151a8e363c5e491f71812344c53191431c854cc67de9331235d2f266bb8c171cbe3b0487f912116ca11dc8288b151a8e2f245df8be51ef2390c1858d5f266143fe6b190ff22422d9423b8d4b20a2303458a8e5f1b3e3a8c6f985f51b2e3ae460b8b0d25da43fc7518b771ac62d9423b9121162a397c87f8d9f1be617d475c8a151ef60c2c7018d4b182e2c3461d905115762bdc6c78fbd235e4b546b190ff1b3e37cc2fa8c1716ca11dc8908b151cbe3ae450a8f7b0b82365c8fb8bbf174e45946d452ed9fce4a649768f8515760ec457b8da9181233045df8f790b823f548728b5119d62f3c8278bf512023dca976ca5124153ef66068c6b15ce324c7de811325d943fe8288d6518194c6e6b1912116ca11dc6a59051181a2c5498d8fe721fe305c2fa912723f237cc6bf90811f1e32846bb90ff182e17d46f98d7f2176448498d8fe716ca11dc8288c0d162a351c9228d5f06163de47bd8bbf08fe47dc6898e43095e2bbc5584ca19b3e4b3c7c68d770bea31c46a38ae518ce39f45c682f9155a02b46a990dd23fa32845718e43191a3de287fd12126363f9c5b284771a9641446068b1525322c3487f8d4b161a448498d8fe720a2303494c90bb16ca2c5492287372626302457b8a511fb543fe87f8af7229630248ef8bbf1f6e3de471c830aa1ff358c6069299162a43fc6c78c0922262efc5f28f790616380c5d292cf1b3e3b8c8d750ffa20643fc75192cf95ca319c0cd8e7ca177358c890931b1fce352c5b29051181a2c5472f8eb91d8217d494c8b0d1be635fc85d8d9f259e4c4c6048af721fd44866a58b6520a2303472f8cf104ea1ebc75c8ec10bea448485d8dd4a6374c6c5b28477162a301450a8f7b1ab2177c10780f31e8930166b1931b16ca11dc6a59051181a2c5472f91871b1a3ae476085f51be635fc84090bb1f1e367c9678dcd1abe21fc1858f7b0ebe1f6c5fa92a3180a0ec465590791fe6496298dcd631a962d948288c0d162a397c98d8cb5108a363475c8ec11b5217d494e8df305f2367c9678d5f26260c2c67091f6996b397c5b28d4b263611dc58a8cb516ca397c7e98ce0996b47dc5df8fd31ef14c6e67887af1b1a4c6c7604fd38616170448a8d5f1fa636c465a92cf157237cc2fa8eb9142a39a46d04ab99ac641446068d651b3d4b3e65591b699c32d9423b8d4b162a397c7bc8f7b15c6338450a87db1b1a3ae47608da90bea2a3c6f98d7f21023e3c9678ab915763012967cbc9259e384289dcc7915be44ea646c30b1c063232797cca9104232346888f2ea0a3397c8288fe71a9633ec6798b6508ee352c8288fe71d66489c6f985f51b2e305c6d38ce90b924b946d48a5118f242145478b311c0a30bc97152279ac63acc5b290511fce3e9c58a8d7f244e3bfc5b28b150b9232f475589151b2a30a45fb8ca924493aae6b18b651d66489c6a58b151f4e17247558d9f155a35fc23b8f7b08fe3efa77fceff1afe2d9423b8d4b154203fc8994eff9b5241d477f8f9322653bfe6cf8eff18ca0e846e69313244a388439a8ce723ed33ee6c68eb91d8217d45868df31afe33ec7c28abb07622bdc6d48d8f19aa35dc65e8d4b1f4e2c546a38caf1ea604cc0038d5b1c72444c721859118e9335699f913299f717d46f98d7f16ed2a7e88f923b22652a868428adea44f358c6bf8b6114a2489c5508a9f19f5489e7ed8d9f0e6e489a842cfa7162a33ac578884318122efc65c9084a44b35dc75992251aee33cc6a590511fce397c66a90e11892354c6bf85f516ee365c75c8c1725ca369a912ccf31a9641447f38d471892390c5698d7f182e369c67492e50b924a246d48c2f09ca2a3c9124cf395f6352a828d05119e62bec6a54cf39ac63e9c58a8cf31b4e3aac5745051a0a22bec6a5505199e6358c6678fa7162a2d9423b8da70bea493c65188210df2356c72986eb0e6a001c828905920362d247af4da79cbe3ae46d38c1699e7358c72f84e91d7217d46798cad1946493a679cd631cbe13a475c85f51be635fc7608d4b1b1a1d246d4929d151e2d947d38cf7162a33cc6cc8e5f09d23b046c687491b52302c5b0916520b536666cf8d99236e45c4533873726263f6c6048fed14a1416e72f8eb90bea37cc6bf9187258e33ee944933519f5302e1888caf1f4e2d946ad8c0b20b61cd41a792fc9d6736243538caf1ab61a9c6c48b1505362d942d08e530e6a3acc63d4d5b962a2d948fb8477177e32e47bc8d5b1e59369e9798b1516ca11dc6d38d6316ca485423b8b1325e62c545df8cb91ef2170448a8fd3257e36c46ca8f2d1ca6) (ReplayFast.packedGroup 6 0x201c2538f811f46112c95050a7a31e1cdc8538e3e9fbb365c2fa8df31b3d399e65280090786399a7f0cca518f600242a28e66991332c48c78737191241d45ab8fe1178a3f742a28d449a871ebc44c8e1a9743008c0c58ba09a2b090c68a8d43212a34e294dca3b2536309a5d0cba11c392b3694d91c6a12b3f845494d13994a09d46899095159a4a9a84ac96721294a9e65287370e4e4a9a57ed2351db52c7e62f8e91156e4a2c96d8b1f15fa1c848039088a67f2aec1d8933e9ac7358c6c9908e966f364c59b524fa49e358a663cd93198d3cf672f8f3c9f53364c7d48d8095a7364c5698d769ec7397c7d48f62a5d7397c9754edb9cbe3b6a83acd9320e9365e6c98d969b3f367c6b14dfb9cbe37ea6c6cd931b19354e6a98d76a2ef397c8bb4eb79d6e30fc7dc4f7d9b26358c6cb85f51be6367a613cc2720dd35e66bc8f7c9873397c2e4917695cb2b9455d8c39189a4a3a828cbef238d30fe6c98c3e9d6f3adc6c9cd931cbf100c6b18e5f20a23ae42fa8df32156303464f8d651b3d41468288db31ac6327c6a58d9f1be617d46cb8ea316ca3f9c6c49051028e2f04706830b0b8224546908fd51a5e36c45ab8fdb1c263ce45288cd7057a36a461a8fb1156e2ccc7484f39a5763ce26a5d0ab181a352c17c8c671bc53f9e7f38afb1a953f9e6b18ce91b1241440a390ab181a327c7f38d631a962d946748d8921562c546068c9f20a233bc7068477061608247018b8d1b1e42ac6068d4b18e22d9463382f915ca39f47ad8f1d164633345318cf523be405c8a582f726a1363e6cf8d8f1b1241449a88f3317bd363e6c7914b1c5e318c62e8e009c5f38bc6f985f51b2e364c6748b8d215630346388b151eb63c6c57e8fc921562c54606925313f638027e4d1df1f92210c6d4891b0c1a2a7c6ce91af0f7a3e9a7f3cfe70a4621141fc8c53229637746d48d970bea37cc6b28d9e98a741445e08b15184e314c8df8c271c3a42ac6068d4b18e22d948288bc1162a0be49678b231eb6477c6818b1f140a43747bc8aad174946fe8df80091ab23b828dfcd63184e314c8558c0d1a9631c45b2905117822c5464f8d9f1d4637cc2fa8d971b2636a46ce91bf235e2f946498a051eb63de4580830b16ee482c6908b3f1f7d46fe6138c53237e42ac6068d4b18e2414458a8c19162a32745f64c1998321ef478e8f1b160244ec5908c0920ae325c5f64c539ac641445e090ab162a303464f8c5318c6319c6cf91af1bae0c2c7018bec9c0346bc7d3cb27183138be8558c0d14c638ba5c6d0ab181a31c458a8c9f1afe3a8c63382f9171a3d6c60c84af164e46ba855cb151aee358c64f90ab1f4e46bc6cf8d4b16ca38048fc91271afe397c6a38e431d722b4c6aa8fe720a24bcc2e48da9210233ac578884318122efc95785c11c194bce6bb8b651cbe42ac6a38fa71c863ae49798e0120a2383448a8d9525a63cb2840d0811f1e33a43538adf25124cd47c64fa79ac641445e08b1519523e9c7648c9f1cbe37f475c85f516ca47dc65c8f2f249d3df665d8d4c9bfb41445b28b15195238341858e0317d94aee48092ba9a9b1c9c6548b271a9a37f26aacd771aaa42ac8288d471cbe3df475c8e4319522d945e08fa710b2426c8d491f69efb4bcc6aa905116ca2c545e08f7ca5a7358c64f8ca3249d35566b18d77131613a48558d471cbe3ae47218ca9193e17d46f98d9f20a22de46aa8fa71782216496950ab9ac6327c72f90ab19de2cbc67484e924ce4b1c8c38eb90bea37cc6bf8d9f23fa33446a58c5f15ce2ed463c90811f1e317c56b8ae718d646048c28f8d186a2b7c8b28fc115aa02b487890a3039e42da5dacbb5214147f66b18c9f249d2ed60569184965f42ac7d3905117822c545b28f7d9efa2cbc5da8d591ef1499e3a484e924cd42ae8558fe7193e3a8c62f8aeb23fa02b48c250ab9fce3e9c8288b151cbe482c52890ab223e1cec6c78c5716d6450489e877d1ce944f648a913d1b2a30b440d8e970bf63ca498e8d8d19d2364c7298d9d097e2d925b5cfe72156447c5ef8d8ea157482c7f38fa7162a414462b90ab0a2e058c5998be316d542ae57390aa98af358c7d38b15193e414472f8c5f18ae367c60c8df30bea3ae41b08aa916ca245423b82f71042412264fcc9f20a22c5488d9357061636846bb905122362c5464f93570616357c72f901d1d7217d46f98d7f2626351c7218a510c3e3c1c6ab8b4f24de44ca968c92907f2161481e501da03a327c82892d121c62c549ab8da106154b466af830b25a1327e72f8c9f1d72446c5c590e31abe0c2c9684b8ba6262e2c8d78d7f24152e2e72f8c9f1d72446c7f390e1171635fc60c91cd1abe0c2c9684b8b9cbe327c75c8b8b1abe0c2c9684b8b9cbe327c75c911b1fce2e2c871923b26a2447c6c752d1a0a22c549684c9f9aee3f9c98990511a8e17d472190e11aa6327c6088c0d17823502608cd770bea37cc6bf8fe72626351c72184af18212f7e9a88bdf22cd4c4e5b2911b26254a162af8901202d3cb65b28e531e5a168465c91f6a0a3414457d8d4a97172e2c8719284974b2e941855051a0a230345b29121263643fc5e491b71afe4c4c8d78e17179229447ed87369c2f473470b8c931b1e440c8e291af18c6473460c8e1714ea0e441ea915517f6310440f8f5ca36f2f245bb5313962a344c65291f72626)) (q (ReplayFast.packedGroup 5 0x37cc6bf523da2662b4c937923c98d731ac569cd970bea2b4c7d48fdd199e3b4c9274ad395a629447ee8b5f194e36348ea8c4722ca3b6c62593231576365c2fa931116f24b6c9218d5320a22b8c58791c7164e32f46838727010e43925afcb5f178a3f745288cdb1b1a4c8c9889051199e358c4108e7f20ea2d5c7628b410d8e4adc7b14ca794a2490c5288ca719ee365c2fa8ccf22ee493c59380090e4e2a341c98d5920e22c146a18e1b05ee301c6d14e1b9a86386c5de8cc31d4941c61b0907105ee11dc3d78c07202d490e9218b05159933de6538a5119ee490c654862d1ae633c43828ae51ae932a66548d970bea333c61c9177249e32f45fe8b26994f294465392a919ee490c64352a9a5522d7c17b8a5d16ae29448b28edb13720af499f8b051a862f040a38e0d08ee170448a8209202e465481e92d11a4e40441308f7105e63ba299fcd970bea37cc8288d7f267e44ca643cca70c5a32a452891651db626e464382bd0b9232f468d4ca794a2329c0a38bc11ae626e4643934b19520d1c1e585c922b94d2e8388b051aea350c9a54ca7a2ca3b6a954c15f25523b6c61a800d194e490c91a929a994f329c6418b5717da433c3938a8d21be308c6758df1225d4d2e8e5934a99b72f147ee8cdb155a490c63382f91bc52ab65288fdd178a336c55690751d6a444471c830b1c1944465af90751b2e17d47ee8f63222237da75aceb5152607246928bed25aa325c7a8911c99b72d7c66d90751fba39fc0a387af159a331a5e2d07514a23f746b98bc51fba32ec83a8147178232a41a383cb1c6635e48234cbba0e2319c65d82f91bc532ee5af9075028e336c7ee8e7f159a350c6634bc59b1a4c8c9888d7520a22f1465d8ca9159a15246a68f511d924472663ccc7215e3d8a7eecfdd1efa3ea45b08ca51fb61cdc63d8e67265e3634598924316fe2b32598cc7b00122fb27d4cfa916612d865b08b63196241d45ab8c7b0012410c6528fe11f362f1c71e8fa49fbb2b4c7ee8a5124ca36cc5c78d970bea37ca5c7cd7f171e36cc8c787371faa2d441d085130c3e4c7c8f7818f214e4bc46fd8b3325463a428f7ca510c3e35cc8f790711ba24c7c5998e9122664b7c94d8e3e971f2cdc5c79132a4cb3f7498f8a511b2e17d483a9265191236349428d131e7a37cc6bf52859fba32246c6907524ca4c7c8f78a511b2e17d48388f3d1be635fa978cb5f2022349c130855f25e24a1475687011dd137466418dd1241a2bf48374d13a486344a79ecb5f20ea2ccc8998f3d1e6a39fa838cbef20e1322683a8c89214e063c28982f7231e357c23a8f411b9a0e241d0873724ca187c8f78d45261a) (q (ReplayFast.packedGroup 4 0x29446cb85f51be635fc63586bb1a9207246c58f7f0dfa11dc6458ba298d731ac6af8ad31b662ccc58f5175a2ea2b4c6678c6b18be357c83a8a511576471c6cb85f519f2447c5d08bef2516493c8bb92db19e2328c65e8ae3161e2c346838e25174e1d248f651c794a241d455d91c6a2eb2b4c8ba8d5ea38f31ac62f8d5f25b62c348e34aeb9abe2bac5694c5f9abe317c5694ccf999e357e5a18d5f1b2e17d48998d970bea357c92a8df31b3d44ce899881b16a6345483a51339be6367a5a9cdb314a2365c2fa8df31afe090c5a991331f422cda6afcd5f1b2e17d46f98d7f24152d0e6cb8b432415357e5698d5f261a3634573923d1b2e17d46f98d7f1e0e2ccc7484f079b3e3c1c6e6887f195629442b38abb1afe2e1c9778edb1e1249646db912ea61b48f46af8d970bea37cc6bf8d9f261a2b4c7838dcd10fe32ac0af8d970bea320c5698d970bea438428b8d53254a1b1c69b8dfa9907320c6a991b11e7644bc4228d4f184d4c365998e909a9f2e845f74c839e0e373443f8c831a9d3c26569888b0a2e3c226afd23d1b2e17d46f98d7f1b3e2ccc7488f0720ea1cdc6af8a51261a2b445288ab71b2e17d46f98d7f166611d483a92eb1c5233a4353891b1db630d47d88c15038a2be475b530d9b1a4bbc9868edaa47b29446cb85f5247a) (ReplayFast.packedGroup 0 0x2d0c6588aeb18be2b4c8518ad31abe02b48c24cb1996233e48ba8bc116ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000000000040180012000000000040440000000040400800440000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000000000040180012000000000040440000000040400800440000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,30,34,47,58,66,102,106,114,157,160,175,176,186,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b23,b29,b33,b51,b53,b57,b78,b80,b87,b88,b93,b117,b120,b121]) rfl
