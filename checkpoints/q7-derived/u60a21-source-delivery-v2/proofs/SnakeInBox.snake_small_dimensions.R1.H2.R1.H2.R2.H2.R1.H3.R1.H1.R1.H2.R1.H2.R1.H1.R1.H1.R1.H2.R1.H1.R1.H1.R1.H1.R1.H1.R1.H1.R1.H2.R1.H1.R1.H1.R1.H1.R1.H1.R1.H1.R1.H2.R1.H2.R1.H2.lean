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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 128107668906121)) (.fork (leaf 16079734143533146123) (leaf 56924943))) (.fork (.fork (leaf 55530505183301) (leaf 140203773255855)) (leaf 4456879))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140203907735759)) (leaf 99517413531813)) (.fork (.fork (leaf 647) (leaf 1109271653573455062323789299776)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4342033)) (leaf 139105067245805)) (.fork (.fork (leaf 67626206978075) (leaf 46574649350)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 54696447) (leaf 4407683)) (leaf 56171187)) (.fork (.fork (leaf 135804653084887) (leaf 4374849)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4227421)) (leaf 4243835)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 136904835670185)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 26941189365801)) (leaf 4391267)) (.fork (.fork (leaf 70926889607261) (leaf 69823216607263)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 56335047)) (leaf 58384647)) (.fork (.fork (leaf 92918464454791) (leaf 140200686117047)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 54352341) (leaf 4522393)) (leaf 99509896388659)) (.fork (.fork (leaf 58384693) (leaf 1105924)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 66526963769431)) (leaf 4210975)) (.fork (.fork (leaf 49796268086) (leaf 134702859460661)) (leaf 4399639))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 128108474425541)) (leaf 53778831)) (.fork (.fork (leaf 464852542219) (leaf 23641312026627)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 55417431)) (leaf 4243763)) (.fork (.fork (leaf 54663675) (leaf 92919001325703)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 130307497500869)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 136904298930329) (leaf 66528305913909)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4522489)) (leaf 4432411)) (.fork (.fork (leaf 69827243728991) (leaf 43431850270727)) (leaf 4456953))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 945862961526514563876414799934)) (leaf 53332690001951)) (.fork (.fork (leaf 141304358969569) (leaf 43433863536647)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 43354087511)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 113811198697607) (leaf 136904835915945)) (leaf 4522465))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 132506789388489)) (leaf 4358525)) (.fork (.fork (leaf 4227417) (leaf 871577492225609516479219892256)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 54483429)) (.fork (leaf 4211023) (leaf 140204577906811))) (.fork (.fork (leaf 4571561) (leaf 4473337)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 58384719)) (leaf 4309319)) (.fork (.fork (leaf 4473267) (leaf 58384737)) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 831958574674831012416107118608)) (leaf 135801968320663)) (.fork (.fork (leaf 120407060602907) (leaf 4292989)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4325757) (leaf 132506252353741)) (leaf 136905775440087)) (.fork (.fork (leaf 25840603750407) (leaf 1158785629363652716749034913876)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4243813)) (leaf 101716973494325)) (.fork (.fork (leaf 4358519) (leaf 76424849481731)) (leaf 56892171))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 34638307647519)) (leaf 95111849811981)) (.fork (.fork (leaf 139103322218653) (leaf 4211031)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 96210421866511)) (leaf 24740152582149)) (.fork (.fork (leaf 4227437) (leaf 140204578889967)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 127004935774343)) (leaf 4260161)) (.fork (.fork (leaf 631) (leaf 7129)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 106115288703145)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 138003407790235) (leaf 4440477)) (leaf 55958169))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53328528793617)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 86322064891931)) (leaf 44535120453701)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 822053845287203942044074016780)) (leaf 56531679)) (.fork (.fork (leaf 4243837) (leaf 136903762043093)) (leaf 4473301))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 713101823203226734181090525200)) (leaf 639)) (.fork (.fork (leaf 4243811) (leaf 89619258433539)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1228113899115955198964373520496)) (leaf 101716973658265)) (.fork (.fork (leaf 42682916941) (leaf 4489713)) (leaf 4555235))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 42951385169)) (leaf 4309253)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 99509896421429)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4440499)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 96214716899367) (leaf 861672762837914890463374573596)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4571523) (leaf 99517816152117)) (leaf 4424157)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 103916265447477)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4227345)) (.fork (leaf 655) (leaf 55531042086981))) (.fork (.fork (leaf 4424185) (leaf 881482221023039860632889884708)) (leaf 4473241))) (.fork (.fork (.fork (leaf 154) (leaf 54893079)) (leaf 135804250415255)) (.fork (.fork (leaf 55528894341157) (leaf 55040553)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4505999)) (leaf 4538821)) (.fork (.fork (leaf 107211712913411) (leaf 58384671)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4292929)) (leaf 443509318355)) (.fork (.fork (leaf 66527500738601) (leaf 137997098901595)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4587979)) (leaf 4358501)) (.fork (.fork (leaf 136901614280873) (leaf 443375084243)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4538837) (leaf 1208304440340565946931072008296)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 99516339658901) (leaf 140204310323383)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1242968575345848894931856703606)) (leaf 4210967)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 53331750395921)) (leaf 4358451))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 123709085573325)) (leaf 4292939)) (.fork (.fork (leaf 70927023825015) (leaf 732911281978543932467369508872)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4407751)) (leaf 48856629288)) (.fork (.fork (leaf 134702591025205) (leaf 139103322218709)) (leaf 135804116164759))) (.fork (.fork (.fork (leaf 4489629) (leaf 69825498701903)) (leaf 57645927)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4505991)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 767577834835439091427274178582)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 136905775554777) (leaf 469148033815)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4260151)) (leaf 4407783)) (.fork (.fork (leaf 4342091) (leaf 4571567)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 70925010083873)) (leaf 48933703852101)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 970595771292620742025836265480)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4424193) (leaf 48934106505287)) (leaf 52822711)) (.fork (.fork (leaf 4325729) (leaf 53762445)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4538829)) (leaf 35737416605737)) (.fork (.fork (leaf 100617059377319) (leaf 85221748859011)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 53926305) (leaf 43891023967)) (leaf 454248047345)) (.fork (.fork (leaf 4260169) (leaf 30239724199943)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4522487)) (.fork (leaf 101716972740661) (leaf 58384767))) (.fork (.fork (leaf 4292987) (leaf 139105067032699)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 70926889607277)) (leaf 4456887)) (.fork (.fork (leaf 4530727) (leaf 48934106112023)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4243757)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 454113813233)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4588005) (leaf 72019286777859)) (leaf 4440573)) (.fork (.fork (leaf 439213826761) (leaf 118207768879239)) (leaf 123709890961617))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 4424081)) (leaf 130305886871749)) (.fork (.fork (leaf 4424109) (leaf 127007486189767)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 42817151055) (leaf 136905775440055)) (leaf 44535388905541)) (.fork (.fork (leaf 57105189) (leaf 693292363247137775041065943048)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4342087)) (leaf 139103053652125)) (.fork (.fork (leaf 461496689413) (leaf 4342041)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4374809) (leaf 70927023743041)) (leaf 4391289)) (.fork (.fork (leaf 68727597867061) (leaf 4260201)) (leaf 4374825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 112711552966797)) (leaf 130)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 66526963769429)) (leaf 4456927))) (.fork (.fork (.fork (leaf 673) (leaf 4342021)) (leaf 42336231399437)) (.fork (.fork (leaf 4276565) (leaf 1010224360840251973481320742936)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4587991)) (leaf 4424161)) (.fork (.fork (leaf 453979579121) (leaf 4555241)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 70926620958809)) (leaf 4342049)) (.fork (.fork (leaf 4358441) (leaf 132507057823917)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1129071441200555326253214793800)) (leaf 123710025212113)) (.fork (.fork (leaf 53565813) (leaf 107212249784323)) (leaf 4358453))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1138976170883411369896697168012)) (leaf 123710025179351)) (.fork (.fork (leaf 58022805) (leaf 47055545)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4505987)) (leaf 4407759)) (.fork (.fork (leaf 132506789404841) (leaf 34636696870927)) (leaf 55433817))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4473305)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 96218744217647) (leaf 109410601984131)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4571545)) (.fork (leaf 458543538941) (leaf 4489665))) (.fork (.fork (leaf 450892194535) (leaf 47830836387863)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 59930430972003)) (leaf 4301323)) (.fork (.fork (leaf 4571529) (leaf 46734412161093)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 792339658304644129070137147424)) (leaf 4424149)) (.fork (.fork (leaf 4325683) (leaf 4227369)) (leaf 4424093))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 56695539)) (leaf 45501833335)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 54843921)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 134702322065461)) (leaf 47830836371463)) (.fork (.fork (leaf 57729796874309) (leaf 45099130993)) (leaf 861672762837928402911926845468))) (.fork (.fork (.fork (leaf 4506029) (leaf 85218258280459)) (leaf 132505178546321)) (.fork (.fork (leaf 50601672770) (leaf 123710025113807)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54319569)) (leaf 134705007239381)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 445120127705)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4587983) (leaf 2698708711537573147103288501221146424141955106)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4588027) (leaf 4407695)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 135804653068439)) (leaf 30238247673863)) (.fork (.fork (leaf 4506083) (leaf 40266702889)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 52828443) (leaf 452637237995)) (leaf 4506061)) (.fork (.fork (leaf 64328477483107) (leaf 5021876)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 69825364353055)) (leaf 80823433846787)) (.fork (.fork (leaf 123709085573265) (leaf 53328528744465)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4211039)) (leaf 62129454227497)) (.fork (.fork (leaf 426461586213) (leaf 1228113899115955198962762645616)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 58384765)) (leaf 85214231748619)) (.fork (.fork (leaf 4587973) (leaf 66524279136309)) (leaf 250))) (.fork (.fork (.fork (leaf 470893077275) (leaf 118210990497927)) (leaf 139103322218701)) (.fork (.fork (leaf 4407767) (leaf 66524279119897)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4538761)) (leaf 66526426767385)) (.fork (.fork (leaf 44535388905489) (leaf 4571575)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4407775) (leaf 101717107974297)) (leaf 47833655336967)) (.fork (.fork (leaf 123709622509721) (leaf 4587999)) (leaf 47834057990151))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 28 57 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 931005867666333557036501631032)) (.fork (leaf 99517816021045) (leaf 4555257))) (.fork (.fork (leaf 95111044505613) (leaf 26)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4243797)) (leaf 4407703)) (.fork (.fork (leaf 99509896388629) (leaf 4342101)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 58384657)) (leaf 35737953558581)) (.fork (.fork (leaf 4374801) (leaf 43435608825863)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4292945)) (leaf 4555181)) (.fork (.fork (leaf 31339638497305) (leaf 4473285)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 55530236715013)) (leaf 138003407855771)) (.fork (.fork (leaf 4588021) (leaf 1257824460501553204927940493436)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 455724622579) (leaf 54155709)) (leaf 70926889607285)) (.fork (.fork (leaf 53330676293663) (leaf 135804250415303)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 66527500509225)) (leaf 615)) (.fork (.fork (leaf 4473321) (leaf 70927023808609)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 48934106603545)) (leaf 4276521)) (.fork (.fork (leaf 437334549187) (leaf 1262776220732490710621275799678)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 44025258081)) (leaf 4424105)) (.fork (.fork (leaf 47814327) (leaf 4243717)) (leaf 53332287299617))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4538781)) (leaf 52229017165851)) (.fork (.fork (leaf 58384725) (leaf 68726792429613)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 141304224751857)) (leaf 80814775779332)) (.fork (.fork (leaf 51407077454) (leaf 16084304263614980227)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 51681423) (leaf 53332555735117)) (leaf 114912455172233)) (.fork (.fork (leaf 4325697) (leaf 1129071441495734758279226654792)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 136904298930389)) (leaf 665)) (.fork (.fork (leaf 140202833862871) (leaf 4374835)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4243787) (leaf 119310501748873)) (leaf 66526426865737)) (.fork (.fork (leaf 136905775308983) (leaf 18144022454287)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 99513654517813)) (leaf 5014110)) (.fork (.fork (leaf 4276505) (leaf 141303956119769)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4440523) (leaf 39058595863)) (leaf 436126442177)) (.fork (.fork (leaf 100617059360903) (leaf 585)) (leaf 4243789))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 133)) (.fork (leaf 112711552868493) (leaf 4456849))) (.fork (.fork (leaf 58384741) (leaf 990405230067978467210733617168)) (leaf 673482905652376172523805573128))) (.fork (.fork (.fork (leaf 4391291) (leaf 4211027)) (leaf 127008023044231)) (.fork (.fork (leaf 136905641205941) (leaf 1247920940039705221737177874552)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 132506252353743)) (leaf 131407143526567)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4440571)) (leaf 4210991))) (.fork (.fork (.fork (leaf 4489723) (leaf 54712833)) (leaf 70926621139049)) (.fork (.fork (leaf 4473319) (leaf 58384705)) (leaf 4456919))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 466194883345)) (leaf 4473315)) (.fork (.fork (leaf 44964896879) (leaf 49125207)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4292961)) (leaf 58384717)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 58039191)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4309251)) (leaf 4309317)) (.fork (.fork (leaf 123709622509781) (leaf 58219437)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 53331750363153)) (leaf 4407743)) (.fork (.fork (leaf 95117218521101) (leaf 831958574674898568059785117712)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 136904835899593)) (leaf 55073325)) (.fork (.fork (leaf 40132468775) (leaf 52642485)) (leaf 48933703852103))) (.fork (.fork (.fork (leaf 4276485) (leaf 4407687)) (leaf 68725718556749)) (.fork (.fork (leaf 408608449269) (leaf 53332287234073)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 53188935)) (leaf 132507057627309)) (.fork (.fork (leaf 130303739125805) (leaf 851768033450251791294591041560)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 57285435) (leaf 92919001391241)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 29138736029701) (leaf 99517815234611)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 64328208916533)) (leaf 101715094462601)) (.fork (.fork (leaf 55614063) (leaf 4292897)) (leaf 47832446984199))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 43433863553039)) (leaf 4522397)) (.fork (.fork (leaf 69823216672815) (leaf 69827109511223)) (leaf 50735906884)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 827006209981051255601953849358)) (leaf 68726792233005)) (.fork (.fork (leaf 4334095) (leaf 139104664461493)) (leaf 49682331))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 30239321546759)) (leaf 629)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 4473333)) (leaf 4522461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 478410187567)) (leaf 83022322917507)) (.fork (.fork (leaf 4571585) (leaf 50064736314)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 124808731320451)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4243781)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 51272843340)) (leaf 68727329169461)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 625)) (leaf 671))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1158785629216065251710269030484)) (leaf 4587989)) (.fork (.fork (leaf 4588017) (leaf 110512261243017)) (leaf 140204310323415))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 95110776053773)) (leaf 105015105871919)) (.fork (.fork (leaf 96210421899303) (leaf 118209782145159)) (leaf 55056939))) (.fork (.fork (.fork (leaf 53598585) (leaf 4465183)) (leaf 98416693764227)) (.fork (.fork (leaf 131403384741935) (leaf 54091759734)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 55810695)) (leaf 434515632827)) (.fork (.fork (leaf 106115691372719) (leaf 15971647750865510403)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 16084238292916330507)) (leaf 4522491)) (.fork (.fork (leaf 4210951) (leaf 458677773053)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 57826173)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1163730740281207899548793618518)) (leaf 53942691))) (.fork (.fork (.fork (leaf 54139323) (leaf 48933972287513)) (leaf 464718308107)) (.fork (.fork (leaf 95115071037453) (leaf 4366867)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 812149115899473287231209766920)) (leaf 114912858284177)) (.fork (.fork (leaf 4571573) (leaf 461630923525)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 56367819) (leaf 136904298930391)) (leaf 4530727)) (.fork (.fork (leaf 4309329) (leaf 56515293)) (leaf 4424073))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 139104127590573)) (leaf 473846227747)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 87421577420827)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4227393) (leaf 68725987057749)) (leaf 51320931)) (.fork (.fork (leaf 4489725) (leaf 464584073995)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1134023806189564056888371396682)) (leaf 53331750395977)) (.fork (.fork (leaf 457201197817) (leaf 56875785)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 708149458509379421723259224078)) (leaf 469282267927)) (.fork (.fork (leaf 140204578824383) (leaf 112705378295877)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4276553)) (.fork (leaf 132506789388457) (leaf 47832447000599))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 466060649233)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 683387635040034771392100712452)) (leaf 58186665)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 64328745918563)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 734096635537178628)) (leaf 61026049810471)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4538849)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4260137) (leaf 4424137)) (leaf 4260193)) (.fork (.fork (leaf 4211071) (leaf 125909316690019)) (leaf 121510062301381))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 39192829977)) (leaf 50059209)) (.fork (.fork (leaf 70926889525313) (leaf 56154801)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775325399)) (leaf 54876693)) (.fork (.fork (leaf 117111747322053) (leaf 443777786579)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 5014111)) (leaf 72019286728707)) (.fork (.fork (leaf 53205321) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4456945))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 673482904471784551806394269704)) (leaf 136904298930377)) (.fork (.fork (leaf 130303739076653) (leaf 1188490447982663666200514658400)) (leaf 69827109511255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(monoC false 17 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 140204578693311)) (leaf 56908557)) (.fork (.fork (leaf 55531042021381) (leaf 53332690001999)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 116008879808643)) (leaf 29140078370853)) (.fork (.fork (leaf 99515801968661) (leaf 4440501)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4555189)) (leaf 123709622493385)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53221707)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 135805324288227)) (leaf 127008023060679)) (.fork (.fork (leaf 4432411) (leaf 4292941)) (leaf 4243715))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4456873)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 50599947) (leaf 1084509830141125496230477217846)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 4506097) (leaf 693292364427837482149534138376)) (leaf 40669405231)) (.fork (.fork (leaf 35737416622125) (leaf 643)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 399346295515) (leaf 1183547452611514839356069363806)) (leaf 132507192074449)) (.fork (.fork (leaf 444985893593) (leaf 457335431929)) (leaf 4571535))) (.fork (.fork (.fork (leaf 43756789853) (leaf 55974555)) (leaf 51944013910)) (.fork (.fork (leaf 141303956250817) (leaf 657)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 10 20 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 114912858316945)) (.fork (leaf 4424181) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1049828770395719859609753681960)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 50198970428) (leaf 226)) (leaf 136905372803303)) (.fork (.fork (leaf 575) (leaf 72018481422339)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 136905775554793)) (leaf 635)) (.fork (.fork (leaf 56548065) (leaf 114912724066501)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 50419701) (leaf 137997233135739)) (leaf 58006419)) (.fork (.fork (leaf 641) (leaf 70927023824991)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 48990863402)) (leaf 4276533)) (.fork (.fork (leaf 44535523156041) (leaf 4489645)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 96216999387271)) (leaf 4440531)) (.fork (.fork (leaf 53008689) (leaf 4555261)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4260121)) (leaf 4522421)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 96211495673871)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 478275953455)) (leaf 4588001)) (.fork (.fork (leaf 110511187435657) (leaf 53332287348761)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 871577492225609515379708264480)) (leaf 4497955)) (.fork (.fork (leaf 109411004637315) (leaf 57072417)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 47994573)) (leaf 4497955)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 128107668906183)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 57252663)) (leaf 4309265)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 128107668906181)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 396258910933)) (leaf 35737953542169)) (.fork (.fork (leaf 47111585806) (leaf 51129505521691)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 470624609051)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 31339772813353) (leaf 67626072694811)) (leaf 4571537))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 66524816023605)) (leaf 105015105675311)) (.fork (.fork (leaf 44535523123217) (leaf 4465183)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 38521659407)) (leaf 139100905971885)) (.fork (.fork (leaf 4391295) (leaf 577)) (leaf 4268551))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 861672761804897222335639683100)) (leaf 110512261111943)) (.fork (.fork (leaf 4473335) (leaf 4243805)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC false 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC false 8 17 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 140200551833775)) (.fork (leaf 4522463) (leaf 4407779))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55531042054213)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4407763) (leaf 132506252353681)) (leaf 4227353)) (.fork (.fork (leaf 4587981) (leaf 4325715)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 732911281978507899821858521096)) (leaf 52883652708)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 72019286745091)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 58384681) (leaf 127008962797667)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53823291506) (leaf 836910939368709853920291733522)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 70926084186217)) (leaf 55530505150469)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1143928535577249675704961974350)) (leaf 52435179))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 460154348287)) (leaf 128104447402121)) (.fork (.fork (leaf 14844279480323) (leaf 124806046703747)) (leaf 428072395559)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 125906229502117)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 141304224751841) (leaf 127005338443943)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 476933612333) (leaf 931005867666333557035696324664)) (leaf 45631544647683)) (.fork (.fork (leaf 52212482138) (leaf 931005867666333557036501762104)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 57730333745223)) (leaf 46734143692805)) (.fork (.fork (leaf 4342109) (leaf 109411541508227)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 467537224469) (leaf 123709890863261)) (leaf 4407731)) (.fork (.fork (leaf 137997233119323) (leaf 53025075)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 84122371432583)) (leaf 4391241)) (.fork (.fork (leaf 58384665) (leaf 21442020302851)) (leaf 4440493))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4440541)) (leaf 43432789811215)) (.fork (.fork (leaf 464449839883) (leaf 141303419248833)) (leaf 127008023109831))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1138976170883411369896294056012)) (leaf 136905372803273)) (.fork (.fork (leaf 135805190037703) (leaf 438945358537)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 455858856691)) (leaf 35736342749201)) (.fork (.fork (leaf 45636067449) (leaf 4440525)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 66528440148023)) (leaf 128106595147913)) (.fork (.fork (leaf 58203051) (leaf 30239724216359)) (leaf 4301323))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 95118293082253)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 4538777) (leaf 926053502972490749277473914966)) (leaf 4325687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 127005875364007)) (leaf 4522457)) (.fork (.fork (leaf 47832447049751) (leaf 124807791796355)) (leaf 4407799))) (.fork (.fork (.fork (leaf 452503003883) (leaf 50239455)) (leaf 645)) (.fork (.fork (leaf 34636696870935) (leaf 125908377215173)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1119166712108022117865006071876)) (leaf 437603017411)) (.fork (.fork (leaf 7194383321030331514884) (leaf 42334217674757)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 55450203) (leaf 4555259)) (leaf 61026049810447)) (.fork (.fork (leaf 123709890896077) (leaf 633)) (leaf 66528440295513))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 451160662759)) (leaf 121506572230797)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 53286355050)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4571565)) (leaf 134705812644067)) (.fork (.fork (leaf 4374789) (leaf 118211393151111)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 132506789404873)) (leaf 4571527)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1124114240803434059977488121926)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 891386950410734484999266664520)) (leaf 58384685)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 136904835899561)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC false 18 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440565)) (leaf 4555177)) (.fork (.fork (leaf 57056031) (leaf 4522495)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 131404458745903)) (leaf 132507192058031)) (.fork (.fork (leaf 140204578660475) (leaf 106115557138605)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 901291679798411096616602468428)) (leaf 54532587)) (.fork (.fork (leaf 42334217707533) (leaf 4424089)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4456857) (leaf 141303956250849)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 123709085556881) (leaf 87421711769627)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 817101480593356630685620125706)) (leaf 4555253)) (.fork (.fork (leaf 4227361) (leaf 4211019)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 46708883464) (leaf 4555249)) (leaf 70926620958785)) (.fork (.fork (leaf 4235779) (leaf 140203907735783)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 17044242358287)) (leaf 49305453)) (.fork (.fork (leaf 4473239) (leaf 4407755)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 78624276406403)) (leaf 141303419347153)) (.fork (.fork (leaf 53332287348809) (leaf 390218375877)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 56498907)) (.fork (leaf 136901614297269) (leaf 4276581))) (.fork (.fork (leaf 4342099) (leaf 1109252612881106658073752371264)) (leaf 4358529))) (.fork (.fork (.fork (leaf 58384713) (leaf 47782756376)) (leaf 141304358985975)) (.fork (.fork (leaf 53795217) (leaf 990414902064898750246649167888)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4456929)) (leaf 69827243729007)) (.fork (.fork (leaf 123709622493337) (leaf 123709085556937)) (leaf 4227333))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211043)) (leaf 69823350956063)) (.fork (.fork (leaf 127007083520135) (leaf 132506252353737)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 91818415939715)) (leaf 4555201)) (.fork (.fork (leaf 136905372803241) (leaf 35738356146207)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 119311039013063)) (leaf 48934106603603)) (.fork (.fork (leaf 134706081079523) (leaf 53331750412305)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4456911)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 469013799703) (leaf 4538831)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1188499817268455151218130681952)) (leaf 136904835801289)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 54499815)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 51140685)) (leaf 4424129)) (.fork (.fork (leaf 4538769) (leaf 4374837)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 134702322327605)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 127008828317795) (leaf 121510330736797)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 41743278143)) (leaf 51861669)) (.fork (.fork (leaf 4276601) (leaf 822053844696854088489839919116)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 42280214599)) (leaf 44535523123271)) (.fork (.fork (leaf 4456905) (leaf 4309255)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 437737251523)) (leaf 4358505)) (.fork (.fork (leaf 53017886822) (leaf 140202833862863)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 66527500738633)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 56187573) (leaf 4456841)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 29140078338053)) (leaf 141304358772929)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 649)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 70925010280481)) (leaf 131407277777123)) (.fork (.fork (leaf 76425118900227) (leaf 53975463)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 405521064685)) (.fork (leaf 583) (leaf 4473257))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 841863304062557166928214507588)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4473299)) (leaf 457066963705)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 68727732084829)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 95119232573485)) (leaf 123710025162959)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4555237)) (leaf 56138415))) (.fork (.fork (.fork (leaf 51809779796) (leaf 58384687)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 128106594902153) (leaf 135805726941411)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1193447346517305449837751713954)) (leaf 4342047)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4522453)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 70926621139033)) (leaf 124808194449539)) (.fork (.fork (leaf 4571549) (leaf 50780193)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 54628696190)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 50960439)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140204578824415)) (leaf 114912724066449)) (.fork (.fork (leaf 121509793800269) (leaf 70926889590881)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 35738221977645)) (leaf 58384761)) (.fork (.fork (leaf 112706183635021) (leaf 131403384938543)) (leaf 653))) (.fork (.fork (.fork (leaf 4227425) (leaf 467671458581)) (leaf 4587977)) (.fork (.fork (leaf 44) (leaf 812149115899509319876720754696)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 26941055115281)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 47834058006599) (leaf 53332287299657)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 648721082183211673325238550535)) (leaf 439079592649)) (.fork (.fork (leaf 114908697059465) (leaf 4309321)) (leaf 106115691389111))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 89619526868995)) (leaf 35738356211759)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 119311307448473)) (leaf 599))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53614971)) (leaf 4588031)) (.fork (.fork (leaf 124805644050563) (leaf 4506057)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 1168690358751333830316596068440)) (leaf 54303183)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4563499)) (leaf 4506085))) (.fork (.fork (.fork (leaf 388607566527) (leaf 762606125262424593148619816980)) (leaf 53330676293649)) (.fork (.fork (leaf 58399683) (leaf 138003542139035)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 3 6 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1188499817268455153417690808416)) (.fork (leaf 53959077) (leaf 4506065))) (.fork (.fork (leaf 122) (leaf 451026428647)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 1247918824308831417896466317432)) (leaf 54494462076)) (.fork (.fork (leaf 57662313) (leaf 1049843277800703140339202981928)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4260217)) (leaf 455456154355)) (.fork (.fork (leaf 130307497500845) (leaf 4358445)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4309289)) (leaf 53331750412361)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 130304812884013)) (leaf 950815326183454877938036244544))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4456897)) (leaf 4506001)) (.fork (.fork (leaf 35738356211743) (leaf 140204444672215)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 679)) (leaf 98)) (.fork (.fork (leaf 53332689936415) (leaf 4268551)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 141304358985967)) (leaf 55401045)) (.fork (.fork (leaf 4227457) (leaf 53332287348821)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4456951)) (leaf 46843117578)) (.fork (.fork (leaf 135801968418967) (leaf 127005338427527)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 55990941)) (leaf 141303419248849)) (.fork (.fork (leaf 4325685) (leaf 35736342749209)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 432904823479)) (leaf 99509627953173)) (.fork (.fork (leaf 4243795) (leaf 141304358904033)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4334095)) (leaf 86322065793051)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224686305)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 4407727) (leaf 53385567)) (leaf 53332690018385)) (.fork (.fork (leaf 4522431) (leaf 119311441666201)) (leaf 53957525620))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 48551697)) (leaf 458812007165)) (.fork (.fork (leaf 17043571204103) (leaf 1138976170440675999679115264076)) (leaf 4596271))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1084492905179650891422031331382)) (leaf 57088803)) (.fork (.fork (leaf 443643552467) (leaf 57629541)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 47240817) (leaf 139104933028021)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 141304358985951) (leaf 4571571)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 1238016210762704572061983604852)) (leaf 4210999)) (.fork (.fork (leaf 132505178595533) (leaf 473711993635)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC false 9 4 (by decide))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 131403384971311)) (leaf 52615425)) (.fork (.fork (leaf 4391269) (leaf 4588003)) (leaf 58383297))) (.fork (.fork (.fork (leaf 601) (leaf 50467438656)) (leaf 4505993)) (.fork (.fork (leaf 140203907735727) (leaf 117110136348821)) (leaf 70926621024313)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440549)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4489697) (leaf 767577834835439091427274276902)) (leaf 54122937))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4391293)) (leaf 69827243532351)) (.fork (.fork (leaf 99509359501333) (leaf 437468783299)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 139105066262651)) (leaf 48934106505241)) (.fork (.fork (leaf 4440533) (leaf 55630449)) (leaf 1148876064014398190837610709072))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 96210421899279)) (leaf 134702322458677)) (.fork (.fork (leaf 66526426865689) (leaf 119311441272983)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4473271)) (leaf 48174819)) (.fork (.fork (leaf 70927023349823) (leaf 48933166964805)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 57729796874311)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4506031) (leaf 106115288703129)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC false 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 28] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC false 7 3 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 134702322573365)) (leaf 140204713140347)) (.fork (.fork (leaf 66526426882073) (leaf 57730333745221)) (leaf 400957104865))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141304358969585)) (leaf 46732801122309)) (.fork (.fork (leaf 4522451) (leaf 46173003905)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1010224359954776731096469012504)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 623) (leaf 673482905652448238364382052364)) (leaf 53582199))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4227401)) (leaf 53332555767885)) (.fork (.fork (leaf 136905641238745) (leaf 4260113)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 463107498759)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4424177) (leaf 14844950634499)) (leaf 52617555))) (.fork (.fork (.fork (leaf 4563499) (leaf 123709622395033)) (leaf 57730333810761)) (.fork (.fork (leaf 96214716899371) (leaf 47380054034)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 112705109844037)) (leaf 135805189939383)) (.fork (.fork (leaf 4522423) (leaf 4325653)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4506059)) (leaf 39035280089091)) (.fork (.fork (leaf 70927023611969) (leaf 86322065875085)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(endC h 40 false (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc6d04e0b892a3682704cd9f108a3682703cd9f08323682702c9f71b41380e6d086471b3d38066d087451b3d37fe6d083151b3d37f66d088f51b3d37ee6cf852f1b4137e66d080e71b3d37de6d08b711b3d37d66d087c71b3d37ce6d0839f1b3d37c66d085c11b3d37be6d08bad1b3d37b66d08309066d37ae6d088e7066d31c66388da09bd336841918d9e9bcf14fc6d04de58fa636826f1c3ad1b413786406823c9bbf2d8c3dc81029bbb1ed4318869711820b64521819713c629dc28b80909bb736a40ae4dd992d60d126ebcd191a3a34b26eac4c70a1d374e6cf89ad08e228343c88dd1802e373e21986089b2f365c353838a9b9718f45b486bf173e36726e6ca5b0fa219446e286c50a5237346cb8d471b860f2c29e838b08461a9c2b7830f02ca372a6e6c37908fa0e2a6d7c48b1b5e099a6e5c5fd04cd37165198d471b8937266a48dc79466371655482669b87364c5e88caf195a0bac0e5881d1b3137065798743065136fe5958dbf1836307454085cf013e15a26dfcd91145a0494497809f150230842e74dbd989e18f45b486bf1b3a2e7c161809f1a16173a6dbc7bf04f236ee4d782c3165636e46dd8c1d184236da6ddcdbb06a622b44d783d505862dfc04f8cd50b9d36ee0928569145a364460d8a81199a333c2e78b7f0f020f544564db9983e308c6dbcbc11b222a046dac92f145936ce1bc847d0a5136c66cb826d01a6278c52188c1177a2df43288dad09621c542c0882f11ba05541a28d4704ce0e2c353830f1a8605942458daf8bfa24da6d6cd970a7a108c6d28165061e1a9c1c54dab853a247a6d4c521081e04f44628bc70dca03f4584811b1439368e5198707155224dc6d14da789ba173a6d2c1ad0ade1e142fe8da3891635041334d9f964a367a6d0c7791b3f230c27a4d9d989a34245bf4d9b8a1e32ac46b4d998a1e35b446b4d97969a36565668d9397a20fda6c8c80d0db9363e41186649b1b0ff43324d8b93ae19926c4c6270cc9361e0e886649b0b2b443324d838e5219926c0c2ef0cc935fe46786649afb141c3324d7b8d5e19926bcc4810cc935de02186649aeb1f7c3324d73855e19926b8c6650676083a6b7c6651432083a6b6c665087e083a6b5c6d30ec535a614787629acf21f43b14d65895a1d8a6b1c06f0ec535865dc87629abf09ac4894d5d891a244a6adc04f122535665cb89129aaf268c4894d558bce244a6a9c3471225354649089129a9f156c4894d4d822e244a6a5c8571225352648987570a9d351e48983270a9d351648980fb0a9d350e4898b830a9d3506489898b0a9d34fe3328231021134f63328455021134ee332801d021134e63328bf7021134de489891d087134d64898557087134ce4898111087134c64898a1b087134be59d87629a5b11fc3b14d2b8ec6010419b4d298ec62e3c19b4d278ec60f0c19b4d258ec60ab419b4d238ec6225c19b4d218ec6022419b4d1f887202fc4894d1d88722d2c4894d1b88721e7c4894d1988720ddc4894d1788b6042268ac0230211344e5ff81089a23042453e8a149a1f042436a8a149a1b04241488a149a1704242578a149a1304240388a149a0f04245dd8a149a0b042449184389a0704242ae84389a03042408c843899ff20e43b14cfd881a1d8a67dc9eb0ec533e621c863b021133de21c81e7021133d621c8ae9021133ce21c873b021133c6091843899df28ac21c4ced8cfa10e2675c233087133a600f843899cf2fe421c4ce5908e10e2671c41d087133864fd843899bf10e40b7800099bb10e453c800099b710e4366800099b310e4144800099af10e443b800099ab10e4252800099a710e4034800099a310e45d88000999f10e43ff8000999b10e41f380009997167c1074cc98d66083a663c261041d3316243820e998701241074cc19726083a65fc3c9041d32f658b820e99770d041074cb99232083a65bc555041d32d61078c110cc932ce107885f0cc932c6218820e995f083c1958664995b083c5c486649957083c4c98664995313b419b4ca781520cda652cb35066d328e0fe854e99432c0c2a74c9f8eaa153a64ec3250a9d326e482854e9933153c36d8912992f0a642a74c95841e059c50a4c93841e29cc50a4c91841e1b1c50a4c8f841e0a0450a4c8d8e1a0cda645c8b7066d32262748336990f1e2c19b4c8586c60cda641c941066d320619b808d0ec531fe3b3833698fb0cdc19e876298f70cdc2a8876298f30cdc334876298ef0cdc10a876298eb0cdc42e876298e70cdc07f876298e3148c19b4c6f8c9a2852636c1f3142931ae57c8a1498d31d3450a4c6786362852632c8fb1429318e29a8a1498c303ac50a4c5f96ea285262ec7cd1429316e5d98a1498b32854053810898af2854598810898ab28544a2810898a72854099810898a328543488108989f28542328108989b28540178108989728543158108989328542e58000988f28540bb8000988b285453f80009887285436c800098830cdc1e68762987f2a6c19b4c3d85760cda61dc4d1066d30e60008095142930de0008b21142930d60008773142930ce000834b142930c62ff8000985f2aac0004c2d804e0002615c00114a210e2614c0010d5210e2613c2570001309600089990871308e0008a8b0871308600086ef0871307e00084c30871307600080870871306e0008b130871) (q (ReplayFast.packedGroup 6 0x228435a834519ba3c9477d4d998c3e36627e8cb6f17de0e2a78ac26d0df23c547b188a10d7e1ad41a28efb1b6e36727e7c3451f9b1ad44504fcb88661ac27e4ce690f22284c7e3c9c11f8b16f40014fc39d6220cc660824a9f830e2c52d8fbf88fa3e4a7decd6f0a1e0e2c52d872510e6164c7ddcbef16dd3e062588f809b5f3d546a28d491b5d3ee64f185169f6f37744834fb58c16252a7d9c0ed1f6305fc21d4faf9c763a1405783c717323eb67528d049e2b3c547684fab8ac61c641384fa988661f3a7d3c6c514b53e965be83ca9f47164c6ccc5030e4a274c6cc4f3f9c823cfa7d0ce9f10f53e6e58d8f9a9d8f3b1c1c54f9f832e024430582fd0b0220ba72ace5507153e7630585809f37390474289e11e7d3e664ae88869ee320bc7b84f179da23c846dd8f17120d3e5e18c8b769f2b21cc4594f938a521b12789ced105c62f1c3728f1301f93e4666881fe9e233c445844f8f9ce2295278bcdb91e2e10a26dcce3f1b713e3623083649f17060403e8ac49b433a4c6d04d9f96fa2ef2665ccc71996368626b88a91b4205ac6cf4f899d52096a7c3cc011f0b0d646cbc1ad1eab3d546cb830e9ed7034c4f18f6b14853e0e759872c9f031c540aa85811eff20bc46e4f7d8a42103c1b78f619ec21c6a7bdc82f09623de638a85809eef01847bacf3b0f9d3dce6e38a0300993dc617e80909edf11f46ca80cc9edb2bdc4bd4f6b8e2a2af42c08197105e3d9c17e834301213da632488049ecf2e4472b87e09ecb24244c64f6396d218f42c48ac51ec301f450e8181124a19742a14f5f8a86060403e4f5d88c206ba72acd6f0a1e36ce52d8d931b661b1278acf1505c534166828d371a7a085a728ce511caa34b27adc12b15f93d6646280fd0dca2f1a7abc9370ca13d560b28a5a9ea706bc23084269ea309646964f3f81262ed479f889e9e9f04ac2454f4d8eb63d2e5c282a1102213dc7684f4997822a027a3c19701222af428b8f459486278a7a1ceab12562c9c3a34f418c92084279fc95d074d3cf6770884e9e7710cc5384f398b7a058a77eccfd1df93cde71f820a9e6b351c1334f33914605fc0a44f3185ba3cbe50e8221124a283a793cf2718362a042b48dbd0b1223145e386e501fa2c2408d8a1c9e5b32cc2634f2b8cc633941994f29837e317c16d4f279b2228b40928dbd0b1223145e386e501fa2c2408d8a1c9e4b36dc5bf4f239c7a08e2785ce631e16320c2144f2196d218f42c48f1f918a28745e3811b0dca2c2407e4eeb9d2e34bc606844f16e60c64355800d1dd53c7660e8c1b143a046c58480fd0dca2f1c46285891b7a372c2b4870115023c6e3c08f19999a173a78bc2e31e2b2f1c37280fd1e272c24788c11b14393c3e4a982c10e4633f472084030fb63c241054ed99db2305a786cea7068629dc71d818e9e1737ac7038e631cb610a41108aeb0dcd3c2621d8ef904053c1e77b8a709e0b111c0bf8a829e073adc5578751174936e67348a129b4f30946d38db89e03126c6ce4eff8e46284a77ec7db04053bee6698cd91b7d3be657b82269def10cc60b4ef599fa34d46988b071dce29ba779c95d16d53bc60b185bd0dc13bbe11c8a3116e6221c3084eed88c213e2775ca070c4634b2774caf7088d3b9e5b5895d18193b9632486729dc71f6c4bc4ee192ba097a76fc25f12ba198276ec88715062dcc57b8a31088e08e472687529db71f3c76cc433002d3b5e60b8ed588663012769cb690d7d36de5cf82c29da31a7c7688a4903d236da768cdcb03fe0b0c767ccd119ae36fa766c50f0716364c765c37908f93b2676088d69d8f0bac1bc847d0a521b1452d4ec58b261c942874ec384da034c4f18a4311822ef45be86510e0e37142b784230a7a12c438a8581105e23740aa83449d832f4440e4d939b26072a6cacd95018136ee5358dba9d7f20345614ebd816e2cfa75dc79706d53ae64a785849d6f04e45224eb58d3a0932759c47500713ac65f188349d5f10244f44ead8c6e078a755cae70e713aa618088e09d4f146c06d4ea596c61ee2751c39312e13a862d881589d3f124c02b4e9d97361fa274dc3d1134d3a662f6819c9d2f2a7437d4e95857e229a749c4d501353a4608f8a249d1f19dc1164e8d97ea210a745c41713e93a2657987429d0f0c4c4794e858c86367a741c1ed1b3d3a065768d9e9cff1cfc6cf4e7d861a367a73dc8ef1b3d39e640686f49cef20341594e75901a226a739c80d099539c66cf84f30ec539be6cf80b30ec534be6978d9e9cdb1a646cf4e6b8492367a734c4711b3d399e01a8d9e9ccb2f7c6cf4e639062367a730c4071b3d397e4f28d9e9cbb18cc6cf4e5b83be367a72cc34d1b3d395e6cf89271b4139566cf855f1b41394e6cf811d1b4139466cf8a211b41393e6cf82291b4139366cf84511b41392e6cf80191b4139266cf8bf11b41391e6cf883f1b4139166cf84151b41390e6cf89f11b4139066cf88cb0ec538fe6cf85010ec538f658f8d9e9c771dbc6cf4e398692367a71bc80d14d138d640686bc9c67203424c4e31901a0162717c80d0b8a10e2716c86d1b4138ae24e8da09c5301746d04e2797423682712c7f31b41388e1ec8da09c43368401d83369c3f368441b83369c3b2d946d04e1b8f76368270cc3951b41385e4b98da09c2b16cc6d04e1382b63682708ca651b41383e35d8da09c1b) (ReplayFast.packedGroup 6 0x1e286cccdf195a143c83b88a100a61ed431886970162201c65788d721b23b0457e87250b26404286ccd0d075631441e550d79d421a8286acea71a6e34c40b68e7f1339434e4a9872320d33a4471f8e8920d22832868cebd1c420f8c5d580cd009a388c3e28f2ca19f334466b8dbf0586336c5bf8b9f1a3636a478985b7085236e448350cd9d12005c538875906ba0182865c771085943266578cad1d8d431e7498a9ea18b33d467b8708a1873a3416b50af993237ac6fe90aea11f387c09d8c8505393c5e66983450d6a22847468cd103fe3c5478b8aa10851371e66f83451b8e05546568caf11ba423c7638dc8a11f423c41750c19a3634641238e6b0cc542fe08d8f4aa17b399c73180cd071210a2761ca5b1d861b14294847d071542ee67e8d650fb6080c1ed90b99eda089a85bc8bf1c9a2ce2780c40f0a42057478081a51a1636fa85accd919ba424477d50b3918a2f1c37280fd1612046c37c8a99124a247c32e8e131f1542c65cf8700a15f28246fd821f1bc218841ad4f1b969e226463f4dcb9b7a372c84587011e3542b603b84b517823afa855c5d50a0a262414e8c6100f142a637585d4a14f17543758988a14b3a4c37e50a39876220a850c8c11485427e63882a2a13b386c70b8429123e2a64789509b9b2a11f41c54daf98e22f242d28dae9edf3dbc1c55099901a09da84bc6b5177a3d1606988c11e8942567508d331a6a0dc2849c5a11bf61ea2833ce9120cd3b8e6b28ee2a123016c2fa81a51b4e126c5bf4dc58e0e15bc21180f3052606f41b380330e6e297c4b588dd068a20bc6e2908f8b02194438a87d1096142365be8ec30ca22a646e48f2703fd422e0928569145a2a0460d8d90a1133aec4dd859120c93b1e76390879b663b226e3ccdf1a923ff41a2842302aa237441785810e2a12c43e8853d0ca20f2c72a8dc6a10b22bc259508384da2a6479381ff19be41c41a290818d6a0ae26cccc991d2237ac5e48183169e28d44288de11c0628226e1c593191e324c6568caf1b8636643d08335019a389c1094f5f9ebe1c6a83fce9d176a339c367507d948e41427dfc38b1f7e371283dcd2f1d2e281a765cdc31d960e2a83cc26d0df141de6698f2703fd417e06f87cf0d9e0a2c1cb83d320be10a283ac0811bfa272a6cdcd711ade364e1758d931d82366a839ce8902ae24c44e150719e9a2872837ceb30fed41b62de844ea0d739bc62b804d1256139c11c8fd90c2238f474c81b71ce941a676c8a12a0cf26b46dc50658a92393c58650639d2e387c6318c6f0dbd418674889ad209d414674b8e1f20a1417e63889071c6638646f18e9d17923acc3678eab20bb258c3b4814aa0b7003418c816320ad416667f8e6f18ae24c4340804d120e24ac71c8238a0af3adc6b2831f01462e9282ac91f09ce39bc48f860f1601414e75b8d65063e2cbc5d25051945e385436f504f9c7e284c76c8dc0a09b410476d8dc09df3111c77c8dc0a0973a2464386b7037d412654c891ea08f0bac3d0504583ba274458750439a5e1d4c0bc8a06a08334c4699828aa07f2a1c7f5503d85fa2b8c41781550b020d1438a8dcd096140ee73885651ad6295281cc3a31816352a81bc1c1168540d674b8d2f180a29c432a893b174940ce74b8d2f140d3dee2198a109feb2f742378ff50b0137661e58f87052606f41b380330e6e297c6ec88dd1b9a3dea6d9cd6d0a1e36cc1c55031983a3e82817c4b3115e0ed279dcf3b142140b67cb89c09f033e14426853d1f023cd62b78fd71e693c1674b8d2f17563c147f6502b9d2e34bc30780a3063e19545d290299e720032799cf331cb1409e6e78c049a0b29dc71d843510c6000c21d83a316e60c6457b810b04be27040768f67015e0a2c75281d51a0940966b2853b00c13fae74b8d2f0c0615947f550238dd60ce27f0c1dd1fc1395652d86c51caa14a27c5c5431f1610a2810c8dd02a9407e23080d69cab35c472a501d9c7629dc3c84e559caa32ac46b838b1d82406e23e82eb06f13eee51988b314b60e2c7dd8872a03338ac60950158c3e405280bc5930a06405639289d31b35404652d8d47202208ea809ce9f05193d3e5548f4ea0230e2c5f7826716de403e43982c6a01b162c15a500b918204d2804c26d15320ae479386b519a60d126d1cda30ca1401e1bd8009196140165198650a00725bc11050019a6234cc43c4fd580fe3f527ffcea708793cfe3b58f3e9ffb35242b78fd704cd3fee7538c129ff3192410e4ff78bd2247a7fac71511ba12c40aa8dcd06893f5671f87510d263f540304ff39b8a19427c0cf8106893fc675c88c89fdf1c544a582b49f273e4c52d4fed975618427f5c6111e0b3c143a94f778c9e3dda7f4ca1d124a19727f3c0cd0a1e364c3d04fa7907a14a47d34f3f9cfa20b479f4fe5914639627bbca5911b63ddc0354fe38e2a160441782fd0122034c5ee889d13c6290c55e8f6b032e1ac41a1853301c23f627f0c38700d53f7e6e486509fbb164c46b89d30a053f6e30f82eb06f211f41c54fc18ade3f043834fbd9d8e1c1c2b784230fa214f432883cb14663ef44594fd98b7634ac0af4da59d563f0a7a6c6751e993d2e1028f4a9f0b3e140124ed185c63b427aacf551b493e1e7c383209b2f365c3c24fd79eaa17f27eacf0706653f4e3e78433053d3c8613686f91efa307c6dd85b71e42))) (q (q (ReplayFast.packedGroup 6 0x2f1c37280fd141e345c68a8c8520fa241c1d08e6d0f2241bc70990b31c1638fc123866305d20882837ca47190a3adc70f86df0ad61f544d6890b08522c1c6388bc906ba41ba806d0df1b563edc8068eab074226f448385e3145e37945028384a01b3ac44078611168a3a8c48582b50faa16ac2b58c8d187a2afa7dbc6f9124a23145e386e501fa283c7038e13216638547058e3f048e198c4838221074238e4832849109e1438675681211e5a38ac0cb5015a02a140a873ce6f1a1a35cc37883a3084e296c66f90771142014c3da86310d2e02c440390d907960eac57e90110b26364c3d083791f7e19445be8bbd1182290c4f180d304da2a64501804d21ce43847db8d171d5a1be4281843519a6422c6de8efb0586337466c900d19be034c13686f919a6422c6de8efb0586337466c861f1d822e3458888d7143a07fc2c48f7d02ba42446ce8b9f0b6e3c8a806c7250a1e32ac46b8a1d13a624941558b8d03fe16247be88c502ba2f1c8488d9d0dca2e7c07e85b7141e403474b8e51160239943db8e67120e088406681270ca60284849500d943a388448f8355201a1f5464286f9124a23145e386e501fa283c03c90b31c2a382c483822105d2419a806c355191a291c25b4f238eee3c8c7288e651cce241c0668127014211ca791c77719be41dc069826d153222840298517123e387c1aa8587096e11cc01b8885191a3aac55b8ea321661f5404887ef2099394674b87529f6f3edc3478bd71ca13ede28787251d82235c56a83ff1ca3247c0668e670ea5438687090e719be41dc45080530f6a18c434b80b1100e343486c83cb0756296c6c983791f7e280c026865116fa2ef44608a4313c6034c1368a9915fa40443d08d730de20e8c2138e6f1ca2337c83b826d153240442c98e6f1d821c94287868f17ae247c0668e670ea5394646b8ad507fe033448f8e670ea5438666f90771142014c3da86310d2e02c44038d0d21b20f2c1d58a5b1b260de47df8a03009a19445be8bbd1182290c4f180d3080a0b6457e90110b2635cc37883a3090a1f0434290df21c2394466f826d0df240442c98e6f18ae3bec1618cdd19b232ac28787250c3e2c440ff8f7d02ba42443bb8d9d21c62e7c3ea85b719f608e47db8c4b1e453ede71c8197120e049c09784729ca3235c7608dd50e4a32a42874ee39a6a34c47714dab9a6e34c40cb8e3d1cfe177a6eac5031a6e34c476089d30e4a21942878e211e5a382471581971c7a177a873cebd19be41dc45080530f6a18c434b80b1100e343486c83cb0756296c6c983791f7e280c026865116fa2ef44608a4313c6034c13686f90a2e101416c8afd20221e842c98d730de20e8c24287c113061a147378c571df60b0c66e8cd921ce3af466f90771142014c3da86310d2e02c44038d0d21b20f2c1d58a5b1b260de47df8a03009a19445be8bbd1182290c4f1851701a60b6457e90110f42164c2818d730de20e8c2f887c11306216469a8d311d5a345c6ea8d151a2e3ab475e8cdf20ee228402987b50c621a5c05888071a1a43641e583ab14b6364c1bc8fbf140601343288b7d177a230452189e301a609b437c8405026a2bf480887a10b2635cc5468b73118e1bc41d18169090a109c12c8cd3211636f477d82c31a6e34d46998d311d4e2c9c44e8dab0a1e1c9430f8ec11622306446b81ff0b123df44628bc716821ddc6ce86e5173e03f42db8e511d561a6c23984fd024e3eda728c99d1c9e39fc14180cd20f6188c49d85731e6239445b685fb12c205cc8064dd5832e06846b28dd51aca3ab475e826d0df240442c98efb058634d46988cdf19ba3364655850f0e4a187c58881ff1efa057484887771b3a2e7c2db90dd1d5a3af438290db1d561a6c23984fd1592049c04887d5120e25d46e050dd94de3a8c0c290dd0d35375646b8ec113a61c9458888650a1e38847158dd5195229bc751818501221a2c34d8c631065439e86f90e121ce337c83b88a100a61ed431886970162201c68690d907960eac57e8a5b1b260de480885931d821c9428781ff1f7e19445be8bbd1182290c4f180d304da1be477d82c31b3a2e7c7be85b719b233740ae90911c42140c4e98865171a3af454c8a030f4235cc37883a30f821a1469a8d311b5633fc6b2827d12f232a43ed90d11baa1f5448f8dfd20b2323403c50e791ae32ac28787250c3e2c440ff8f7d02ba42443bb8d9d173e16dc87187d519f6439c09390e4a1cf3af469b8d31006e11cc7518eab21b63d9c0cb50e5847238e448350e392622b2401b50e199be41dc45080530f6a18c434b80b1100e343486c83cb0756296c6c983791f7e280c026865116fa2ef44608a4313c6034c13686f905b22bf480885931ae61bc41d184850d0a39bc62b8efb1a6e34c466e8cd90f8a26d42df850f032e1c947b38e3d0c3e3b047558b1111ae07fc7be815d21221ddc5f08931047233ec3ea50df9a6a34c444e8cff1aca09f286ec68b0121436e75e8d331a62436c3458a390122033405686cea1b734cc698869b08e613f4564812701220a2c3ea83d3120d36ae66f90771142014c3da8d0d21b20f2c52d8d9306f23efc3288b7d177a23045218405113a3af44f180d304da2a6431886970162201c1d58a0315fa40443d085930a0632ac7108ca911ae3b044e98725171a21948688dd5123e37f46428dab18c2) (ReplayFast.packedGroup 6 0x3a5c67d8e6f1a163434744815f10d634d474f8d6b21ee257451881f5151a08e447e8e4d01722c1c22785bd001a410c6b94dad913a101452188c11b5a41648068f8708de145c17e8bdd0b021c5425886d71b9a14f42f1834508461ad47e090e91142365478a811b1e4e03347a58ce30582339473387f9085239448738c05044210cc16e837511be1ae26d6c09102021bfc6d68bbd16fa19447dd8e971b2a1e8484d8a5b0a523efc36290fb211a3e9c82a86031b253e9e74b8cfb1a1239bc6858e891ca22c047268e670c1e15cc77780cd160e0d4442c8d9308c21e844c08fa71c5d36b60668e670ff2394422390fb02fe3734541887f0c22271c2f1835104ea4362883c91f0bd2420c492865d0a86060403e91071b5a3d348728c511a1a0f2c84180d313c6290c4608bbd16fa1944669907714b62a647df903d1b2a02440668f4d020234340c582ab1a6234d46998cdf1b9a07fc25887150b0243fc88486e1053e16f42198525220222745ee80d321063c54790891f190a417a884d0711a1a373430889c706a224ac86c889d04ea43f42024dad9b5a320c884809105fa40f44178a990b02046c38a8b09096203f429e86e508462f1c8748ed11e4e0b042144dad9e9a439482c9083143a314468683cb19f63a246f58dad1e9a0d146288d0d0796420c06989e3148623045de8cfb1a1239bc68587ef0dfe42346eb90591fea2f7454c85811e4e1c5487490db0961375e44e892b1bae36ac60f8b7f1b7e0b0c5cf86bf0bd237ac29e84230ade3ff452d90e91fae38bc7938f630f962a64214895d17921b0c7598db104ce16948124dd789621c542c0882f11ba055454c8f2703fe296c3628529213603346b289bb1bae18447cc86aa9b5b024417e903d105e11bc54c8581113a046c38a8b09096203f429e86e508462f1c2b78a5b21d23b447eb8f2719c20b045838429044e36b41338bc902fe1694759897b20494446872903d04d9443e7f58e511b26111c13a817f1506271a886cc05221710cc46f51098fde1bfc214908b158a36f42c481ff1b8e2a647895107a0b216d41dd8091113a441623782fca207291c6429050a20324ac7ec50ff85960d8486c50fd8bc6290c43f88c0a1f72ef45be86511a12342c6868447109e05fc4ae874915062a347178ffd14b6372421186c50a7a14a443f909b0bc603343fc8611138e0d4413a8d72a1f334c467d8e6f1a1634347448e9f08b243dc4ae8a3103ea08e447e8e4d1ca602e47758b06a1ef3a7c69a8e9719f639bc6858d0d1d1230344278b070ae602e450388fd1c9a212411c866f06ad43d674b8cfb1cde3a245b5830b12ba19bc606884f06ae2c1c11c85731c9a281a879cdeb187e004c6f050f1824e04bc0a550ef9a12342c6e0904d21db2164875ce2f08c226027a4c2ab1bc61f543408b5918ca22543ea8c3b190e270a610cea1027d3c663c083530ad23c646108c1d1e913c6678c908aa06f24244c684bb206d43a67fe81fe9e6b3cd41a250e5806641661b38f4f837a366e1498f879f0e03cc2118fc106f2366c2b78f4f0e0d43466e2877114393d367a68a1ca1b7108c29e50dd900e3c8e05890b38d2e376631890718f6a403680684cf20e137160cd8dab9b5637148648dd89e9f43241e54dab9caa3712806c0531142123c8064c2b9baa228435a8cdd068943868708ccf185537568708ccf1e4d438666d81fea01b41dc1a24fcd9df60d126e5cc4f1b95336666c8fcd1b6d336666c83449b6b36d46668c2ba11616246de4db79b6a33347934db599ae07fa6c8cdb51b21437e86f8db7185630746ce50df984a40245bf4d9d978236fa760ccdf068941de66f90769f4f3e9c6e45009a0123b040848ab508713b067608a1513ba0422760c00115ba10e2804d0091d82000439784389d8328542008108a01304240dc84389f233a4c1b68a9ea107420c8048f909f6f1cac176898f21cf320c7488c7115d6383437350159d660e844bf8948a0233aec1984da79df60b0c66e8cd90fe22e7c5518da716fd436652d8d9306f23efc3288cdf20ee228402987b50c621a5c05888071a1a35cc37883a321b20f2c1d58afd2022164c5be8bbd1182290c4f180d3202a439c7db818b04da1be450e89250cba150c0c0807d20de2b144628bc70dca03f45078e97084e39bc5d58e511602381c731842905ba08846388c8315d61b9a7dbd0e719be41dc45080530f6a18c434b80b1100e343486c83cb07562bf48088593202a219421b8b8d03160aac44a8a5b1b260de47df865116fa2ef44608a4313c6034c1368a990df2145c202813505b201cc3d08d730de20e8c104827f097212143e0843515762164669908b1b7a3bec1618cdd19b2247c7db8cdf20ee09b454c891f0df240442c98a5b19a6422c6de8efb0586337466c8ec10e4a143c1c58a1d08fa14a436281ff0b123df478a815d212236745cf85b721be3af4016900ca1bf40442c98ec10e4a143c70f90df12564384654889ca1bf40442c98ec10e4a143c6a38d431a6e34c486f8ca91baa32f429681971b563d9c0668eab0946385c30c809104ce259c7a74fb791ae28740ff85891efa3c540ae90911b3a2e7c2db8fb7143a337c83b8a99123e3af40eb900c9f6f423c70b80cd1376385c7db80cca0df334c8458dbd19be16240ff507d9c4e0d7c30c500d819a403437c8925118a)) (q (ReplayFast.packedGroup 6 0x183278ece890e2d372e74481be9f9b32d44b050979d421cf26d4cea111d93e9672080929b5f3a7443c4f139d6e018284dce8904053ff665a8bd49f83387c7e04e519a5e39426e4cd3b1d5e238a847ce97211d42766e3909c9b873a9c6e1509f9d22427a800ce9d2001410674e9040a0873a5c8214ccb9d26332a6dcce911b713d9e7538f66a0cb3aec83250b79d1a42da6f0cdeb1bc13cb67108f2ca0eb3aec83a50939d1a424a82fcea7142e380c3335009a01212d26d6ce9d09fa080459b4f4b9d4e323c649842b1bce199a801cd2f1cca3942812ceb707b53d567598bc89b7b3a845b08a9504a61cf2845cc711c322f22793c197157a290a841c5bd0e393c562358e329b2b2c142704f359d4e2c142ba8c129f833a5c03c82df0dbd3b9e7738fd89f033acc4a450d59c764352790cd471fe13b06749896e9e931f6c67e8dc0a1f73a4c2d651079d12138c1ae8758a1e7301469783e31ca13bfe71f8e9105823bfa878cc51055602146f190f121e641744ea835f127a441c87d8b8d2206378c155905d1d5631440c58f4921ba3c8c838900d1e9a0eac5018c5103163b04838900d03160aac790900d1f0a14f425887150b0220bc6f58f81109a1be47e08f351b2a28740668f151e9a420c54c82fd1e4e1bfc0484f15923e399c78a8a1d124a19742a1818100fa15bc7eb8f350dfe1fbc2da908b1e4e36f445085890d6a231456280d3178e10a45ee86e521ce320c373889d01fa3cc45e48e8f1eaa099c5078eb30b4a409413f853b08c235246a38981035e035c8628e2f1a02340c8014f158122145c17e89e317ba1ad478a8a43113a22844608f27023621fc67182c119ca3d2c2f1842921ce320c1108bc91eaa0b741ba85a50d72237c6b287db1b593c865be8bbd1182290c4f1840501a6145c44e8f151e42024467e86ff0fde16d479384291142320c35a83451a6234d4699905f0866038487a4ec183fe346c68f8a5b1d8237247fe8a1d0d8a2ef403985291182178c84d8a43019a278c20280d30a2e227484186b50122247c45087ef0b6a399c789811b08523d2c8738c83044236bc16e83750b5a35941f18fa511bd3d267a48da91142425c0ff8fcd1e32372c2c488c5178e1b9407e8da90e023e1429e84b10e2a16044178deb183e034c17e89e317ba0244521889d11822ef443f8b7d0bc63e0442686f915323f0448f8d95143a033478e89251cce333c6718ce50be6283c5bf8b9f0d7e3d8c21490e719063cc41108bc91eaa0dd42d286b911be35940c28dac9f9b09b466c8c2b0d6a1be47e68f7d02ba424287dcd0d0795441e6868f1920b23e1c6f182ab20ba3aac5c69103220e3d246e5804d1b5243ec0ff8589118a2f1c37280fd11421c04628818b1bd6307c1e590b51b8a36ac82c8c510796312c0ae85211efa4444290840f06de1c6c03e81810a86216c3b88a1ca223103c37c85e906de09b4888891f01a602446978ff5113a2a1c868842d1212263425d86151e1633fc4958feb1d860de46c984e71ba942d685a83450d6a034c85e90591f0e36ac6d488a1068a1ad40698dcb03fe16240c58deb222205547fa809111ba22744178a870b021c5450e84b10dae14f42f18ec308460de46ca856f019a3f5c7808a871cce1fe48874f01923e17a4492865d0a86060403e871b158a0dbc78085f30852320c5e48eb31eaa099c2d290891e76409285ec6f91532247c78e8ccf16fe2e7c35f8f63217a3c640ff8701183e333c5bf8b9f0d7e3d8c6d488a1068a1ad406989e3148623045de8b7d0ca23eec6e58589118a2f1c37280fd207e3c640ff8701183e333c5bf8b9f0d7e3d8c6d488a1068a1ad406989e3148623046e58589118a2f1c37280fd1bd6399c3fc90f70ff2399c6978a1d1c621fe473385d3110e19bc4ae821d0b3240cc3078d93196639ec81d4e31924a19742a1818100fa1c6c1b78f0119ca24ac7288611088e0034543817f0b7a239400182251c6238fc748866315c22f6c6a550f786f23f04211853d096221fc38a85e30b0220bc17e8091150e17cc21490e719063cc45e490331d66111c0068c0502fe16f421980ed044a284483f90650ed616446a5503f819a36543d08fc1143a108c492853d141e12c443f8f0b0e2a178c2c0882f05fa0244543903f221e139c6c950bd913a11bc5ee82fd0b02024438a85f309621b5c214853d0bc6439c64184231e622f247aa856f1f823acc7eb8d9504ce033485e90891daa40ca84bcec11ffa425a87acd6514dd36b61f18fa5886640d27fec98514063ff46e4884d1caa3e9276aced514213c76780836f0e3601f40c085430cba249450e510f9a5e443a6eacedd0c2143ee4508c5119a2337c6e38a5b1d822a6435a891f01a634bc4f18a4311822ef46db84b10e2a16044178bdd05fa22740488a871a1a0f2c5be86511b921b14294909b019a399c3fc90fb1ca136de7fe84230fa214f432883cb1caa37226d4cda91b6e375478e815d03fe424476751079b563d34872804d18a2062c68683cb143a441c8388c511a1a0f2c50e804d1cde312c6d68e97009a33ec7378d0d1d120eec49590f521ee43e43608d6b20d62574606884f110e2c1c308857309ce281c7268239126a05fc4cd8d72a0d701341dd892b21ea33ec87c86c11ad626846988e971cde343451887e3151a35cc2738edd20d543de1dd892b21ea) (ReplayFast.packedGroup 6 0x1852768c4291da203f43725037a06e07fa94fc1ff06de103a94ec1ff0b1218f280dd01b0715365e245804d126e280a86dc48b0796365c86d529b891601346cb884c9eaf3d5c2454f5b9eb6122a791c3cb0bc63c8c5be80729f0b0f2c0268f850a793d361e5856f21b5367e6cf83caa1bb43741d583ca9f6b065c15a8d9b1f6940860cb82b51bb22af409a50b3a1660b640cb4f9d832e366c7ce4f4f9e9e1e4c15a500b856a402c6ec5059868a227482c846f204143961a2809121ca2b8c0aa5081868a247c8408f4c9eff0d147bf8154a08f411c0664f879f0e1b5c2f1529990fe178a882c89d012241648825297913a02448068bdd0a2d4a5644e8bdd01a541c6838840511393ee60488fb920194a4e07b8bfb126608d2807ca5b201e099a7cacf9514b54a4655482669faf3f5c133528f809a15bc4264ff7809a28cc5014dab9b563fda848c8af174e4242613c8af119a309a6f0c8af0ae23782946c8af07794a2e45784cca51322bc02f5287915e2eda942c8af131d381637584531c094a0e37580c3184d4a06375812d1bc149fe37582a6a4fb1bac3ae527b8dd6200a93cc6eb05e935ce0bf899b1ae5352e0bf86711a953f960bf8fe49a5b05fc2ca8d2ca4ef05fc60a527582fe2ae2939c5bd0f660542938c5bd044a352a937c5bd028a34b2614c5bd165230a2717c5bd11f238ba936c5bd0e2549ae2de8c0ea4d316f44ff52678b7a012a932c5bd07bd498e2de8888a4c316f428f525f8b7a149292ec433071a054292dc433089a352a72cc433012e396292cc4330efe30a292bc43301d238ba92ac43307e5494e21982d4a4a310cc4fc524f8866245a926c4331729492e21982faa49310cc06f524781f2289c702524581f22e02921c0f90fb1490607c81d8a47f03e414a4c97967a03d464b523d967a19e47024c7f967a2a3c63f4f2d967a1784796523b967a181a91ccb3d04a148de59e8466a46b2cf40c35233967a1f5a918cb3d077148be33782bd1cb148b6337895b1a5948ae33784db185148a633781f11c5d489e33786e2a44b19bc18252238cde2b92910c66f17513ff6230802b1ff9487e23086f11ae5487623085a902a1486e230892d18514866230861aa42f11840f2521588c22bea909c4611051484623085cca41f118428a520d88c22f127e6c7a707063f32905c7a7130e325a7bec7a708423df2904c7a707ba4242903c7a7134948163d38b50a4071e9c20852018f4e29ea8ffc7a70f6147f63d384c8a3f71e9c48651f98f4e17ba8fbc7a70d1932c63798441196147d637983b1192d47ce379801b1c0947c637987a3184d47be37982b11e5947b63798a351bc147ae3798bf2a3d31bcc48a51e78de60cba8f2c6f30fe9478e3798174a3c31bcc58e51df920e0c1c1cc51dd920e14842db4dbb920e2da46dd50b196fe1f5424d81a49e332dfc3ea90b11e31476e4ae8a8d1ae547664ae80151a95475e4ae8b231cb147564ae86ab1a59474e4ae87cb1c5d47464ae89aaa39f25742a951cd92ba07d28e5c95d0fc547261798fcca38f267c79651c595223cb28e1c1911e5947064328f2ca37f043465851bd843232c28ddc541192d46e61178e04a36f0f0470251b58bb631fa8d9c0211ef946c622b8f7ca35f2a247be51ad898242428d5c9391bc146a63438de0a34f02146f051a58aee3ff28d1ca3b1ff946860c68d72a33f0f146b9519d8bba35ca8cdc0cf02a1466650f8d4aa32f1dd472c519589a639628c9ca531a5946463a48e2ea31f08ec57e518d93c6034a8c5c13d081d4626290815ca30f02942be8826a30b2b5c5ab518384c6064a8c0c91b08853b465e38ed09b2317d46c8517f9546364626e8d90a19b3adc8664f339d4e3ccc0c7504d9d3a41326ccd0af1b313f567488fd49fd73ac47f550359d6e40d2845ce912115438e75890e29fdb3ac47f64ef59d123bd279ace271e693cfe74e8c991ad23cfa82ece8d20b941f675d907c9e533a24794501d9d1a407280ccea7203145f67548596a2f73aa435651799d4e00128bbceab0a6145d675588f6a2e73adc5d251719d6e21c28b7ceb70fed45b675b849ea2d73ac403d51699d620fb28b3cea106e14596750858aa2c73a8452551619d1a2d628afceab062d4576744865aa2b73a2458351599d121d628abce89141945566f48902a2a73a8c04151519d4612fa8a7cea3179945367558aaca2973aac16451499d12270a8a3ce9314c5451674986b8a2873a344b151419d76186289fcea70bbd44f67378238a2773aec48751399d4e267289bcea7031d44d675383c6a2673ac440751319d62271a897ce8d09e144b674680aea2573ac430851299d622f0a893cea9147944967548462a2473aa409851219d3a12a288fce9d1769447674e828aa2373a7403551199d1a1e4288bce9d0d9d30a66148566a22b3aec5e551139a3e03927ccce93033d36c675e878e9baf3acc4ed51099d761d7a87fcebb020940f67558746a0ab3ac45f04fa79d1a052a846ce8d07093efe758824aa1d33ac434d506b9d6211ca87ccea7042540ee75d83f09c633aec40a50f79d3a02aa81fce9d09dd3eee74e8b36a21f3a741694f019c1227ba85ecea10a4d375675888329b273ac401b4ec39d120b6a785cea30cbd434674e87109feb3a7445e51119932282285ace89157d424661489b69efb31644fe4f639d12)))) (q (q (ReplayFast.packedGroup 6 0x4dbc83883a106c2055c67f8eef1d463c729ded3932596055c0f590a322914ede0ab914918fa47bc714920aa7773b140ab9149188230f461d907122fe35ac9dd936b1fa2187c8238e6f1a3234747448e6b27524eda9ddd393277307ac96553b7a3aa4eba9dad26f26114ece66891eb02ae31349d88f1d2292378c6f28c3d22fe4b8c0fd80d921254ec6626914922c230ec0fd917ea75f346c6688b6710c64af495b83971c694eb667f9314a75739bc68c8d1d190232a483890c119fe3bdc8c953a99c724dac7e8861f208e39bc68f8d191cf6475c43190c0a74f14644059380a74b475c3309010a74739bc8238ec506a20b2c73d8fe51cb24c3469592fea73f3de48c69295273e4e3c79353a1971a062c70992c9018e4b2a9cfcf79231a4a540098f26a73b07ac8d6539b9cd63caa9ccce6b1dfd4e5e60f8c2317824ac286ecd0d21b94e565c68ca90f8a17dc8e08dfd25a14e4e7888ed0a72338b4988538f987e379c8d34db78fa236dc8648fdea71b463485084b125323de47938fef252a3dc45828253056e3fd29c5d0a1201641c41298fb8a7133ff49c3c4b922614e1668a8d071af634a469c8d1f1a32334473383e31ca2213c6028ff923a2476c8eb924b1b9e442c73f860f2702359469f831f270a0e8489792f704ea293c8d253859cce35ec68a8d071cde343468f8d191a36347466887f9270a399c6bd8d2b1a1a33443fc8e51001a213c8368fc51e7249848ed90c1063e242c78a53859ca200344278ff91e72498c93291db23ae0c7c307870919ea2234533916f112646929c1c0b922b54e0668f8d1b028643ea80bc61f202d4dfe9488f5a9e2b370478a916ea6fb4dcc09391dca6f735249bccfd7251d4dde8bc90190a8e4aca9bacf931e223f6c768818b21cd4dce8c593719e223d629a5ccd121be4d2c60f8c2325614dbe7fb8d4925214db66d98f93005a3dba9b5d18f1a92403a9b4cc5121b94d9e5c6861f248a3b14823802d1c46471a9b2c0171b9e216490793639c72341c9b0d0c3268e4d62893c965224d4d7e7ca933fa67e3f429aece85011e19ec89b535b992a323c9a29294a6b338e488c53579b4e4d2c8ec4cd599aa3b327b0c6f91ec14d566578cad26a7411c7f38cd59ada3b229a5ccdb26953c6678c8cd50faa1fc40d24cd5999e33546df53519b8e4d3e37c8fe8a69b38e467f8db920c2218c3829314a6973c9476753499cc64af29a3cb5f25ed4d160d48c7d154d4d0e73182e905ba4af476b907aa683220c14d8ebea67f32bc656861f1f454cf66858d091e4a367299dccfd102637027d7cea71d1a3eba682ce9d1d4e3412777cc571cde3bba6c8c0770b9e2a045bf87d5060e25dc4338d909eef3adc74e8f769f933a4471f8fc89dbb3a5c6978edc9d7f2f0403b8ebe9ba73a346e953398e063a246469051205e270a827ce91209d4cde75b8fd49e0b3ac47824f9b993235847cd4f0f9d123a44787517f80ee173c5408b7f093645fa99ac0770b9e2a043ea805b1b2141867349060a667387c74b84770dbd40ae75b902a9fc317cc74e8fe09e07358c78151119bda22bc0079110a66337b43758c0722213e3e659817f16a63e3a997c17f08f63c02996c43317da3c02995cdef01f229d43fd53299bda2cf42249110a64f37bc59e86c90ff54c963378aef222544f662b866f06ae44f2991c4610a56444a990cdef0f4e01943fd531f9bda1bcc4289110a63b37bc37984a10ff54c6e659895d0b323e3a98cc95d10763c0298bc95d11e2444a98acc5712ba28c489e53139bda087c88853119bda0834888530f9bde0a143fd515598862bfc8aa530d99660df47c7530b996603147c7530999661e947c7530784aa3c02982c03f1e014c0e3a09112a603315c342913ca5ff315c49a913ca5fb315c094913ca5f7315c2b6913ca0fb387483e50539322414a844c513137a4222784ce911cd633f471f8e890fde175c5208f090665411671f8e910be6411297ccd011d160e3a97bcd011d16054a97aceb90e414bce75c82e6a5e33ae40e352ef9d3634cc17b52ed9d3634cc0ed52eb9a663a6c56d52e998e23a4444552e798e23a445e44d3b9d5e34ec06e52e59d3204527d0cc951f41404e64a9012a5c7323c75689f2a5c3323c7568644a5bf323c75681eea5bb323c7568af0a5b73ae45f552d99d3609a296bceaf192217aa96ace8b188a043a969ce1f1d2e2212968ce1f1d2e01e2967ce1f1d2e12da966cc711d222f22965cc711d221b9a964ce1f1d2e0a7269ece1f1d2e1b7a752cea51a7a19aa963ce971a5e1952962ce971a5e2c02961ce95052d4b067578d3b06054afe7578d3b0a3933d67438cf50c254af671f8e9114253cde7488f36a57738fc7488b0e9e573a4471f8f2aa5733a4471f8332a56f3a4471f86629dfb3a2477e4d3f9d5a34e40d04e9f9a6a3a7c69f88fca56b34d474f8d3f06394ace7528c4917154ac603b85cf15021fc48bf50c19d2243026efcc491bbd39d674c8d311ce939e674c8d311cf139ce74c8d311ce539de74c8d311ced40c664a9030a55f320416888ba9f4b32640bf8a971f494ab664c85bd0dee3e92955cc9912ba227c7d252a9993206647d252a78226205c27d52a58022293431f52a390a6038c43752a18cae26cc26f4dc5943a08846e2877110b542fe50e90bf0441432e50e8dc521953d962148f650976) (q (ReplayFast.packedGroup 6 0xd848d38de91bc64a948b7888d230239ac565918727ba10d47a09213243a001c67392eaa3034604832913d000d4a8e7a687071f264a8c61f8f4d27b2436c10092391fae1c1c7c98fdb0ec215345c6901b190237346db8cab1c523b248e093111d7a3acc4b3814f1ede1a946b28b7b1162138436890311d4613f42bf89df075217248b78f85234e48ec93e8a711bf6378c6d88ddf148e3dec6428d3d20ca42248318c5d074221d48be8dbb1f0e4a749cf8d531eb14a8e6b18ecca5d7422497552a5873a29c47a08f7b20ca4604953ce6b27b935e644a8c87236a257c6e551819b6e0e8443a8dbb1f3a4a749a7cf7f269e3e2a8c3ce6b25723d0477b80072212395c97e4d4d9f26358c7664d539f9e3c4291ccf4d0e0e3e4c7ed8335160a358c766852d1c56460c9c78bc11e9a1c1c7c98b051ac63b342968fdb066a48e47a687071f26406c5828d631d9a32ac7648c810a5a3f6c71591c11aa63f5c3528ebd1a9a37346db8eab20ca4f6c4305239a03237945e092391c9e3d343838f9320362c146b18ecd19563b24640852d1fb638ac8e08d5327b23f5c35290db27222dec3d68ebd1a9a3a748658db7230e003443092db20ca46046d5868f1f0a0e84844933d253e3d9456593dd086a3bdc909921d1af222349755181a30e36dc7f48f5f253e4cf47a687071f26406c5828d631d9a32ac7648c810a5a3f6c71591c11aa63f5c3528ebd1a9a218483287ed2472395c6b28ea71a560e8469f92faa30731246219178a30b2fa47cc5187978237346db93daa5b7183c96353db9a16342471752399e9a1c1c7c9901b160a358c7668cab1d9232042968fdb1c5647046a993d91fae1a9486d939116f61eb475e8d4d066a432c6e68db724723aac82f90191892379c6f28bc127b639ac7368f65253e4cf29edd10910c2001c104926527b548e67a687071f26406c5828d631d9a32ac7648c810a5a3f6c71591c11aa64f647eb86a521b64e445bd8d650f5a3af46a6854d171a432c6db92391cd639b47338f6520ca4a7c430866123123ce48b78ea309c230cc61e8c3f17824f347c593d30d1e3e14485933518463c6488191dca4733d343838c811f263f6c58293d921b64e446b287ad1ac63b342968e2b2382354c75d8ebd203632ac7648e211a9a3a9c6f683350a9a34a46938d251d3a432c6e68db721fe218400382091f8a3ce4930926324ca499c81c8e750d4a2dec8b78ea309c231dc63a8c33187a30fc5e093db203245e49bb868b127a073c6248207161619fc7c29239184e107c446890b25b631641c8918716ba1ebc1d2864b0e95461e78c8cf5230e129c0da5187a30e46148c19181254e1db419686eca54f4a9c95292a325424f7484c8f6527be4a7c9498e3923b94f7e0bd83b303ee03bc5bc533da3ba4cf29eecacb256d4f6e6948d271bd237cc9178d03264a43ac405881b21894f666a08fd69aa735846408f4d21b61c1c7168f931fb63dbc4b393109a9b3d343838f931fb632047598d4d2722436a6bcca711e9a1c1c7c98fdb190238246bc8d532342436c10093111d66259c8b7893f1edd4f5e7038e651cbe4f4c6e28c8527ab11dc96453d39b563fa29e8cd7f1b1645a26c1cd8f1b0645a29e7ce69135a34ac6e090d3209e0ba49b251139bde10cc1889112a79b41bc6da90e123a543b67ac8ed120de36d48708e69135a434c8278dc11a3643b29e5d0ff1e7640929e4ce271c614f1e3a88f12a78b1d448b953c385822a848ee8f18a7833ee48508d0d1b3d3d1e61d8bfd1e51452e7fd91792296151c1f091fb2565452e7fd91790a8e452a7cfcdcf25f937666ec869711820b6409a8197056a28e42df89290d35366e6cd822310aa3e7a806d00d002619647a34ddd9bba40329deccd91f9e313c84093bd272e30ac7928d9d187615ac5238157259e0ed484291489e671c8c7348aa125c74af47e390c2a19f384c96553a99fa23e529d5d0a1201605347dc4c2fa59623448a44cc59c564dda8fbc56120d54ece4bf82871e4e3ee29ddc77720d54efe70a8fa6a77b34346158ed3277a2e347ed8f111eb2314494e8f931fbe367c62b856b277e2e340be85d1076a4a14842898924f24eec70b8ebb1e223d64769918b189a39bc8508ddb253a314486e936b1fa2346468d8d1d19a215ac93f91eb0c3e313c63e8c75188230f461d907122fe291c0ab93b927264ecc8fb8d6d1ad63f748c991d51dee1b0c6628c2f17d2482c7be90bf1c4a331c72e93ab222933161208173198a0fbc8054cc59d6a33149058e2527523c4a9d9cec526ce388c75693b323ba38e4867931510c5433e7348d1b219e4adc5ce8eb31e3a3ee48a089cd0aea4b8a9dfc3b5210a055c8a453bd948e15ac96753a7a29223449dbce13259534161a18d04a7573acc95b53a99d6644529ddcf111eb23b4c8c58c4d2142376c94e8c5121ba4dac7e88cd10ad6187c627904727763b4c7888f59253a314486e936b1fa2187c823918b1cde428468f8d191bfa381c7058e131c2a42fc9c991dd1c724ea47628cab1fba050c9d591ef276e3ab471c852d20e24eb49d353b7a16639fc0b691d7274a14646c19380a7774eec9b58fdb1f263f446558fdd276e31346ed8c4f276647749de8e391d5a42849df8e391cd639bc68f8d191a8a39fc0b68f3323ae3f940dd848925fe446467f8b9d1ced4efe859897d0a5a) (ReplayFast.packedGroup 6 0x3fbc2c78f70a92b38647d354938d263ece7d99000a88f321c7bc8fdb031641dc837904927a609b48c68f71252a511c7f78d6511d21d447b68f131d6611ac3498f6f1f16524670d92cca91f3fcc66f8efb23124a7c7af8fe90df209b48c690a1189e31347c98fdb055639546e6945117ce3374669909303f628146c892991bc61ff4a40548da21a4512a45ce0321195206a408fa6a8ff42847f98f931fb62c4480d8e551b9a51faa44cc4f189a0aaca288be719ba334ca418d91290f378ca42cc3f27d9520e0fd9092a90338747b7547fa8fe1ddc2b08ec9253236cc3fe87c51ede2f5c6ea547f9fe63e4c7ed8b111caa3734258901b1f7e41543e285bf1b663c9c76486cb15aa3dbaa3ec5c707c64092a3dc24727c951e68498c3b28ef07ec14d5475a7a63d7aa39c5c31e4e4a647b78de5140a38748465471a2de3c1c9f2546f9d921f146d9546d940a3794846546b9c2e3f049688ec9005a36caa34cd9f1fd2519e85086f9231a09b2a09ccdf23123fa4a0954659eda45caa31cf7104d93c2605c8f08a8c33ea488b51239a1a37342588d371a62428479391232531517e23591169fab2e747ea545d9a5a23a2a2dc895191a30f40ab9148a8b3299c86c54479a6a34c4a235457971a369c66f929f22064772a2ad12d1cae43faa29d0c91caa367aa28ccdf219640daa27d18d289b367c850544b8ea245927b1cd331a623ecc8904f1d9e3a31dc7b14d6fa7e2463c7ed933f1f263fa47f986f904da46348508d9f1ade35c480b5449a0a64a52a23cfd92529511629694439c564702a20cca9238150fe70c818b27e2351c6a18c83259607ac948829b1eb650f66f18c3f0896469aa1dcde3053550e69688c891fd23e2aa1bcd711ade50d680d9433a8663b32820cfe7208e50ce6558ec8a117320c845542d990a291c96754319d923b12a17d0771b4e337c628929f23ba50bc6288dcd09623de47559077025e2cb40509431285a3dc41368c85209150c69f8918f20ee41bc69b8d31286241dc7c98fdb171a50cc7c98fdb171a062c6e684b11ef241bc6998d371a6246347b88f271ece295c7cb90410b6a1fbc88b8eb321163e2c88193d2a0831514820543384da440c82454319fe6367c9fd93c11fa242847b3918d14ae09b47cb86f920923fa470a942728523acc84586931f1550be9f994011f26367c7ed90a1171a46341369103209150b66e684b120ee34dc698942d1fe63e4c7b7846b28520e9c7708f671e4e46341368c85209150b662890771b3e42848c6826d190a4122a15cd351a6235944bc54299a6634c489085b5222d509e0c590a91f462624968542582ae3c727d9cfb3257150869f8918f1fa23234a108157148e3e8c96783b5210a3c727d1c61f0d1e0ffc7d154239f263f6c44a8c8d1d85508644a8c8d02ae3c72a0fcecd1ede22d473d82472636507633090fea83350647f9541b9e8a2e346428d0d148e3fa496786f904da46348508d9f1fe65004a0cc68f07fe3b1aa0bcd0d18a241dc77d9417209209b48c690a127ee367c44a8ff31fb63e4aa0bcda7282e337c94f8f5f1e8a2254a0a86f91fd1505e8ee9103205e4fdaa0acd0d1b9a12c47bc826d252a30f49f54f459a1a3f6c7c98fe91fe61be46cf8f4504d9504e7af929ea82334d46988d65132225e277dccdd1df6334ca07d0b1183e308c6129334a81b004c9c7540b987a313c62688951ec609bc14d94099bc64fb2a03d29f1fd23d7aa02c78925b5448e8918f66a8073f5c7ab54019a8e4de29ffcf9724c234cc6988cd32082445c1cb8e36a7fb34346d38cdf1fe64fcc9fe8c511d5634c469b8f671a1a369c66f8d9f2142463413686f91fd23d7c94f918923ba2f4c0508f2322463bec6268cdd21624fc48c78fd1208e187c44a93f6a7fb4fec0978c5123ba367c94f90a11ebe463483c8fe8a7f742cc9fccc511b3d448e73f9122a7ef321c0ab8f1ca7d7321c0ab90b4a24712147c6814924ee3f2c2ce8e6f19ba399c8918375149e4364385930d1a4e4faa891ce67224640446c093f58e1643629f9d3f11a8e4a447fb53f198a243729f7cd371a623a0c89f53ed8cb2469a9f5d22f264737bc991500fa62a30348ab518fa31e351c80753e9a2c24f9e93c8988a7cb0ba495b53e39ad2023c95651239a6e34cc8914d0f8cf627248b54d119a22343c8e953e19a823d5a949cde522854f7e6d98706a54343243834d53978201dc8049228a1c31f1434791c0a69f44248188e7f109e3e749a793cc9b6b3e2c6da90e1253a36747698f24a063442496d8e7f20923e747bf52a7800e19847fc93cd1f164f4c73392daa30f2f040838e9d1b6e461c6db839d0d8629c47a093cd1ef6419443a8f9d1efe1be47f492a71f15461e8b7888d25d6461c9ed8860a30f3b447888fcf231a41948448eab10ea3c9c7da8f87056e443a975ce6b15964f7421a8f412426487400392eaa3034a8c5e08f4d0e0e3e4c9ec90db19023f6c1008d4d1c524c444b38f6f203632ac764893f1fae2dec35287ad1d6648e46e68db71d46094c27e916f1f0a0e743618a711e723d049e68f7b1eb2419478888751f9e3e748c68f7f1f6a1be45338fe923463e2c22e92a59cd64ada951cc3f1e9a1c1c9ec90db19023e4c7ed82011a9a38a4988901b19563b247eb8b7b12ce3dbc35287ad1d6648e46958e9d1b9a4a8c75687c51f0a))) (q (q (ReplayFast.packedGroup 6 0x3e4c7ed945117ce337469b8d3119a644cc7b38eaf273e46bc6c880c7298953ee7f98f931fb62e34a7d8ebd29c250b49e954fb9fe639546e684b11ef23fa437c826d29a24a52891d123203553e67ba9116a9ef3fe489e8e4d1ca153d67f98e551b9a12c47bc8fe90df209b494a8e3929d5448e27386032865516669e8ad322914ffe9ff86e128b1523e61e82e51d8552267468ff31fd21be4136918d1caa37342588f791f263f6c5c6910327a652247b88b8729ce3aaca4754e7a7fe539aa44cff31caa37342588f931fb65224755893d08be13947938f6f1c7a048489154d79b6614b48e054c99c72400c42793151a563fe42e98427242e003479c8d071fda45a4815917307ca1d4469d4cc39fb63ab41a881211d9a3c9c6549442a98b2a548d654f39fb631f462093151d5a0d440908ecd28863c9aa69cff32802530ca6994f128a22f9c77d91df1c7253aca288c4f189a3af47f98fe90df209b48c690a11caa37342588f791f263f6c0838be719ba334ca798c851fe63e4c7ed8b8d2196406c523946b1a7a3dbc7038e0b1c260e846e294c51ec953ce9e99003001a3ce4a79918d1fe639546e684b1111a330c06a8fee998746347f98e551b9a12c44468fef1ef22e1c7b88ea321423e4c7ed810719863aac1f282872532532c7934cc39d7a400c6028dcf1ff2213c732918d1fe639546e684b1111a3fbc7bc8b871ee23a8ca288c4f189a38e47c98fdb020e406c5f38cdd19a644bc7458cc31d9236cc8d28ca9197653240908f27273e2c14a6b8d90a9e73fb4755897f07ca0a1c7b892991e4e2c149cf94df1b22094c2f28fef207e1d44759916ea9e330f47f98f931fb62254a6754ef990e3a8c44690b512da3fbaa76cb0529bd53ae67f892b282253a692f92faa9bf3e4c7ed81071caa3734258945117ce3374669939f221e17946c84feda0063fe42e98c051b9e003493292631cca51446838c4f189a38e48c690a11caa37342588f931fb62f9c66e8cd31fda44bc898835102423a2c86c939f063e183c8158a6704ea36446928fef19ea4a641c887090fca3a3c8d654cb856e2c1488754d7952a443a661ccc1198646ba8d2cea31d7a42847f98e551b9a12c47c98db3063e183c6548cbb2992048423c8f27234a15d40e78f6f28f3293c94c54c99dc23e4c7ed854d1caa37342588d371a624c547b38c411b2a3c9aa69ccdf253e462477d8c3d1f263f6c44a94cea9873fcc7c98fdb171a225466f8f5f253e462477d94c329a650b4643815729924fdca3c8ea328ae535aa64ccdf1ebe4a7c8c48efb1fe6530ca698f931fb62e346d3942d23ba337c7af929f23123bec6438c4f189a3fcc72a8dcd09623de47c98fdb0316225483b906f28ae534494a94c904da41248018e65001a301477492611f2e420c9258dcf29963e2c84c8f6f299e386c61d94df2595539e00686e129c244aca72d2c506a2538e30790d8a9c3139c30190d8a9bf07ac14d5457955e2cbc86c54c39ebe337c94f91891df63fcc7c98fdb112a3af4a618e8d28ae534c9fb8c8702ae3a8ca6b9478a987337c7af929f23123beca618da723ba537c4c894c0a9bf337c7af929f23123bec0ab8c871d7a313c6268ff31caa37342588f791f263f6c0c5889520ee41bc94a826d0df2537c7f98f931fb62e3480d906f1eb2291ca358d3d1ede381c7058e13298d537e82490031cca00346028ee924c23e5c841924b1b9e5324a658f8b229230ec14d81eb25d24264965871f1edd53767318e50a9af39546e684b11ef23e4c7ed818b20de3d6483b94d1252a09b437c904929ae536e72892c51cc63cc4a6cd0e71f15535e8388eab1d1a3de40068ff927fe174c94b912b127a53560908f26a9a73e4c7ed8895187a533aa68c92b19fe3594a08830b11d244f47b68e5720a63e3c86c54cf990e53360ab9148a8b344c48958a6706a24362a2fc97f26b142666998d3119a60e849ac945f2131532e7328e391a0e334ca6594c920e2055c6438e391caa37342588f791f263f6c44a8b9d284a452494b8c4106e64bfc7f783510ea25162a65d35921864d0c9a35459a8b24252a64cc871f263f6c44a8ea32849531e1d08f2f1f1653161748247256e3d0400390ff20ca39ec0a190d8a9873fcc61e8f931fb62254643815722913d8e349897f1ec553066d38cdf253e477471c8cff125644f4185942aa97f3f1c95c54bd9a1a4fe2a5dce23228152e605181b107c64102a4acc4f189a525484994b79bc651daa49c5451cc6524aa5acc4f189a0aaca4194870535524e3f79492a86f50dca3454b3989e3134a41829b1bc64efaa45cda719be3e4ca298fdb21422e348c6826d0df23fa47af910318cf4a7c8ee53f9a7f2402a637cda719be4a7c8ee8e1518a252c463792d125a6415463c858718ce04dc3ca894d200e49e43e2948b1e5952c60be92330f2a41546ea87770f8a401aa25cd331a6a02e4a254c6f9b4e337c94f91dd18de385496954af990a385496854ad99fa34d469887db21e951be82a8dd50eee51baa55d465158d51e66278c4d112a0aaca3c9148a953369c66f929f23ba31346278157148e440c4c4933924f251e2a53cd652789529686a9046a94716fc7fd54999a1a5262a50cc511a1a367aa4fd07720923144136918d214234346cf549da8a6519c7f4549b99be462494f8d0d1ebe52666289468a92f) (ReplayFast.packedGroup 6 0x48486c8ecd1e4e0c7c3078de520324b14582800d1ee241b479c8dc1100245ba9c6d4c319f650044858ff329a2534ca8595071fd21be4136918d21423e4c7ed8107055639546e684b1271a3fcca00890b1fd21be4136918d214233ec72a8dcd09623e4c7ed8b8d0556406c6428e1528d63f0469e93331ede3b2474a8dc5063e39840a1938904ea4a648c181211e4e37944ea93bea71b4f4ca81835102424364793831f0c1e3794962800d1ff23ce42e9916f22623acc13a938d253211ac4ea9480a98b515ca625513955e2cbca19550f9ba23702a7dcd2b22e5531667d8ff31caa37342588f791f263f6c1558da720ee41bc66f890b29a24a54838826d0df23fa47af929f189a313ca628cdf1b4e3d7c94f8ff31f263f6c5c6910329f64772a62d4c520924774a878eab292a3e2ca49947329063dbc14d8e1d1bc63e9aa87c90b19f63fcc7c98fdb055639546e684b12a06048479395111bca3dbc70e835f1f4d54466998d3128e6399c235946121e530e6755918d1fe639546e684b11ef23e4c7ed8335171a406c64294af1c2a51ac7e08f6f1d9221d42e18db31e4e3dc465d8de529df2c1480c51839dde44ac72b829f1ef64042a85d4012986242c7f995071fd21be4136918d19f639546e684b11ef23e4c7ed81071b4e337ca698fef2a163fcc7f486f904da463472a8dcd096233eca00890b29a63fbc8508f791f263f6c0838d471a864f5c7b8825323063aac1d083e5050e3dbc94c8f27056e2c14a7751839fe63fa437c826d231a39546e684b119f6500448594d31fde3de49eb8f7104a638e47c98fdb066a15340838eef1d5a0d440908cc321b23b347938cb7063e32a45829183268a138461c8c77187e0a6c5b08a952a223fcc7f486f904da46348508f931fb60cd44888b8d203639546e6946b1ede543c6fd8e0b1ff637140e7880b02864a6413a9388aa1f34f49998e9503a6371485e81431d5e4e22a88d3d3200600347fc8f390ba645bc8988eb304ea4e32a85d1dd253e542c9e995111d563b741a8812121b23c9c18f860f258a00348368f391b8245bc4008eb32a1d54468c68ff31caa37342588cfb1216534c7f780d5189e31348508f931fb6041c865950306a2048486c831f0c1e4b140068ff91e72174c8b791311d6609d49cf9299271a0a6ca4987e5088a4e747b2550f9ee2094ca86cb051f753b764858cfb1a0e53dc76e8be5073a45a42bc8d3b063e183c8b792c51d660034427906d262a370471e88012719542e7f98f931fb62e34865901b190a291ca358d3d1ede381c7058e131b8a3d9412393e51e823bdc1ce80172a1345bca5bc35d22b543466c39130aa030f4c8775507aa0e3a34a0094c31216313c6268cfb1fe63e4c7ed8b8d055641dc83791032a0209b482490d11d5652547c5949328e63dbc70e9093296e3e9a868cd071d1a242c6278c4d19f639bc66e8cd31a86540c1a88d150242436418f860f258a00344278c051ff241b479c92612496442c2e98dc122b645cc898943d1c661a2469382751b0e51cc73192f9228a4c64a825507a802530c4858cdf1ebe4a7c67d8ff31caa37342588f791b4e53048ee94fb27ae5314136918d1ee23fcc72a8dcd096233eca00890b29a63fbc8508f931fb6041c6a38d4304a6541c75583a107ca0a1c7b792991e4e0adc582948921a1541e7f98e551b9a12c467d94011216534c7f7825301aa428471c8c4f189a3e4c7ed854d020e351c6a18eef1d5a0d440908cc321b23b347938ca9160a138461f829b152a541c2ba94eeaa0f32d475b94011fe63e4c7b78db11cda0b3c9008b0512163e4c7ed854d1caa373483793451f422a54a838ee51ed2370489789ad1d164e747c555078ba60e748988eaf04ea541c0e79298aa0f3af47c98fdb020e244486890bd1d663ad48b75505a2263962a81cedd225551ce6698e671ca243cc00692491dee41b46e0915b1c661a2412392b6aa03313c6268cfb28023fcc72a8dcd09623de47c98fdb0556463485095011ee250f4826947319f6337c6698e9d0c0a040487754739d56128ca39543d9fe63e4c7ed818b20de351c6a187ef1f16386464192cb03d63f5c14d943d1ead540672a8dcd09623e4c7ed94b51d5624f4a7fcf2729fb38f40908eeea98b33ec9eb8e3912163fcc7c98fdb031641bc7ac90771a8e350c37c90491cca400c006884f180a41b479c926d262a442c7bd8dc122b60d444d6857306ba1a2486c8f8b22de439c80a8f811e5e050c87d8e4720214f5e485897f29e30f4c82654efa1a252264b39402a9a7512c05c81c51dca456aa7dce3919f63a247f98f931fb62e3480d906f190a291ca358d3d1ede384c1d08f8b1ba7374c3449060a9875004a6194fb2802534ca2b94c3291230f47468ff31fd21be4136918d1caa37342588f791f263f6c1558895190e53bca478f7129e205047f793ff1d56170c2518f6f1e4e38746f28fa6a9e3321c7f98f931fb6225476154d3a9a65004a288be729e253ac77d8e3923bd534ea6994012986515ca788ff31f2639546e684b11fd21be4136918d19863f6c5c6945117ce3bec8ef93d7285a4f4ca648ea320063fe42e98c051b9e213c7708e39231a3fcc72a8dcd09623de45c3888d1ee23fbc6278c4d231a428472a8dcd0962531475583e5050e4a64a768f26a98b44bc74580d5189e313472a8dcd0962)) (q (ReplayFast.packedGroup 6 0x3734a888eab1f863efc7648eaf0ac20d3c18f860f1ffa293c0c4929922de1ba48055511aa223fcca6195372a4a395473390f31f96373c7288427109e33ec7c98fdb1622062c6e684b120364284a8f953b28f15446a6195252a6e399c728884f23a2003479c906d21e63f2c6e78cfb1d62548ca888cdf1b4e3fcc7f48f5f253e530c7c98fdb1622062c72a8dcd096241bc7ac86e90a8a3ee4a9c8c4f29863fcc7c98fdb16220cd42a690c90d162c147df934520be15841a7953caa7342cc810834f1f7e2cb41fd9538aa23456ca88835d1c7245cca9f9314aa8f3dbca8d8ecd1ac6551caa15501a9862b5467d8ff31f263f6c5888da719be334c8c68fb904da1be47f48f5f253e4eec75580a12a01551e756954129ee4c2c42795459c9e3942aa1d4c31fe63e4c80d8fdb2a3636cc7648ad516221ddc6c9505b8fb63b8c82d9526aa833ab43e293151d9a395c6b1931aaa7f358c69f553d9f424acc93ed27d0b9151e67e18fbf1d923abc2b0831f0c1e51e47fe553ba142337c7f48f5f253e12c48378f591b4e3aaca918f27159e04bca9cd29923ba38e49ac89ad225e3e2ca97c05121ce3cbaa98c68b2a463c9aa1ed0d51e4d547e75685bf28ff4c54a99ce3d1e4d54de79e9077209209b48c6952519f63fcca618e551b9a12c4a9b8ea30d4654caa9bccdf1b4e3fcc83b8f3d27a63d7c94f904904da549467d94c31caa37342588f791f263f6c588901b19a654dc79e9077209209b48c6952519f63fcca618e551b9a12c47c9947f1d5a1f142df8ecd1e4e358c73d8e3d2a3d51fe66f8da71fe641dc79e93d31ebe313c626929f209209b48c6952519f6530c72a8dcd09623de47c98fdb1622406c669947f287a3fcca61831f1e7a41dc824826d231a428466f93d31ebe4a7c6d5952519f639546e684b11ef23e4c7ed8b11031641bc7ac8cd32a62463485094c31fe639546e684b11ef23e4c7ed8b111b4e1ba42a28fef1ee20d3c7df8b2d0d160fec8ee8f27253239b4a918e7f149e54bc0a45531a9a63fbc1a78fbf2a623c9c71e952314ae16748368f3924c23da46e0916f08d6091c7b88f8b1c660fec8738e6d225e4a640288f2ea87b43647648fc3287a369c596868b23ba3c9c71c9523013a51f2a1ecf710a8a43bca1e83d323b954de7b7951b1b663b2456a946eaa6b38f4593947d2a4554cea698feea8df51bc75580a10f0e47747b883d30a8a43baa8fcf8f25fd51f689e859ca8ff463485094c31fe639546e684b11ef23e4c7ed8b111b4e3aaca3f8fbf1ee21584a5a929900ce4772a98ccfb1b4e337c669868b025e3dc4a80d50123b954be93b90109e7b530c7f98f9320363f6c64294191e7a54bc09d8dfd1d9236cc3e29440aa4b3eaca8e94c31fe63e4c7ed8b112036549475595312a4a3aac7f98f5f28364f4c7f486f904da530c72a8dcd09623de47c98fdb1622406c7338e51001a3fe479c947d2a4a3aac7f98f5f1fd21be4136918d2142530c72a8dcd09623de47c98fdb16221f14a8f86cb15623dc494c84fd0ac23efaa3ecdb31d9a3b246b18e7b26163ab47e18ea309fa51f47b855319ede546c6d98ec915aa54c44da93baaa633aac7f994c31f263f6c588946f203554bea618ff31f263f6c5c68c8528324b42a96cee925fd54ae4b690b4aa5333fc6b28d331a6a34c41f7916512f22404a93c4d921b150568c68f79030a0fbc7b88fef0d160d3c7df4f3da9863fcc7c98fdb171a506496755259fe63d7ca0d93d31fd21be4136918d29863e4c7ed88952a4a3fcc7af941b27a63fa437c826d231a530c72a8dcd09623de47c98fdb1622406c7338e51109e30147708f7b2a463c9ca8f85bf1b663b347648e7b21fe11ac7b884fd0d163f0aa92cf6f2a4a3fcc7c98fdb1ebe506c9e98fe90df209b48c688951d463cf477d8c3d190e3b0aa92d5251df62b24a0a5525a9863fcc7c9901b1fb6546c6d98ec915aa3b346b18b111caa3734258945117ce3cf44da86a327763fbc050875123be45cc81490029e7b530c7f98f9320363f6ca8d8db31d922b545888e551b9a12c4a288be71a6e34c43bb946f1b26028451c8ead23be3c9c8018f3d1ecd546e3e28ca917ae546aa8fcff31ebe506c9e98e671ca2213c8e8800d1e72530c7588f931fb6062c865945117ce32cc3e28ca921b20c7ca8f8efb1a7e549475191d11fe63d7c7f486f904da4634a618eb11caa37342588f931fb615346a38d431e4e34fca9394511df6530c5f38c41262a38e48ef812f1fe63e4c7ed8c4f189a0aaca288be719ba334c61f8d9103f6424aa93c4e118123f5c7ab5525a05645bc6958eb3048e4c547b28e392116477aa91cd371a6238f473f9138aa430d3c85e551fa9863fcc7c98fdb112a30f46438ac91d85506ea618eb11fe64324a0d551da9863fcc7c98fdb112a337c94f91891df630f456493eaaa2b545480d551b9c464702a8ccf5f18cd545e642946aaa2b0d841659432aa27544c80d5481a1aa3dba9c4ca9505353b760238e83261530e61368f61253d4e368c6950ba0f23fa2a6cd4d91e5d530e62b94c2aa0f2a0c6b18e7b1f1d53161ce81c51fe639543a88f03212a299c8cf541f9d9a358ca0f54c3a9865004a62940128ae3fcca838fe90df209b48c694c319f6500472a8dcd09623de47c98fdb066a041c48594d12a16534c9c68eab18724f4c76e8ead06a2) (ReplayFast.packedGroup 6 0xf4c4d693c11f16322470992cd2a2f3f5c3d68d96a91733ec68695251d96367c850918d04da1be4a1b8fdb171a406c737906f1eb2522c6429517148e38e47b78d3d1cda382c7098f2f1f160ba471f89ad20c2419c834890b10c60fe477091d1262a475486a953ea88f54947ed889529363bec6469424a98724ac67f8eeeaa4b3fcc7c9952528de530aa8ece4b1a5951be80d81b1014650caa80ce4d26293cf616e907aaa73406c3c4870b28654fd63c493f4aa6b3aac67f87870d1654d47b755418362028c86c54c39fe639546e684b11ef2530caa0826d252a54e467d8e6f2a4a3e4c7ed8b8d0316406c83794ad2a9e35943ed830b11d23dbc77a8f6d2a2e0d741fc93d31e2648b47598e3f1f16320ca4854c3aa7233eca9294c31fe639546e684b11f26406c7ed8f3d1d4626d427e86a32a9e3dbca8d8db31d925404a698fee9e7b54e467d95251d7a530c7f98e551b9a12c47bc8f931fb62c4480d8da719be334caa08f3d04da4f4caa78f5f1ede4a7ca375539aa723a8c7f98e551b9a12c47bc951d2a8209b494a8cff231a5494a618f931fb62e3480d8cdf1a6634d46988d652a9e29bc7b787c12a2e3bb49e98f5f253e462477d89cd168e511c7f784d90ea243646c09166aa7341e4a9c551daa3a3d7ca0d93d2aa9f22d449f90d8a8f3204c8ad551192523b2282dc00d24be33f482d4c3985d24182a09ce831e4d5526582938eaa6b54d47935525aa4a5524a328cdf1fe639546e684b11ef2549494a826d0df23fa47af929f298655247c994131ede550461c9071203631b4a888ea31fb62c441558da720de33eca3c94d31fde163c320929720d6524c7568f8b29ee52541ce91dd22e638e41e9835d201d504ea92954928ca5494aa4951129863fcc72a8dcd09623de494a826d2a82399c728800d20da3ce484190711d463de4a258fef0b1e4a5c23594b7a04a45bc69594b6aa935494aa48ff3298654447c994131ede3a8caa78cff2a99553e7c9901b18da3a8c72a8dcd09623de466f8d331a6a4a54838826d0df23fa47af929f23123bec5a38fef0ea251e48b9839d04fe3fe477692c50ae64592aa6cd351a623594537830b11d23fe47b692c5127645caa3ccfdb190234ac6b190d91d9a183c71192c52382213c756897d28fd504ea9295492a22530c7f98e551b9a12c47338e51001a3ce4a098ea31caa37342588f7919be4a54838826d0df23fa47af929f23123bec4e68b47252e3fbc235954aa8273a8c6b29173204a1d44235949704da1be4a098efb139a2d1ca3c54979ef2525c8c6554b8ea245baaa4d5111d465494a618ff31caa37342588f791f263f6c5c6901b20ee337c69a8d312a923dbca8b904927a609b47af918d252a4a7c8c48efb168e3fbc6b2875122e61b0c7798cff14dd5526a888ea32a4a3fcc72a8dcd09623de4aa0826d252a54f667f8d351a62359453788e91eda45cc18f90d91cf613647c74c399ef2369c66f9295187254f2a98d06d22ad51e67f78fb8aa7b0284a9e91dd07d63ba4801553b9b9e4d62a9ccff31f263f6c44a8cdf27a63d7c94f918927ee3beaa88d5252a223fcc72a8dcd09623de4a32929504da550466f86f91fd23d7c94f907129863e4c7ed8b11203633eca9c8ff31caa37342588f792a4a5444a32929504da1be467d954120e24284a618f931fb62c440c5901b1cce43cc7288dcf1f96213c213953b28f23ab4aa393151d9a38f4a9855399ede54e46d38eab01421e1c8ee929707a615148265539aa723ab4a7b81c518da41541a78fe31fdd550e6b18eccaa7b41c47bc80a10f0e28e48ee92971e4e39941e9901ca82b369c596868b287a47727f1c6e9289531b65eb8ad5210d54c64be8f26a8cb35943ed94ad1dea23a41ae9464aa235494a888ff31f2634d469895311aca33fc63695252a2254c467f8d651a6a34c47338e51001a497c79c827d14de3ab426c8b2721b20c7c8b682471fe63e4c7ed889520de337c7f194c31fe63e4c7ed8b111caa3734258918d282a3c9a7f1c26d0df23fa47af8f8b253e320c8c494251df531b67b78c6d1d5a53dc185827c98db530c7f98f931fb62c4444a8e551b9a12c480d8cdf2a723aac4dc87871472364c6368f791a6e34d48c68f711e4e06145938fe298db09b437c8fe91ebe4a7c8c48c6d1e3a3beaa9ccfc31baa3b245eb8db2aa6354947f98e551b9a12c47bc8f931fb6225466f929504da1be47f48f5f253e46249fb8efaaa233fcc7c98fdb112a337c83c93d31ebe4a7c8c48efb190e509283cd4c31fe63e4c7ed8b8d283250b2aa0d4c31fe63e4c7ed8b8d20ee4124a0c942caa8f358ca9bce7b263554967f994c32a4a39546e684b11f26406c7ed8cfb2a6e551c75189b509fa1a8caa08cfb1cce3944006906d1e72456ca69835d1fde45bc2358fb8aa833dbca8d8db31d925404a698feeaa8f54dca928cfb1fe6530c7c98fdb2a8e54dca928cfb1cce3944006925f20b63fcc7c994c32a4a33eca9b8e671ca2213caa090791fe6530ca9295371cce39440068f3920da39548798fcb109e33ec6e684b11ef23e4c7ed8b11231a547ca88918d29863fcc72a8dcd09623de47c98fdb16221ba42a28fef1ee20d3c7df8eab2a615446a69915b1fde0d741a7916f1f7e11ac75595311ee141e683c8ff329865494a9b8e671ca2003479c84271f263f6c588901b1caa))))) (q (q (q (ReplayFast.packedGroup 6 0x519477d942d076a42149fb52d3869e4152a45d42d076a4214a92949b27ee3bea648cb8d2859508644a95251a1a51341ff868f0af64d4ca9e83ef27f225b478e5557990a51aca928d0d289a55647ed94652aad51aea2b93f31f2653c47ed901b171a51aaaaccf9329a24fcaaabc8952a4a526c77d8c85284951368388c5128995576aae95572a4a526c5648efb1a1a1a8caac93f8aaaf5574aab9525293e3244a10555999f63a8ca6954f19f26553c7b74c9199f64fc48c78fd11d7a54946d38cdf19223af45c6942c9923187c99f8f451ebe553c94f9047285a48cca5887951d5602843c391dd2ab63244a785421a8425576aab9525293e3af468695252aba5564a459457046e1a0c9f98f931fb6406caa79551171a3dbc9fd8e171c4e4b4c8e08587210d5566aac8f9328ae4fcaaaecebd2a4a526c686955d28463beca2b93f31f263f6c80d954f2aa22e347b793fb28d6385c7138c7925a6161ca6b8ec8aabb5494a4d948b28463beaa45d45727e6522c7c95423987a515ca1193f2a69b26b49a6535b84862764803545b92fe4472a0bc98924f24232aabcd0d2a4a555c7c9941719fe516c9f994210fb64d6c35194d327f14d6e9f8918f2aae505ca2d8f9327e650847e89525293e4d6c3ed8cff1a1a549471c94e91d5a136459393fb2aba187c7d18ec5195238ac79687951b260d3c971535ba6b64cfc7a28fa31ebe50bc637535baa4a4fcc9ad94c729323d7aaa8ce3d164e53a2a63cb110fb633fc6869525285e531c7df535b9a1a549475685bf29d238f49fd542f9b4e337c94f91dd1a1a5494a17812f164e4feaaaecb111a1a549471c94e9164e4fec26c90d91d5a1f6c6b28cff29a60c7c9fc9173069e0e747df8ee50d163d241e9955aa9d333fca748ee2a8435494a4d949f1df62b24a10545ba9a2505e9f8918f2aae3e4c7e88d0d2a4a527c6d38cdf282e33eca2d8ea329a64fe4351825327e6556c9eb955d0c3e4cfc7a28f5f253e4d6c8ee89891c2a49e4aa8904728ee511aa2dd41719f64fc48c795571f263f446869525293e369c66f945b2aa633ec9f8918f1fa23434a928e3928da187c99f8fa3285a52c491987951922534c9fc834f1b263ab43e285bf227a3b149fd859d27dd554eaa99525171a4d6ca4c8f5eaaa74cfc7a28fa31ebe554c637929f26b63ab48ee9233165a1e549e08d930a8a531aa2dcd0d2a4a4fc48c78da719be4fcc485945b0c3e4cfc7a28f5f253e52cc686952527e2463ca2d933f1b3e42848c6826d0df23d1430f8cfb1216534c9fc8e3927ae30e49e083b5250a4a1c944955f189e313467d8c851a1a549483783a128363ab41a881211d8a4fec6548b0509c230fc14d8dd329523e2aaafd4771dde3aac14383e527f63c8c58282b7221d52ce9ad91dd1312385493c9551208e51dca59944727815576a928b8d26b652647af555b98a24f02a63c34f25c7534c9fc4c919c7233ec68695250dd215149fc93c1069e1e1c3458d93208e4fec756947d21a951b667d8d0d2a4a51b4488854d1a1a54943e884b11ef21ba42a293f919224b8aa36d4d327f24b8c37c826d231a528485052e3971a38e4642906f1eb23fa452380d5069e34f48d78e071c16384c7458f2f1f160ba44d692e2a88f511c75584a30c0a4feca368f22a88f33ec686952529fa3bbc9fd8de906be4efaa59c4e5296555464858cfb1a1a54946998d312aa253f49fd9447278211ac88b853701da3b947b69508a88f24f4a5954779d5a0d4476293ff99524d9aa54c1eb276d374e71c8cfb1d12374aa2dd525171a516c488854d2a4a343467d890b29a64fe43e884b11ef24f5c64894a8a8b74d6ca4c8f5ea6b7369c66f929f22064772648c6f904da46347b890a11b3e32446298c55192a4d6c6de8659053552a65c68fe9187333ec642906f1eb2291c69e8e0b1c263cbc61c8f8aa82f4fc48c795571f263f44a92949b1a1a527c77d8c3d282e3a8c56482e502824fcc9fc875129525494a4d945b1df552a630f933f1e8a4f047af94a9148e321483c90471c2e34f41da9085299d52a6a548eab27fd505ea92949b1df630f49f8918f2aae3e4c7e8949f282e51dc6428d0d2a4a4fc48c7906f1eb2511c30f933f1e8a367c850918d148e4fac13688810df248cc69e8e071c2e382c70994c7208d51dea1093f2a0f334cc69883a108d653e48b74f63973a3d8aa23cc851c3e54946998d35112a2e3485a8e8715a6257c4b68d3d27f237e44468751236a459464094aaaaaf5494a4f95572a4a3f6c5c6949f288e3354a165447a88e41e4a3b93f2aab354947ed949b28b63beaaabcea31a1a54947658d9f2142463413686f919be369ca1b8f5f253e3f6c5c6949b20de3d648818c85148e477469e8e0b1c263cbc7c582e928b63becaaaccfb20c1554e7588d0d2a4a527ca178c6e99ab406c1ff868f19a9554675594b2a83738e41d08eeea8ef3434a928ecb1b3e42848c6826d0df2337c6d394371ebe4a7c7ed8b8d20de3d648818c85148e477469e8e071c2e382c7098f6f1e5e3e2c1d082e9135a4d647e39066a0f333ec7ed8ecb2a4a50dca4594d10fb6359483c8cfb19be369c7af8c4f189a4a7c0c582ab1a1a54941ce86c31dca3bcc7a48ee3164e4feca9f91dd1c2a3794878947722c141e68b9831f21b21364771830b11d244f472b8f8eaa7f4fc48378d471a86) (q (ReplayFast.packedGroup 6 0x3e2aa17d55d2a823434837942f28d63e2c731942aaacb06143499024a9f753ec61e889521965494ab294d721962254aae8dd919fe3434a92870507de4fe4a928f5f18a6432c44a8c3d2aba3b0c78e8c8b186a29847b2829b1cc619647289563234d3766a158e631eca322ca4754d7a9ae50aaa7dcd0d112a54948378cdf253e5264a1794fb1f15535e0c2955aaacb55747318f6519163b0aa15cd652aba33fc728902b001a436492f84d92855558e4278de926295586aae95412a4a526c77d8c3d27e2463c7e89561112a20244408bbf247e421430f933f1ade48c48f280b51df63434a928d9f2142463413686f92ac6003479c884f190e30f4a7193f1231e3f44ab281571a1a54946cf8c3d29c63ac49f8918f1fa234dc698884f180a3b847bd94d700fe05c49fc834f1bb20d3c0ab87c51f7e438c7558bd725c5376676290071bb2551c7b18ead1b4937668238ad521c641546ec8ead2915535e006926b109e313c9008d0d29c63ac49f8918f1fa25494aad8f0b1d423e84a238ec5200e1ddca6b90472a8e3ab404e952926895596ab28d0d27e2463c7e895251ba63b14803877729ae411caa38ead013a52a47e15565aab65244812916f1ac60c7c86c5563aaba536c8375561990e3b0aa48d06f1d661a4c2358f8b2922411aa54c68b27f5374e3e28ca909c2080490552e39ec6411aa94cb0527f5535e3c38ad520a9511e3e28ca90589536ea6d8f5898a7343462954e3a9c64fcc7c98fdb288e535caae946f2a51538ea23955d29c2538aa23d52529363beca6b944d187a511caae8bab25c5511e9f98f93288e533aaafc60323b5554e2738c398c06405aa6bd52529363bec64394d718725574a7094e2a9af4fcc7c98fdb112a509261cd52529363beca268c3d187255745d5952529364fc48c78fd129ae187c99f8d6f2aa530e69f98f931fb622549f554b3a05240927aac1eb25d1426698a83a6aa535494a4d8efb1d4633fca058c3d112a533aa05d54d2ab953eeaae8e6319fe2254a928d351a623594a358e51001a497c79c8a6f204a53ecaae88952a4a369ca0591dd1e3a400c74385ab001a4fe492f90832a5153ee349955aa85f322ca12546baa4a0fbca355477aa5a400aa35d3f90b563c72a71d55d282333fc49594f706165042971d3f1231e3f44a92949b1df65134172955b1d46321caae93f1231e369c66f92e3112a3a8ca92944d29363bec0a08d0d27f25494643944d187a538c7439148a5c7187c99f8d6f1ebe4b8c94f888100ea3434918927928d5511e44a8fda9ec7557473395251a1a367c850918d04da1be48378f5920ca43fc73d90d90286293c7978f2312a2086c04c91b2aaa73beca92944d187a4fac03a9279110248c46868cdf1ebe4a7c643955d1b4e554c7b195532a4a513461e93eb00ea49ec93c8bbf23ca421440481571a1a55746d38e9d298e511ca3b91dd1c72400ca17800d109e4fe479c94fb26293d8eaad946ba8d655748378d331a623994801897f1ec600346028f8b24c23e5c6e78c71222e4264a368f54a8d7539c8ee8eab0c0a51aaa36ce1b208d53ee3a894faa8ef549469b8d31299651dc9fd5553aa4a513461e93eb00ea49ec93c8bbf23ca421440481571a1a369c69b8d31111a2e1c9fc955b298e50bc8ee94cb27f6511ca3bcf671d560b34a35d46b2125511eaae8d471a86295c2ce8f3924da3fe4a7b8e51258a34ac7318e6712763e048b654cb989e31345828de5127a47b4a41829aa85f3434a928e39285e3aac14383e527f6532c791542faaba39948018c051b9e44bc7458ff90ba6213c7709203189e3134a928d371a6250bc7b3913327f63abc6f391b30536031c637542faaba400c6028dcf1cca44bc7458ff90ba6213c7708c4f189a549469b8d311ece44cc9fd8eaf160a46cc8f681d3285e0a6aa63cd0d289a3ab41a881211d8a4fec6548d9498df2a54904542f952a42f2971d525289a30f4a6754d7912a5494a26949b1df630f49f54df99bf237dc8da54e3aaba34cc69a875122ca07145638ff91eda4b1478194e2a8473f2c86a54439fb6510c76654218742411aa26cd0d28994b4e7839024a8f73d647038e171c16384c8238f2f28f63e2a8e3cca9238d522e7558f6699233d2485c9024a20f534c3a8944b295734aca5550cd935a4f3c8669107257954f65978aaf202d55465978aaf2861516e6998d3128b550de76594369e8b3da42ce4c5398a651a269dc5791a75421e7348f62aaaf3b248235107946e1a248b990b922b143367a08ef7073a005c866910722e55576a92949f2aba555aa35ca051e45555ea928d0d289a33fc642949b27e2463c69a8d311fa2555c751946b1aca421c5378ebd2a9e23a47b6942d171a0ed44c4861f267e3d14942927f208e385caa88ea320de27345a3955b27f24f1c7598693259a3e2aaa8cefb2aa23bd49fd835d1472389c7898eb3228151ae642946b2aae3a8ca928d0d289a3214aac8fdb171a291c69e8e172a7a3dba843cea32a4a513469a8d3128ca359477d8a6f168e23a49fc8f6d2789555e9f8918f1fa25494686944d19fe555c8438ebd1922187caa79047285a48cc3ca948b0fb65544a6993fb27f228e49695087aaae4fc48c78fd12a4a3434a26949b210e5494686944d28ca2e3444a955727e2463c7e89525190a526c77d9421259e2b4c78e50879f46) (ReplayFast.packedGroup 6 0x1f6c37494bd069e03549fa884f1ba616fc5828fbf026e0da42c191fb250e47a4889910e9ba74fec71e93151d5a02747df8ec5026e0da44a6928924f2374ca418c3f05354fd6aae954120de3d6496293f71d2a3cc454286531ef950ee2a2955a9b4b36948ee943b1b4e337c9f8918f1fa235bc7af929f1b4a4774a92955b165a538c67d8fdb1f26187caae954127ea00348368f3922b60d74a39916f22e6411c7598c811ac63d8c762806d0f8a388c5eb8f2ca7eb2cb47ed8f9327e2463c7e88d6f0c3e5574837956127ea398c8238f8b11aa5254a458f62a877538c67d8cdf27e2463c7e88d6f1ebe4a7c30f955d2a8250ec006906d1e7237048ad835d22de45cc759846b1902358ca6590471d8a54a40c1543ba7e2463c99f95251a1a367c850918d04da1be47e88d6f0c3e55748378f592ac24fd472d90471e5e0284a1d8ad924624fdaa94c7c51c462f5c8f7548ba50e1caa6d2ceb12aba399471c94e319f64fc48c78fd11a8e350caa09561001a213c82d906d1f8a3ce49368ee123a24c546e0915b285e0f4c8d7c35d22e645bc6b191aea7eb557473393f51ca13d8e9f88d471a8636b49488f5aa227417c15b92b2a2ef399467d857305ba4d948ab5319a50a470aa97cb411ef940569f8918f1fa2535c6b78fdb1f264cfc30f93f3202a242ca715015a9f655747c993f329c2538c67d906f200600348368dc1135a3e2ca718cfb2aba5384801800d20da456c71c884f262a0d7464195251b820f4caad8f39202a45bc4df806d07d23acc8fd923123d254ba971c3511a7553ee6d38cdf27e2463c7e88d6f1ebe4a7c8ee955d1fb63e4c9f994e129c633ec686861f2a4a41bca7d800d20da3ce46e0915b06ba45bc75995632926532c400846b1f1648c4a7e904715b24fec1af9494aac753ec0068f392aba538467d906d22b60d748b98d6321b2349c2b986891b823fe42e98c0524a24984213884f1a5e33746698d4328e638cc731956325c63454090803d263245dc7fe8e59017a444aab1d0d92216492caae94e11a5e33746698d43225653f48988d15263209d46c38e5925f2558a971d169262a438e13a8e3d22ed558e8a29112aa5f4b346fd8dfd1a1a4fc48c78fd11d5a0d440908ec527f62c149bb54b59bc647b2a74cc831b331eb46cc4dd99a6a34c426c8d6b12f13cf672d8f3ca9af535ca718dd92a4a5262a93d52729d150ee8498e0f084a50ec7d34dd9aaba550467d8eb1031654946d38cdf1a8e350c7af929f294242848c6826d0df24fdc006884f20b641b479c926d1dc247446ec955d03163d7c66f929f2a4a5284850918d04da1be49fb8c051b9e00347e2906d109e314467d8d0d162241bc7ac8da70dd21514a5e955b069e52d48ee8e391cca50bc98a8f8b1d5a3efc75583fb225e54bc7914dd9a2b637041ae917322de358c75994cb2ab652d48ee8e391cca433498a91af9f02435469f54b5965a52d269dd12b1a7645a2912d159217245baa6bd4d71ebe3434912826d0df23fa280ac90b29f6003479c955d29c233ec836915b06ba45cc6b190d922de3acc7fc85d324da3f1468695251a8e350ca1793d7202a556ca7e913127f609d45828f23039e3eea912d525231a42846288d9ea9f75574a70890b19f64b14728860f0ae6393c86c915b1ac60d448369308a9af549466f929f294242848c6826d0df25574aa095252932538c67d8d0d0316369c9fb800d109e30147fc905b20da3f1479c926d1b9e174ca6b8ee12a4a538c6868da70dd2151448593f92ab64fcc7c994fb244a4772a6bd15b29a637041ae93f922de3acca65955b29ae3acca718cfb2aba456c7438ee12a4a52640c58da720de351c6a194fb23ba38e4732942f235e4892a6bcf9327e6535c7598cfb2aba456c74395252932062c8378d471a8638e4732942f235d535e8ee94b51d5624f471bd4fd27f5532e6d3906f29260f4c7c5908b23b946be7c59015190644bc89892e91d163abc06391aea44b5494a4c906f29c633eca178f8b190638e498a901b189e31346868911031648946b6809d1d924fec9fe8b05299548968e88ee119f641bc71c93151a7e43547b7942b285e3e2aa65ca95271e0a6a9fec0d5114a05cc85e54fb9a1a5494a5a8eab09ca24f47b7952327f550be4d690670d12455aa15ce1b11aa4b329fbd55d2a82536c83754e3a9c64fdca92949b1df62b244e6942b2ab5558672890430362405a9fbd4e32a4a526c77d93f72a4a526ca7193f1231e3f44ab0942f2ac25494a4d8efb2aba5504a7d542f8c3e3f6c6b78f931df65574a92906f1a6634c46698d652a8250bc440923127fa556c0c294cb1f16322ca489025073a29c47fc92251f52400c71b8daea7ef54949f8918f27ee22546439424a7ef4cfc9fb94d7189e20249009013177e5494a268cff2aba37649018157189e3134643834f1b52425c1bf8173152a482c803829b1bda32947108c3b1e353766a5e954107de502aa6bd55b28575494a268cff2aba55040c2940aa8d74c5443154cb9cc61a4ca598e50a7fb48fc05a807524f649e45df91e5101248046278cff1a1a337c7af929f187a3ac4a9293fd00ea49e45df8d0d2a4a369c71e8e3927f6532c8ee53fda7fa3ab426c8b271d8a4fec6548b050d1617e48878fbf02c23e829feccdf1ebe4a7caae8da720de4c544278e512006398c8ee93fd292a))) (q (q (ReplayFast.packedGroup 6 0x3ce462a91d11dc251445f38e3929c6317c6308c4f189a3fcc7c98fdb1222265c80d8cdd19a631dc63a8c41187e4c546c894811b663b249fe81731862090262acc550ea23fba9c3cff31f26544c71c8e551b9a12c4a628751227a0d4466190d91d9a299c01690951ede3bb41d09386a4d7369c66f926b1fe639546e684b11ef2538ca288be71b4e337ca1d946328763c2c61e8c871fe63e4c7ed88951d463ca2785cff31caa37342588f791f263f6c48890cb20363a8ca718cdf1df6462494f8f5f189a313c6318fe90df239bc71c826d231a3dc40b88b8700fe50047f783551b5651bc7329003001a213c6028fc51e723b8488593f51b663b347648d632ac64ff48b6893b103e28dc95b8f6527de345c04e926f1c863fcc66f8efb23124a7c7af8fe90df209b48c690a11f263f6c0c58e551b9a12c4a288be719ba334c873939f1b8a364487d8ec10fca034494c5463a3be477477d929f1ebe24c47f4940128c61be2935d49b1df64fdc935955b190e30f478553f7a3ba4a7ca4c8f5e9e17538c4988c5f1d462e1c9f98f931fb622546e5526b990e30f475194e327e2463c498856b1e52527c44a8809177e399430f8fdb23ca3e4c9f98fd1175655844278ee11a1a38e4a6394a1262a4fec6958b052a3a3b14aa3931b208e38249058ca712ce4c7aa31cb8728c54fbe7708ff31f263f6c5888e551b9a12c480d954727de3dbc7938c6d147243a29fad1d11dc238e4659948121b24c5418f8d2b22d950ee7f98f931fb62254751945117ce50ec7f98ea31f263f6c44a8d231ebe3fa437c826d231a3a740838e551b9a12c49fa946f200600344278f3924d63b8471c8f0b1fe63e4ca379003109e3b840068f391ebe3fa437c826d231a3f6c0c588951caa373425890cb1d4630f46438dcb12da23447f7888d01765004a1e8ecd1ac645b475993f71fe63e4c7ed81071a8e350c3c38dad28054fde9748f6f048e3d92785cf0b29c6318c6278c4d18ae3fcc7c9946f2006213c7708e971fb6153472a8dcd09623a8c75889b104f64fdc7f98e551b9a12c44468fef1c723e4ca3790031ff2213c7ed8911020e3a8ca288be719ba334c6208c3f29e64c546c883510f322a546de90d9234a14e488753f7a9423c9c582951d1d9a0d446b1954726363dbc70494fb24153c2ea008f0b01763154a1e8ecd1ac645b475993f6a7eb3fcc7c98fdb1caa373425890cb1d46538ca288be719be33746a38cd31a864fd494f8f5f189a313c62f8c5d1fd24f4c37c8e1f06aa15ac642826d280246344468fef283e3d947098f451b2230fca568fd7194e3d5a9fad1891df63a8c77a543ba3be3bec61e8c871e514fde8778f27013a4fba877cb050d163eeaab1cead0b7e4fbc7934c55a80238e48e88ee11fe63e4c7ed81071caa37342588c41262a52047668d63013a45b47938eb3160a1a2c7dd5481a8023fcc7c98fdb1966546ca408d3ea9f7259ca4acca72621528669b8d3102420a1c7b3543d9fe63e4c7ed854d1caa3734258951b2a3a50f47b74d2399be4a7c8c48efb187a321c7944f45952a4e72a0fcff31caa37342588fef2142538c2b583552802321462e8c5f18c2318c6278c4d1f263f6c4888b8d203639a4a0f8e691c723fcc72a8dcd09623fbc7c995131a6e34c46698cb321b20c7c7a28ff31f263f6c488854d28a22f9c66e8cd32a3a30fc6c88a95217a0bc48d64f459e4e04841438f451ece295c2ce8ee11e72498c932913d110e33d46918d2b226645b46c7854b0e11507e6d98ecd1d920d449fe82b725320f94a0f8e1703ae4b22a8ecb051a7332a429684e09deb321c61e8ff31f263f6c44a8f289e8b34dc698828722323d147b3540b9cca33ec4d69177268641ec9b2800d1f8a50baa56cc71031646d412e92caa9c7341ca71555d994e4e42a92d3f11a8e350c773c7ad26fd535e7c9890b27e5538ea7194d71dce5494a268cfd2aba34bca56940b1aca23a492f81b11dea34e41fc951ca02b1e546ea4ee7aa4a535ca2687db29c534e60069525289a33f4aae8d351a62410c83d8573233a456c69c8ee6a9af5494a6b90150d4652f4a718cfb1d46534a80ad4e319f6535c751955d202a5494a5094991ebd5286a7194d71d46549466f929f294242848c6826d0df25254a928ea304a652f4a718cfb29a540567ed8f9327e6538480a8ef929f551a66868c5528d1405675195252ab6094ca5e90152ac55256a92955b2932062c1558cfb2aba369c8378cdf1a6634c4669954129263e2c77c91dd292a3aac87793f7001a3e5c88b8eb329953be680183d31df136968368dc0a02b5574a708cfb200600348369382a9af4fc48c78fd11b4e337ca6b8d6f1ebe4a7c6268c4f202a369480a94e327e2463c7e894d71ade3d7c66f8da7253e4cfc30f952528764054a6b955d1cca38e475894e319f634349f8918f1fa235bc99f861f2a4a41bc3ed86e90a8a5584a5e955b001a213c602834f01aa41b47e28ee123a24c546e7942f1d5a3e2c64193f51d563efc09b8795240648c4a15904721aa019c69f8f231ada0adc9fe8fdca7eb320c756955d1cca38e4686861f1a6e34c48978e8b27ea548c04e9139208e3b147048bd7285632a498c53f59d5a3ac4a9293fb1a7e1a2c6b68fbf1fba54bc09b543ba3ba50ec5968c4d189e54946868d9f2142463413686f929c633ec9f8918f1fa2) (ReplayFast.packedGroup 6 0x547e9f894e328a22f9c66f8efb2312477c94f8f5f189a313c6318c5f1c72547c9f88e3929d5547ea00835527a639947f98cdf1df6462494f8f5f1fd21be4136918d19fe39546e684b11ef23e4c7ed83351222538ca288be719ba334ca378d651ca200344278f39262a547c38284d9164e40948b990d91d9a3c9c75a89011952546c7158fef28863dbc35190bd1b52279c23588ff1ff63dc46f38d91952a36429f8d4e327e2463c66193f71ebe51a466193f71ebe42547f994e30e064f4c7c98aa52802448c6438c3d1fd21be4136918d214239546e684b11ef23f6c15588951d1a30d4a738ff31f26448c72a8dcd096234cc69a8e8712da3fbca62875122ca52aca7254e79b960b940a08f711fde539ca628eab094618142e18ff91e4e4a647b78e511bca387472d91431806371284accc327ee3fcc7af94e3145e4f4c093940118ba317c6318c4f189a3fa437c826d231a39546e684b11ef23e4c7ed82ab1d1a42546298ff31f263f6c72a8dcd09623d7c7f486f904da4254a70918d28a22f9c66e8cd328123fcc72a8dcd09623e4c7ed945117ce33746698c41187e3644a729490a81350246c894a11fe63e4c7ed818b2196398c7338f651ede320ca1554a19ca23fe4a484c539ee2539c75584a30b863c9c7b78de51c3a450aa34d49b1fa2527477d8d6f154a1c0c61e889527e6527ca348c5329c2432ca1f8f651cc639440068fc51e725284aad94c70d2645bc51b92b6a943225461e82e52812412c14d54c7990e3a8c4468dcb12da52f261acc871d4622349c35491a98a3fbc129926aa9cb53847fc94e529ed42568c68f7928a22f9c66e8cd31d462e1c4468f711fde49ac6c88c3f281149ae4888d23952a46b417890bca7ef538c66f929f23121a0477d4cc39b4e337c66193f71986348caad949b1df6321c935949929363beca71856b293e5504801800d21063e5c79c906f1cca3ecc7c5893118be30f49f8918f1fa24254a7189311a6634c444a88810c3e3f6c91894911f26445c4bf93f2a12b372c0a094bd0ea242548b9916f1ac641e486c8f9314ce4fca691ccc329363bec1728c87187a49ac9f8918f1a6634d46918f5f1fa235bc44a8dcb20963a1c61a896d297a1d448b281c5118e3fe477094c727e2463c7e88d6f293a538c2fb93f32942343462993fb2a920a6aa63d49f2a82400a691ccc329363bec1728c3d24d6538c9f8918f1a46343471c89310ad622545df8075293e187c7ed91e524f63994aa08f931ca24fcc006884f1fa23ce477094c729423c1498a93fb1d5634ac58290251d663eea661d26b29c6369c66f8ff31caa3e4c6e68fdb219612c444a818b198630f464393c9198649aca1e8cc305ca3bd2a1ed4e3287a321c61e8ff31caa37342588f931fb62254a89954b1cca39447fc94c5210e3fa437c826d231a3fbc0a0896d1b95421ea898e651ca200347cb8c3d1fb622548378d331a623ca40a08fef1f7225fc843911720f23e2aaa5cff31caa37342588f9329c6552c2b593d2aa97544c61e8f791fb62254a71907720de34cc698856b209209b48c68f7112fe421c7c590791e52445c0a080ed1fde3db4aa5543d926250029e4d1dd253e3d7c498856b1fd250049e986f929c209b48c68f2902823fbca628ff91ca2398c72d8f6521ce37129c3cfef18ab25b46e54cc39fe639546e684b11ef249aca288be719be3bec8c491df253e3d7c7f486f904da330c7f98cdf1df6462494f8f5f1fd21be4136918d21423e4c7ed84371caa3734258901b18aa13f412994011fde544ca6287511ff2400c9e993871a56345c8b986c304fe3ce47708eed0dc2528484a912b1e4e125c5338eab07424a647648f6f0f86385c0eb93c898ab3fcc66f8efb23124a7c7af8fe90df209b48c68e3929c6318c7c98fdb020e39546e684b118aa50f462a8ff319be3bec8c4929f1ebe3fa437c826d231a3e4c7ed854d1caa373425895131fda32147f98cdf1df6462494f8f5f1fd21be4136918d189e31347c98fdb0316432c6a38d43283e3fcc66f8efb23124a7c7af8fe90df209b47c99513231a428472a8dcd09621d449c38d2b1a2e45cc361827f1e723b8477686e1294242548958f27092e3aac58294df2531507ea0f8f651c2653b49664feda7a639947f694c9050e0d447a28f26a87b50041aa93d31cca51bc728800d109e3ce4770943d1d9a358cab1902527de3acc04e90ef1e4d330e7b88ff319be3bec8c4929f1ebe538c7c990cb198650041aa93d31cca51bc728800d109e3ce47d98f65190641e47f98f9327ea550c81250799fb6062c759846b259a386c7b74fb38d262e747d94cc39fe6337c77d9189253e3d7c7f486f904da463471c8f931fb6062c8658eb112fe544c7f693d3190a330c777912b1a561b8479c90251d6611ac3498f6f1eca385c9664cc39fe63e4ca898e551b9a12c41a88cc321b23b3418f802d20f23dba7a2d51d1d9953b63d6940298ab3fcc66f8efb23124a7c7af8fe90df209b48c68e551b9a12c47c994e318aa334ca288be71df646246278cdd189a30fc6c88c411fe6337c94f8f5f1fd21be4136918d214239546e684b11f26544ca768ff31ebe3fa437c826d231a538c62e8c5f1caa373425890cb1f263f6c9c38fef283e3d147b254eda7a63fb4755828707ca3c9ca76929898ab50041aa93d31cca51bc728800d109e)) (q (ReplayFast.packedGroup 6 0x11dc57590e7150a060c85491f923f647a44c490ab298231747cc8da11bea32fc9bb9006a19f384c71c935921863aac74587e7217e11dc575917da1ce2a140c191f923d23e646fa8ffa9a0b3f3c785d37126964dcc8ee5371a6e236ea843cd071a1a547c84395431f9e421ca8f8c4f1cca321c6868c2b19b23144aa58d9f293638e467f8d9d1b7e30ec98295491e164c14aa48c3b1c7231446cf8e65190e34146318c6118ba45f49829549187633fc71c8e65190e4c5459390b31bce42540c18bbf21ce3ca485f82dd0fce0fd483d800d180a3ce48859145219e35f4a73517d8376213c83d82dd217e439c5758e0d150a060c91891f923f648144408f991e5237cc84a91ed2166377c234873122fa3c8c0d98b99225d341661d8cff1a0a4c54427907b05ba42fc87392311102533a785d3c10346537c85f90e715d638345428183246247e444094cf18c231747948f991d4637cc8f68e9929924c5489e81bb109e231c31c88490616430c88c907b20863f645cc8ce919de25fc49d8e9f1b92458aa31cce3225d550e68f8d191a3a35147328d2f1c7233fca4090432876467c8d0913d245a550c917543b99fe13646b58c319a5a4bfaa40ccff1a3e346468e8d451a5e00344278c0524de4c548eb8d6b2a874e149facb27265930a60a682e118514fbe3f38d229e8b379c84a54c9964e42cc111920aa9bf399416e87e720f6409c8614d0598762c9c8598de7212a2efca67530599fe38e473287232792218c77b8fc5262a301426c904323393fb68c48fcf26e5421e8438fcf2102321ca8f93bd18a24f046868ebd189e30ac66c8fed1c722f0461d8c512782068c643856b274e4c14aa488811cd21c8c91993c929823f1485f89c10fce430a982cbc11876533a7f6cdbf2936552ca0f8cff1c7239bc68f8d191a3634746a28c5121ba321c2b58da9112a2e347f694c11d4642fc72f8a471a7a384c9c98b9d1b72218c21a8f411f8a47548eb901f1ad6467c4059381260a2c9c68253179bde4c5aab2cd652ac9507e67f892b150e53aaa48c14d05c2486a843cd0d2a3e421c686951f18a2367c8408fcf29222f0461d856b274d5246aa48aa10e4636e47e287231cd2270467f8aa11b723ec471c8bc118764bfc9ac8ead164e3aac8598de7085637848d5876529223fea843cc511b3e3f3c62890dd1856313c66c8dbf2936420464393bd2a96421c71c8cff12564bec7378d191a3a359493750879d7a36a444a856b1fda33fc7378d191a3a421c6b291d50d853fb66439424a10f3a8c1b994a72015552e7699371a6e24a7277acaa1287b1c8c6dc53c9954236e2aa4cf111da1531e6f394a18856469aa48ce2d192d50265ce934898a72f048bf54ab9c760a1c88c54e78362476a84ac42b23d9433e7518373294e402aa62c96d29894e9e64393a715a6031c8a490cf215201d2a34c61f1f8a3ce48609053208e330e0eb8fdc9b534dac7ed8f9326de3e8c7e854c19c164cca691c3f51d81364692185d8a23f062c8d392cd1d323acc88f53a79876384c6438d3d076a4a1484293a6aa6b37a471d91a7085642caa3ad131073644ca7fbcff70e0e4a446a08d96aa9b3f6c19a8ffb1c4e3dba83bc38724354db67c9901b1ede4db40eb8ec8aa2f35246a2936f1f263f6c0c595172599514669e955990d24b2277dc8ab1cd2434aa1bc7ad241550468ea884ea9374e5c79253f7a72e3c62a8fd071214234346288d9ea7e3538c9f8951f27ee3d7ca4d951f27ee3d7c9f88d0d1b9a12c47bc8fe90df209b494a94e3145e049c9e9940129c25042a4dd49b289a5274a1b8efb154a1c0c9f9949f29c25562a8fd3f12a3e538ca288be719be313462790772a9a41dc9f8947528a22f9c66f918923be4a7ca7a8f5ea8eb51d477d554da80224c41aa8efb2312477c94f8f5f27a63fcc66f8efb23124a7c7af8fe90df209b48c693f11c7233fc72a8dcd09623de47c98fdb020e51445f38cdd19a63594aa0954d20063a8c1f78185001a213c7f78f711e724c54a9a84d9164e4364793831f22da3acc7dd90f708563642a8fd49b1df6538c6d38cdf189a313c6318c5f18ba52642b589311ebe527c94f91dd2a825134a8f93f31f263f6c67f8911112a321ca26954d1d460fbc0c28dcb297a556c61d8d23053553161b98dcaaa3f38e467f892b29c251da83bd4e31fe639546e684b11ef23e4c9f890771b4e41bc66f9071252a09b437c8fe91ebe4a7c8c491dd1df6321c2b589312092500473291231ca200346028f971b9e547ca71893128023fcc7c991231cca39447fc8fdb1caa373425894c529c6317462f8c63189e313444a837324d6372c61d829aa98b53147f7551fa52e25fc9ac8b9d1f163fcc7c98d331a622e1c83c9116a98b2234a6253f1a9c64fc4a8f93f71ebe5304a8f93f727e23d7c7f994e3145e049c9e98da928015306a4d949d1df62a9438193f3293e5384a084da99f26448ca08550d927a5432a8fd3f12a3e526c77d8da92a3e53049f84da9a9c6369c66f856b1262527c9f994532142463413686f91fd23d7c94f91dd1c7239946d4538f80264e3a6d4ccff29c615aca4f95411ca200344278f39262a1c1426c905721b153064c894c129323d7aa8fd4e32a3e36a4a8f947527e136a64989400a9d73ac44bf8e391ddd51d6a3a8ff31f26544ca0854759322538c2b594752981) (ReplayFast.packedGroup 6 0x346c2eb936927264dd4873936f031648c47e8892b15b2417475595532a054d967468e151c1e420492590bea8f352e481a4c659a36413a9b4ce630fde413a925cd1f1a36334416e8e5b1e7a3014925910b1a4743ec76080d125f155fe80f8427258d55ae6838c4f210e30ac66c954b293636746df956b19b230ac627954b293636fc6ce951f18a23434abf8cd91856313caa5949b1b7e254c6ce8de32a3e348c66c8c2b189e552ca4d8dbf12a63674a8f8c511a1a4da437f93c11bc631446cf8c851c2a33fc5179103148e4f9c0be83b527d224f4901928518ca31a485993b7259a38f459382f10afe20ac98a90bd181a51e4805536992a6378ca8f8cff1cde34346288d9f22ae30349b4951f19fe254c8ab80171f52378c6868c510bae4d929b4d3c126d239046b491d50c464f9c9bb893d1c9a36f29bbccff12a6455c42c901f26ee4f9c722893d1b794da662893c112a6378ca8f8cff1b3e4da4726900f164e42cc49e93e6a6d331449e0951f19fe254c8ab8de326d21c9c42c8017190a31445178a4727d23a2c502903924b214347915369aa3e33fc4a99157002e378c628936908ba3a546428e151b3e28bc88193e902fa0ed44c48e8b18ca31a45029203250a49e492c8f23276e4b347d38e9b16b60bc42bf93f49a47552439182c1190a33fc8348e5d217e11dc867557fa10255fc16086ff19ce338caa493c11c3233fc4a98de318a2367c6918e191bc633fc6cf8aeb21ce3edc3298951150a41748fc8eab127a117c6d090b31e463ae4ab38c0d109e1e3431c915b224a0eec40992be9a4742fc16e8e5b1e7a00344278c051dd241b4ab3910b22b642cc6918ea3102624f42158e452016417497f850b0e56234c75691fb250e47a4889910eaaff33646158c4f2a96526c6df89531b3a547c67f8d0d22ae005c77b957f1bc633fc4a99157044e3ba479e90bf21ce48c456c8e1918a2367c6069567216652a482e956d0bae386467f895322ae005c7d48c0d18a2318462e8e531c9a396c98a90bf15d6439c5428183246247e48fd91e915b23e6482e8df52991394e62e8c610bae386467f895322ae089c77480171f522164628904320f60b7485f8aeb21ce2a140c1923123f247ec8f48ad91f3241746fa94c9201e394c7758d6b243d55b649e93c0aaff55243919348aad74fdcab590811876321c6f1951f1a1a1a04a678881177e01d491891ed24f2378cab790bf1cb60fd416e8cff18a2367c79e884f180a109cab3910b216610ac9e0957f0be6338caa48d23228a3864722905d22c24c5458c84d91e4602f490f557faade42fcabf8e9918a23864a5492cd20ba458485f8eb3147e3aac58c8f3d27823c8c00689652ad955fe9a19548aafb0b0473190d2aaf74b3464e91f4aae321acab8827caaf3559c73a886aaaef3b8472d91371c8e3a0c76091db203e488c05e8427117244946c092c6aaeb38649668a3f20b955ce751861727e955c630b8e9eaadf383c3299160aadb3e5c890556b987655a60ab8a4726714afe95f860f1b024b12ab3ccff1c7a2c9c98a54a99c32439c329923115b24582a64ceab1b3e3ab459390b313aa3c8c959896522f23a6488e50cf945e194c9f4517d8bae259484d9259002d36f68078b2721654f9e70a910327ce41729fad0bd20154fa670a93e91a794d966428e15145e440c1da8989250a49e496691611f4e3acc5028eab22362594791536999fe254c8ab8859181a39bc9b48cff12a6455c42c901f1bc6390c9bb5369a3aa35a46b58f5d12a640e490f8bcf03f21c2299ac18b25994efe9f393bea6ef385451791032916262485f927907ea3b047459160a10f341c6829087185633647f68c4f26ee33446df93351f9e314468693691a323474a8f8e6f1c72550ca1d908126ca381c7348e6d1cbe4e4c9fa8c8526d6469485f847721ce4b240c58fd10c3e548a9fad3c107a639bc67f93f5181a35948ea5365990a39bc68e8d191c7250ec67f8c5126d2347c6a2936507a626b49e093931c26291c8d28d3d25920d5475e9517077624ac77792fd227a506c14393071cb14d967378d1d1a3238e4a1d93651e914dde7e7951f26ee39946278d0d18563364628954b1b3e38e467f93f7293636746df88ab12a64c14a6f900f22ae552485f8ead12562c9c42c8c0d002e089c5758e0d2166485477692171de6373c7748f6d1bce430c88c907b20863a2c5cc8cef1d563a5449d8dc91b7a4f04215917ca6ef3f3ca8f9081189e34346158cd918a2552c6cf8e3919fe4fdca4d8d9d1b7e22ac4a98efb201e455caa48ead164e005c8598dcf26ee2c9c8598de71c263ab46288c85219e397c85f847715d6439c5428183246242a48fc91e913125304964886918ba3e646d08df5299230b47fd89572295532659390b31bce53248d550cf964e42cc6f38ead1c72430c86787e7217e439ca648a849ba7374c8ab548b9c26320c87390a7266551ce6418d491a8a384c77392cc9ba741b4732800d20f5548e762802d208d46967098c8502fa0ed4942943725994cd68588c1f18464cd29fac5d71b814d9667f8e391cde347c68c8cd11a8a2164606801726ca407c90f931523ae202c9c093f4aa6354c40064dbd8bae458c6b28f1315663a7c53754f394ee0d0c83f4fa59ad21dac7d254e78d2a33bc88d53779bce384c6288c851c3e10ac8678e5f217e)))) (q (q (ReplayFast.packedGroup 6 0x313ca4d93f7224a3672ad3c56b2981567672f959cab4b399482155a39eda3c4a635d14918d634f2820ceab0f923fec7139040a2bb22ac71c92fb262a41b40dd915d19d333a486155a1850e53f2acfcb2702da3c92acec7e72185566e2b593eaab3320f47c955979cc63caaacad37f2b195646ac89172a6ff0e249bf558d9c1a5632ac9c6c320493b9e0f58ee725d155466578cad2aa130c67378e3919fe30c2a61ce392985564681492c6ab1f321c8c68ea31b9625b41f78feeab1b2bac84f558ba03a3c9aac4cd650a763c4aa62cc872989561e11191eca70f321c7518617270d56164408bbf18fe37ec8f68855192d31fe4409231177e37ac96592cd04ba325c64d8c9f18fe37fc8f652bfa57e46349d890a0a8bb51743604d23a41e407c69154b3a9664b1aac1cd191a3a39c4ac0cd6b23a93bae7378d191a3a35aca1d926f1cae4c22a64c93d2525443679e910d1d81557e72890432abd547e68d8fc51f6e547a729cfa716324582aaccc051b9e442c8978e4527dd30be6438183177e30ba999c4772ab24cca853d48b10d2320c23b90e7214e4b22ab6cfad2269444e5cc8e3b22594a1e67f892b1e4948f639192bc9e4b38e4a9d92fca937526c6128f24a5db407c8a2837525d946fe64192cca37b320ca1552eda426407c90d91451abe4bb28bec6ff19fa29748be53b19a1a31446cf54379bc6320c70c8fa70a162b649189437259951a66858d09293636fa784c7231f6d55d66f18881177e01d491891ed24f255d2a2ccc85112a2e34a2c523fa47e02d296bccff12564c5497d92fd25fe180492f926927b624ac67f8d0b220221ac6928d691ad63a7c92d8d7305c22f3c327860f0e113dae7558ee1239e463485084b125323eb44ea8f270cf63daa665c92b206638f4a96520798a234346cf5125990e30ec0ab8681229153366438c3b29994afe62b92bea6d339c46b5926ea6ef39347278c0d1dc244da894cc851c2a4fa48b080c715b248c496553659c1e10948b05479980a41eaa8fcd1b19a23f149308e3526913ede7318fb6a63b4c748f95077979e41da843cedb223955ae7ed8f92a57f3f3c68392bf2ad6421c7f68c4f19a230ac626917f2a3e33fc68d8d0d18a2367c7468f11072207eca3c936522524d2c9b281fb2a3e33fc62890dd26d63a3464181eb2596062c54292312152187c7ed91f915b226247c9910321023f4492590bf12a23e646f9956f20ba4df4755936f26ee0eec495950327821fe42729046a2533b448948c61145e42047319369249644949e090bf21662fa46f2893d2526142c46991f923f648248f48f990bca37d495991f514163ffa894d36503f60e44a8f8c511a1a367c89481fb072233fc68d8c511b3e3a347319369249644949e090bf216625445f48de5127a55bc28588d323f247ec90392091efa47a47cc85e5152a332c6fa92b325ae401c4be90f8a25342046429103148e2e340be89890c3e3f6c7be92791f2643749b58fd11d5e4fa48498de51d5642cc5939129165a02841a793c1208e3c248055129a6de0eec8949567110d51e674694791c2a383c840924b217d51e6788951f189e31446868d9f189a3344615917f19b236fc85894791da21a04643839128d222541558b8d2762440c6f290812166398c89254698d02321c0fd8cff18a243749b58fd128d233fc7378d191a3a3a3473193af1aca4752a34d081277a291c6d493e9125637a4a3492faa367320c70c93b8a30b383c2129184aa0324aca804fb79f6e4d22a3cc681190e07ec1c88cff1cde346468e8cd121ba34346158e192772062c91890a9250a3f6c4408ad913123e4ca678f1d2762424c8818c7d1d46380c6f48de51d5642048598b2728f203642d781e1238646cc5a091bca8f34dbc89e943b29fa139c8cf52bf9a0e55ac8438fed257d4fd695e8fb7872e4adaa80cdc1209e5404606557f9cb24bf284aceab127a53f485953698bae4da295fd34b183e33646688dbf1a1a31446cf90dd1d1a30aca8f8f11257e3c4467f8e6f1bc6314486e936b1a3234747468d0d1d12321c61d81570d0255a48a49081112a01d430f92792ade42fc7e882dd1cb6425470c8e1d1da2411c9d791d51ad6476c9c087892afd425672d8d1f1a3645847458ec1203e109c81952bfa1624d9495f937d145e420492590bf212a378c9bb5095a782378c9b58d1b1fa2425467f8de31906439ca8b8fb703160eec495905d0c3e3aac27293f4a12b3b447319125216624f482e82ab0e563f6c7c9936f0776234c2158e63212a31f48fa8e2d22223acc4b392b71dee3594a3c52bfaa3e33fc7378de318a243749b58d191a3a34346cf92bf19fe378c68d85d7237e378c68d8e8d249642fc9b494a9272546fe8408e1f190a440c523817d076a174494290cf1e22378c6f58c1f217e4c848f9957b1da21fbc72e904ea57f4f0495f8f111bc637ac62890dd26d6346c746924b217e194cab794a90a162b6439588d324823b447318fd1237e37d48fa885523da31f48888eb312ce4adc77b8d650fb651e28dfd1f912a23e6485288d11efa47d466391bf1c4238a491e52bfa102440c9f38b8d1d562cb4272893d0c3e3f6c8598f931c7a2c9c9b78fd1077653f4823913d28760d848cf512599fe39bc68c8d1d1c7a2c9ca40913d2876410c8cf53f5aa0636f63fc9046a6ef33fc62890dd26d6) (q (ReplayFast.packedGroup 6 0x30ac6ce9557293558066548cbb09c142f615b90bcabdb30fcaf655efa39e33bc4b28fad2bdd57fe65391b4abfb3214a6055fb8d163fea786d5670376068c7868e4f203957e67459076abef2f6c57091d8abeb320c70995f3948e34f2af8cf2f1eb1572629b86ff0a8a1a4cae481951b5d57be770872312a61bfc90d907723b23a140188b1b25563d9c6958947213557b61728ec2abd737ec69e552b990e0504a955371a6e24ec4850918d19b230acaab95e9a9363672af3cc3f0cb2578a79fc7c91e7e42dc8cc8cef0e66446aaf2ce792555578eae690e6a6e34dc48c690a118a234346cf55e18cb2378c61f8c832b8646a2aefd49b1b7d571e00b8ee51dee3cdc0ee95c6ab4f378c61f95a6a63b0ed494290e7263957466f18c3f0a161cacae58de0aba736bc7b85437965a50daaeece5726293c3e39182c112a633f43ed8f0f1dfa577442c8f3705f240e29b8d37119b230acaab949b1b7e574c7e78d0d18a2367c95f8cfb1156254c8ab8efb2ba255227cfccfb1df5573e71c95cf12563e7aae8ce3910b2303400b93151b9e567485f90e7030640b4859809d243d570673195c09fef03541a78f7cabbb3bdc00b95db92a6426aae9cd052ba634347e78cd91856555ca4d8dbf257e4dc486495db19f6577467d8de318a2367c86e8c3f19063864aea93c10cb236648f6818311a6439c85f8e5b024e41747fb893d2ba15776abe9548abb728bc84055d992a64562aebc1c91cba4fd2aeac6ff19f6378c61f9531217e439c0c191ed089647d2ae9cde31a1a3f3c6288d9f21ba33646159557293636fc95f8c3f26e2432467d95d3278219648f685d122064204aea8de3187e19648f688d30306320c70c8d9921ce3e9c85f8b2d127a396cae88ff6abab55f4aa455d1a166048471e92ff1dd22eac72855d39f9e378c95f8c3f2ba633ecabe95d12a91574e840910302fa0ed46f0844b24154c766f18deb183e0ed42e892852af64c72ae8c6ff19f6378ca5490bf2a63254ca988f3ca91f1964a479281a50201d286bc14d21ad573e0d1897f216d57368f68182a6e34dc48c693b12141572e225920aab7b0ffc3479006a6e333646159557293636749b88fcf1a1a30749fb8dbf21924afcade8fab257d56f6ade908118a2367cad995491cd22a8439192bd1f8a2704adf93c12b72196461f8881177e48cc8f68dfb2b6d572629b911b1fc2571e0189198a16b2b2485a55c59f8a4114795803124e1570e6cc920aab8341eca3ec00d180a3f148228f2b0062496a6ccc659187e329c6cc4f0d99fe38e4593947d1e1956feadc8bbf205a4074859502d987e004c6f391eca27f068ca488abb21853156643814118a956f67328e391cde56f46438e3918a2367c61f913f27564f0432c902d2b5d44fe7328c871c7231446cf8c3f2b7642fc3f383f529be0b7479e81a3001a213c6028ff92782499c8e78ee11b9e442c92a82e5225e4fbc8a28ec31c8e2efc8cf8f45216605b40d9809d25e23eb46a0913eab7b552471f8aa10e464d0c95e88631dee3f1498b8c05232a400c6ba919ca05b399464390dd11022efc9188f4523da439c8598dfb217e4b343f38f3d0f5a30146e7912f12620a1c7fb53ab9cca321c71c8c3f1d3a068ca6f90bf1c1a2bac8738a85246247e4440895118ba3ca47cc8ea3028237cc9d591ab1d32004c8598ddd203a4476816911ca27f39dc89f55bba1ce48c444094ccab03218cac08dd6a50f25fc94355b98ad65332adbcc87148e56d62b58d3cab67384c6438a470ad634f481794ccaaaf3f3caa553719f9e4dc460e95ad27ee336461595ad293636fc6868fcf18a2378c95f8c3f219244943409569177e01d484091ed24f21964ab793c1217e48dcaa485f32685569e32c8de09baf3bdc8d055b1a26e44fc3878faca46f396c16e83f51b3e30fc6f19125177e47b400990b31c7a19649e0844b1d3201d493c8881246e48c43408c8721ba3864966905d1ca645847558f231d162594ad880a11d6e375aad8cff7024240ccabb884eab5b3f3caa555a99f2e41fa864d0c91caa367c850918d2b5256b4ab595b103161f745c68fcf2a96313ca348cfb12a622ac77d91572a92005c1138c831b9e3ba4ad29081148e384c9648d3d1f263174ad38e6d1cbe42fc575958d1b4216347b755adab52432472a8d9f21424634ab5818b0fba2e34ad88fcf2a96313ca348cfb12a622ac77d91572a92005c6418dcf2b5a42045238e13259234f462e95a71cda397c85f959915d656346d0858d197e555aad3ce3921861f9c87390beab5b38e4a6f90e7217d56c65c6818b2b52432472a8d9f214246346158cd9257e34147e7954b189e526ca348cfb1b3a254ca4391032782420437f957d22ae552411390e71dd23cf485f55a9a19239546cf90a1231a56a4ad8956b171a3f3caa58c4f27ee38e4a348c872b5a552479987230fce3c5c85f8ef7180a5694ad355b1aad62e34ad490c91caa367c850918d18563f3caa58c4f27ee39bc71c9469190e56b4aa48e3f1cd21c8c78b88631dee301479987e7217e4c5c8eb91db1aea400cad3d5a7210156be61e82e51e5156b68648e551b3e42848c68fcf190e4afc61e8cd91856552ca4d8d9d189e51a471c818b112a3ca4a6690e705ca15ac85f93c1210256ae0d194deab5355ac44a90c91caa367c850918d185633646828fcf2a96) (ReplayFast.packedGroup 6 0x4bc4273912aa3eb47d48405373a6fe2e3444a92bf2aae335c6688dbf19b634346cf90a1231a3fb4a078c3d1a0a4dcc8408e1518d547d6646856b23e93f264bf8e8d173a3f229bfd2bf2aae335c6688dbf19b634346cf90a1231a3fb4a078c3d23523f3c6278c4d110609bc9bf94c11cca38e486e936b2ad63f4461e8e6f1a3e346468e8d45190e522c7328e3904de43749b5956b1fa230f46278e6f1a1a347c68c8d1b1a8a20244408bbf00ea48c48f2927b2a86511c643861f1a3e346487393b9217e386c16e8f3d208e213c60291d7221639ec9c09016a88f4e4ca23861f187a34346cf8e771cca38e46868d9f1cde32cc30193a3200600344278fc523ae4adca048e831d664f0485982e5275d39de80b8ec52b4a139c006884f1ff23f1493391cf1dc2174ca0493c11cee0b94a8e90b302420a1c7b395d52265511e9b78ac9288e347c68d8e8b001642fc16e910ca88f24c4900952f1fba401cad29447001a3e847e28ff72812031c63793c0a9173ca48398ea305ca4dbc9e0897f291553068408c8d0ad6452444092330ad6323471c90dd26d63f4430f8d1f1a3257d4a1695b729824e4c6d48e071c2e42fc82393a3218232cc21a9017203e202c9c0537faaae335c6688dbf19b634346cf90a1231a3fb4a0792bf187a34149b99569210154be3bb952eabab09d47d653af960a15d47dd5373a57e46a4aab90dd1a1a367c850918d1f9e313c626937311064cf461e8c870d6e4ebc44a868122914ebe697936b1a3e346430f956b1fa21a040fd94cf110201d491892792366424c9c9951f1cc600349d7955f26de04bc05090b31ae2411aaf6c9ed259547d613791489ae338f473f9194aabf3434aaf51a9a35246348508d0d1b3d46a6aab91a919ae33446df8cdb1ae2555c7e78d0523ea34346cf92bf1cde38e4af68c871b3e346caea8e651c7239bc6438d9f187e347c68c8cd71a364dfc44a818b271e3154ad78f2921ce42cc80593c11d4642fc79e82dd001a213c6028f3924d2420c8eb8dcf22164ad4741901d21f6476c6c28d871afa459c275916ea6ff399471c8e6f190e30fc86e936b1a3e346468e8d452ad63f449bf95af1e5241cc9e08ea326de25fca4555d5a726575444a938f21663774ad793c0abab38e46438c3f21ba346cab595d521ba4dac7e8861f1cca38e47378c3f1a3e346468d8809177e01d481690b31bba4f0432c91ed1c065584006884f1f8a475c95b8e831d663b14654933124155756ad7907327824dbc5ce897f1f9157b684095ed112a56e2af6cc8721ba4dac68f8d191a36187c7e8856b2b7256cc5238881177e4e4caf69233205a39a49e095b721664fd470b88632baa411a635cc8d0ad631aa7eace691fa93d4e7a98708a45f39bc68f8d191d0606c404e922f261537767329409173a3f144e0901cabab39fc8eb548b9e0a558468b8351024200344278c0524de475c9c2932ca6ff4dacab58fd10c3e347c68c8d491a8a22045df9231205a5584859884f23ae39fc8238e1b26fe4b328facd0d2aae3f3c95f9543210256cc9c98e69190e43742b595b9148e225444095ed24664f049678b9d250e36a28d4d1a9231a42846868d9ea353555c66b8cd11b7e336c6b88de3257e572c8924d719fda503a9b8c31f1e26278446d91d8a667382c9995557aaae4dc46b88c511b3d3e7e7319236a19335940c286931e563d041ce95651afe3c4a91bcf111da15816b028dbaaaaf42848c695571f9e56b460e923727ee4324aa4955719b230acad6949b1b7e4afc61f8f9f1a0a378c8d483b50ba2378422591f4a14f33ec77d51a999b230acad6949b1b7e55f48819080a1934dc4850918d2aae56b460e923727ee3364615949b1b7e254c7e78cfb257e43248d490a721424634aab95ad183a48dc9fb91a919063364615949b1b7e3f3c95f8e192916378c67d95d52a623ee4af390bea917420470f931d2205429e6828e392b86455c00b82271b9e3ba4ace95a5217e420423b8aeb1c1a314486e8c3f0e0e429ca4590e7150a060c8fc902d18ba42cc7cc81211be6579caf193c11bba112c2a28f9b1b2d46a6641918d19b230acaab95ad293636fc95f88ab0dfe34147dc8de32351523679e8e5b291957ae6e7959ca91f14b466255c399f622ac807557d99f655f28d4c659187e570c8d45237a1424634aab92bf246e3ee4643948f2102291c2b595ed8cb230fcaf68881177e48ccaf591eca91f428491b8fb9231a336461593712aae56b4a4d8dbf1f9e4afca478c87257e428491b8fb92aae56bc64395c31011523eaa48723291e3414ad28ed72791523e6438de30d02523a91bd0a1231a336461593712aae56b4a4d8dbf1f9e4afc91b8d05034651f4aab90a1231a3f3c91b8d051c72336461595ad293636fc0d192bf2b6642049d594df2b7642faa3ed5491cd251f4ae29081138256fa91bcfcf246e552466c8c2b26e2555cad6949b1b7e4afc61f95692102183cae05237aaae378c66c8c2b26e256b4a4d8dbf1f9e314495f8c3f1ae2432434095692952420491b90bea8fb39a4a3e95a4ac1f395c861511d834630fc44a938f18aa4e1c7938fef14ee0d0c80e814d223955167fc9545263558368118ba2ab9730fc4048bbf2b9647b2b05ce81255558264c89024ac0f3acc84f56059e3e4a72b01cde3234d523e61f948eaaaf4ec4850918d19b2))) (q (q (ReplayFast.packedGroup 6 0x4c1e6548cb7263d330e30f9523208e35b4661542ba352402c9e095571c0633ec71c8e6f1a1a437468f8d191a92346c68e8cd11a8a3994a059313190650ac0c590e7217e3cf416e800d109e30147fc8f3924ca49b4937931523ae373c8858d7b270a43ec8ed93071f0236146be84c50e1245bc1db9118a85738e4737936b1a32347430f8fd12856386c7069047217e3cf4006884f24de4e1498a542ba6d63f4430f8e651c7239bc68f8d191a3a3514a158ebd200600344278ff924de4c548eb93851af64c1c8238ec502422f5ca8b542b8c3e55847378d1f1a323474006884f24de4c548eb8c81270a35ec7568e09208e3b1498c942aa69b402c9e09557189a380c8d48e39240e42848c68d0d189e437468c8d1b1a3a4afcaa19081269a4c4c64490151cda397c85f943b031657b4441938f21662c9c6b28c30a87732247098e6f26d6346468e861f1fa2411ca15824f215250ec4c49523259140566448e1319f638e47378d0d1a3e346468e8d45202a062c9668eb31aca1f6ca1d8c3123aa464c7a8921f164e1b0c72c9025127e4cb280ad36b1fa2187c67d8e391cde347c68c8d1d1c2632246b2943b1862464c7628ead12562c9c72c8ca92a2e36a48598e091e5a13f41aa868b2029402e70191a919f6555c68d900b0a8a4182805d2072142463470190dd2352555c989900b03162e348bb90811ba2397c87390be9ba337447098c832bea291c1aa92c926de0f4c67d8e3926da1f2488c89c10a8a36926e8c3d319f638e46e8500ba40e42848c68e032aae43749b591a91a92351430f956b1fa245dc64190811c26291c8058e6d1cbe411c85f94eb076a4a14aca54eba6d63f4430f8cfb2592151475e8da92a460d44a75500ba1ba4dac7e883d319f638e468c8d1d20160f4c67d8e391cde15146e08c0d002e4c548ea8dcf1d5a32046bd91190f924d9a805d2c91b523746080897f1b82374488c5091a08e389c76295230a5a471a6dece2b238d45de1e98cfb1c7239bc68f8d191a3a33446a28e6522ee41ec006884f180a49bc98a91d71b9e35ec9c2901d265953266f98de3230a3fb2a88c6a316223af4a8894b89c07341c701547987d23eea9f4d0b922e5513e1298a9521ed380e7018d051a1a513aa60ce7f27955446a8d90552a223b12701ce0323525304aab92bf1a1a367c850918d1f9e4fa46868d9f19f6437468d8e6328f24f04a648e0f249642faa64cc4d189e521c441839103f60aac3ee94c91a92351492590bf12a246145f48df51be646b482e8adf10564a44a4a8f5aa7d342045c69102a8e33974a3854c9a992383c92590bea99307ec7c98e6f1a3e3464a6490b31c7a492c85f8951230a2fa46f98da120ba3ae475584e51ede54e473f93a49c0746a4a60955721ba4afc30f956b1a1a367c850918d1f9e313c6268e031a1a367c67d8d1b28f24f0486e956b189a187c92590bf27d2194c4a88e0f189e36f46f98de311060e448c28be90fd6424454a86e9201536f686e934b12164dbc9be91610a163fdc374900aa7d3194c7078cfb1cc6313c9a593e926d63f445968dbd26dd4fa69f4865312a2346c2858ad90e5647e4ad38883072246145f48df521222a54805920b0172329c100932922b63acc00b8ef7256d4fa6849905d26fa37a46f2936f2166048498a884f17563942701d0811c064f04517936b1fa233ec7378d1f1a3232148818a47076a2624ad39279110607eca4193e909ca24f45968de9208e42cc9b78e6b1cfe0484abf4e038fde31346278cfb190a440c523817d23f215147018df31bc6220c8c28c64aa0333eca804e0399f6433c632d0bf1cba31926dec4e51b7a4252a3cce630fde3edc8348ef70ae651e2a60cd072981480679c9024a96b389c81d54c1a62653049e091a92aae4afc6868d9f2142463468294b5189a313c900818b290e46cc4415201989a313c67d90dd26d6187c9008fd0a96b52d48405313a7263434a278fcea403386462b95e1110646cc0f5839103f62a140c192312486480490491e523d62b6454a8fa12416329c3d682012626380c7148e2d1c4a41748b08ec52166411c064862d013a1c2c9708eeb26895306a60918d214234346cf54c1a1ba555c95f8d0d1f9e34146cf93932982555c7e791830316439c92590bea30746a4aab8fcf26d655ac7e8861f1c3233ec92590bf12a2439c3298aeb150a48c48fc8ad91b423e6475c8df32952450c0938eab26de04048c18eab06be2db48598fdd09ce53f28c1d0471cce39bc68c8d1d0ff2460c72893852821530684094b52725499e3bb9006a96b322470c8c4d189e440c0be83b50ba24a1496691b32416220c64f8c3f29694e764318ef7180a557a9eace0b27a946a662891a8a0974ad461051f59e7245ca9b9c93f202d4dfe70b8fc125a200b480355ed9c1a57b27f6cc4d189e220a8d4d1a92aae335c6688dbf19b64afc6868d9f214246347e78fed189e3134a078883187a4dfc44a937323ea38e444a8c3d1a1a367c86e8d1b190e1adc62a904b2292402c7518ac905ca4f049ce8f930ea2346ca379003001a3f1479c8fb722de41e49c9539da6de4e746869542a73b3f249c98c5d12fe399471c818b1cde347c68c8d491a36351487381eb273a42fc9748e9b1e7a0b74759800d109e30147fc92671f2e475c6e7910b24aa174c88b912f21f639cc02881211cfe) (ReplayFast.packedGroup 6 0x378c61d91251efe22545df80752ad647b493c956f2a92437c9fb8de30d02449403a92792ade481c9cb918d1876378c8928bbf23da2254ab5870700ea49e430f86811a1a3d3468690a11bc6312c80291272522368c82e909304464ea47038e1d140a3c9c82392992ace1ccc2c88e7f0d96198489d5549a0924204aa490bf231a51a4aeb88632ace3c9c1118da2aaeb2f04a34539799b230ac7e7949b2a9242fc6df85f32685563e7bc958f1ef24e5c7bc957523fe46346178f591c5e313c75253979a0a46347bf96050df24124a0391dd21be4fdc8ee90df272e36ec94e8f591ef23dfc37c92072ae64cf462e893128d230ec972818b150a060c918956b23f2220438393872b0e4a3a972ccff1a1a40148738f311e5e396c79e83f5001a213c6028ff91dd2559c88585d31e4e4b9470d8feb1bce49a4932925f187622548d393871d32088c67f8d0b253624ac880886b1d3e34946b482e10e123d5c3278fd69fd7187cab58707251e2a1c49592ff1c8a43ec7f585c3208e4ea27f5cfeb23b6139c6c39474a5cb3cf442795671e4e379c0068f9707ea30ec6868c83200a4b34ab88eb325ca4e1c6718cef1b5e446c74c91a70c3e55ac3838da3251e0e242e18f95208e3f42ac7d58f1ef24b5c7698df51ef254cc7698f79240e56b494e8f7f231a3dc47ac86f9199554ceaa58c4f2a662a140c1923111022b647bf86f91a1634246ce8fcf1ee2313464191f1280e0e440f581fb241246248588681284a18b4a415533989a46cc8048ebe9beb38bc7ac929cab1f34147b88f7f2c0a1be4824940723ba437c9fb91dd21be4e5c6dd929d1eb23de47bf86f9231a320c903933d1876563c0c58a85030648c4ab591f911021c1ca668f2920e64a3c62e8ea32b0d563e61d918d21ce3cc47978e5b2b1e3cf442795671be9563e6418c3b200a55ac38392911b461eb442a93a92b0a4b3485790732b1e3204947853b2a7a56426fad4c71e4d4d76a1289cd1ee1332e6f18e1919fe332c0c58a85030648c4ab591f915b21c1c82e8eab127a2cb4793928f1c7a2c9c97e93151f96213c9ae8f3d1eae3cbc3d688550ca62bac7cc95e31bea31f498f4ccb99fe378c70c8c8318e24b3487391e10f5a3cc4797905d1cb624f45968f2719964a6aa96d52d20654b5e86f93f7235738648d58c3b2ae244928d5d0df178251a2ac3c92b240e368cac3884f1e7a3cbc57591ab1a1a3a64111953325ad46ae7068f991be646aaac3ccff2ace4c547938de92b0d55ce64181571fd23d7c94f933d1876452444a8881177e55ac91895711bee37ec8f68da32407320c6388c9f19464ba412e8f1aaae3320c63f4e2f9e223dfc8244ea59d4a2f0470c8f79240e31346258d0d22fe062c54292310c3e55ac8fc8ad91efe1be49ed800d1e7a3cbc3298aeb1f3237cc893905ca2ff2f048d990e700ee40248bf8e2f2312003494f8f3d1b8a3d7a752ce19240e378c752818b2462187cab58ad91896417468691269d4b386464190e7259a4b2c7478eb3240e31c470c8de323c23de47bf86f920ba3cc47978d0d1d563cf40068f9727b64b946718ea4a24f33fc6858eab0e0e40147ca8fd1224e3c9c71e8343164e559c97f92fb25fa213c92f92691f9655c489b8d6b1c9e410c6b9512799fe3aac097835f251e411c543892b0ff2540a752ccef1f1b4484549911aa5cb3cf4602910b19fe213c72d8ec11c8a4c5426c91db030a359481555779cb613fcabb85192289478660f82ab0a161cac469956b1b46327464f93211bc231ec8f94f9992a23e62617ce191d3a320c9038d0d253a3b4c62793f70d02342c684946919fe2f0461d94cd1bc630bc440807523c247b491892791d324b348b08fa71ca63acc64f8e8b1d564b94753812f25362a1c83f83a71306473477991cf1f1a3a944958a871fb221ac6b48e9f21b64a6424b9126a3ff481c66c8c2b1f9e420474e8c4f1c32320c9a6954b27ee526ca348d9d187653346f18c2f110201d4a5491e123da48c493c90bf1d324b347d38f3d1d66327c755800d25ca3e5c097907f150e4a6aabad0a1231a33646158d051f9e55d4850918d1f9e42046278e9d1c3242848c68c2b19b2320caa593f7293651a434081571b3a306c61d94cd1bc630bc404888100ea52a48f691ff240648c493c90bf1d324b34965905d22c2394c79e8eb305e23aac63492d9001a55ccad455759f724d346278c832a964fdca4d8d9d187655d4a66534d989e552c34093f6a783327c972812f25374a6c947900b9a823f5a903cc51240d412e66b92151dda412a95fc27525ed555e5339168a353397c85f55079d7a330ca83912aa40f481c7e7918d214234346cf544599525112701d1b504ba427a903d2072142463470190dd2352555c68f8d191a36347495f8e6f1c7233ec80593c1269a50ac84090ed26262e340c58c85189a33ec6278e1327424edc75e81eb018e220c69e938f06aa42cca8b890b2b414c4e9898e6920ce26b498c9060a1db481c850918d2aae50ac84091a9269a402c9e08e0319f638e473790dd1a3e346468d8d1d257e3c448768a4726d655ac7e8861f190a33ec71c8d1f1a32384c8d2947325922a140c18ebd1b523e8c4858cc31d760e84a7e90b3160a482c3d693071cda4e8a876d31321da39a483389ad2633218c7e291d1262a47548eb89c11af6446426287991a7d)) (q (ReplayFast.packedGroup 6 0x4fb40f5829aabdb4edc974949f1d66400c006906d1e724052a1dd465289940568b790251a560d748ad53ed987e4fb29d1ce1319124b32983c65909c150fe0f5920b0f5a4ba289cd47307a6538c75e9139287e55ac7c98b8d29c24c1c6868da719be552c7c98dcd09623de4a899401299641241368f712ad6062c8de94f0a60f527c7098c8918c24b22a65c35529c55386a71906f1f1636a49e9951306aa5002a1fd1391d7a51cc1e994e31fe636a4a4f955b1c263224a9292cd2152262463092c8a273463ca3983d3227251bc7c951399fe63f446d4955b1a6e44e465a94b5031646f289cd18f1a6e3f4489c818b237944e60518fdca96b06c480b4d37a31e52e47e85509aad63fcca0c949e98cf536c63354299b4e477466f9406a9b7049ca715473a1963434a398ff31f2641bca6d8f8b1b4e337c7b2929f23ba50649e9946f1fd21be4136918d2ad610dc1558dcd09623de46699429001a213c82d906d1e72498494a8e332a123434770941927a651bc80d8dcd0962538c69b8d311c9a393c7038e671cb63dbc6e294b5063e45bc40091391e4e31746f28ee2a96b34347708dcd096234dc6988ec923b62db46b190251d66200489c8f2706be52d2a84d5091a1a3fcc7c9946f2ad60aac6e684b11b660c7c815916f1a5611ac4008f6f1c3a546ca0094fd1e4e37941af905caa13476c612835d19f6456aa14cff31f2650649e9946f1ca24b14726860f127650a486c8f39184950a668694e30c1e467467d92fb024e0d44a004ee386be450aa6dd4731fe655ac0c58f931a8e350ca6d8c831dc651bca1494731fe63e4ca6d8ee328de320c669906d1e7249847199079296d50a60068e511c0e399c9668f6f28a73f5c1c48f569dc734346418c711b4e337c7f9956b031637342588f791a8e350c7718d0d1906369c66f8ff32a9655ac0c58f931b9a12c47bc8d471a863864a2992cd28023f5c75995131eae0e243d68f6f283241241368f710b8650a429b80ed1dca3db4a5b4ee3a3ba4a7c7af8fe927a61be470f8e13276e09b496681eb1fae4a547ab8c9d19363b8ca565419945e538a771cc33187e0a6ca93cc43188e46daa6dd47329b651cc7f98f9328de416c72892c51c9a183ca9354dba9b6514ca008ff31f26544ca6854db9a1a3fcc6b28da719be55ac0c58f931b9a12c47bc8d471a86477494f8f5f1fd24f4c37c8e13191209b49668eb31fae3d5c1c487ad19363dbc7b894db1a1a3fcc66f8da723ba4a7c7af8fe90df209b48c68cfd1f2637342588d331a621b0c5388ef31f523b8c88b8ead0b861b2ca008f2728323764a2154dba9e24092a29c12729c551ce6d38cdf1b5251ccab59453031642848c6826d0df23fa47af929f23ba3fa4a71906f19f628bca4f954129b6422c0068eb320da3ce4a845473a9c6369c66f9473253e4774a1f8127145e4fcca4f94e129a1480664092009b5341bca4c8f8aa87f463ca268da719be51cc94f91dd1c323f44a718cfb293231346278127145e50fc9f9949f0c3e5394a70839d1b5234346d391dd29c628bca4f8cfb29ca0e74a70812719a641b4930915b1c660d748b78eb3100211aca6594fd208e4a149fd835f0e56379482e4da9801a4b1449d860f184a4362a39d4991ebd5576604955ca34b24a4874536ba5223d6a830c76b25554f8e74293e29f5b3f147d6552181aa548298cc5f725a158266b296089e0b399478255a185ba4b1a616ce250712112c9884ca3993e328c616551799065632989ce7d1ac24f2a876c9590e664192616cc83185950ae6f191a6985b37ac0c592cd25d237f46fb825d262230b48da55a992764b1aa41c44b1bce16fc7168ffaabcb472caf251f19db2426aa99c6ff12a6446c76d909aa57339a495c54a39bce004ca514df5a90e3dc2a51ce271472528a822ce6b208944067958f8a9fd7456c6708dc0ab0f40446ab90fea5cb21540c58c830f5a4b346fe8dfb2ae74c4463e91a6985f0804a4a5577a58e117495b5549a58e24ec8b64e538c5e39b487f54af834e52baa02c2c10e463cdaac0c8ab2bb1368e9568a56a3ff320c1c4958cabaf399c3fc8e50984b358c8b94f679d8e3f7a7d6c86121fd493e9278fcb1f5a3d9a9fbd0df27ed4ac67698e2f1eb24a728c2cf4d1f261c1a7a9ce631ea64b1a78ccc4f189a4a747698f192afa51a2856cc4f189a2544ab78df31bc64614856503799b230ac6df949b1f9e552a72ace551d46094ca6993f89f2b398c98a884f20853d6e86e9005240e350c7ad518fa1ba463c9038f9520094d465f389551ebe4d448659036a1bb314486e4c239846307c5e08c252561449e7c98fdf99be3f7c90355759b0e3722af4ccd9185657a29cbd0df272e55d486f93f72b1e3de49038de31876449444a8bbf2ad647b489390df27ee1a04892807524f230ec5df88952ad6187c6438de32ade47b438390df1ef2481c68694691e9a575c8ff8e631c7e33fc6868d2f1bd640146fb8e1d1b46328c9488f1b18e63e547e8904715c24e6c77b9581180a50128ffd1ff05ba1c8c6868e991bc6481c802916120ba394c7458eab2a923ee485092991b46088c9488f270a1a38f45939576a3ff42fc7e78f7110aa368aaebcde323da3de490392371f9e3dc442a8da2a24f42047b888551b454e5e5e09468aa93481c42a8da2aaeb437caba90df27ee1a04ac78f79240e) (ReplayFast.packedGroup 6 0x556ca6992831c72515ca9d93151f020d4493a90d8a8b75064a4c8f5ea833369c66f929f2832477299ad55b293a3f44a9293351add4a0e6a38d4327e655ac0c592cd0f5a3f5c6cb4c3398a24cb4850918d04da1be47f454e19fe63e4c6cf94e1186650cc9418f6e9867367ca7091391fe63e4c6198cab1d9a358cab5818b27f23db48128eb3274530ce7f98f93203655ac0c58ec924ea3acc9d14c37986e30cc8da5275a7f20c7c7b6916e9923359464852839fe655ac0c58e1319124a0c84f8b8d018e4b2401681d71d8d53867f98f931b3e3a5c89c8da719be351c6a190cb29c251cc94f941928024774a9d93f9217a49d47b68859002e3ea4a2d8f81204a45bc6b1831f243d54ee73683a1217a54ec00b4d9fa27241bc6cf91391b4e337cae9913928c9574ea4f8dab2a9641241368ff32ba64564a7855d399f6370400b8fa92ba63fcc7c9953f190633ec6e080171b9e337c7f98fe91ebe4a7cab5818b20de3d646d3958d21163cbc8ee8e6126b20e843e494cb280154fe8ac8f6e9b3f3e2ca3293d2a867406c49f88b52865574e90084b11ef234cc6988eb329da574a8accc831fe655ac0c58e1b25064b9a616cca7185951969fc8ee928ca45642b98d9f25894fe61138cfb1b81367e0d880a31ae551967b68d2f181a550472892c51c96183c6b98cfb1ac630940e691d4a17b33ec6e04c31a7463e2aa39d06f1f16534c9e95139a27251cc1e9920109623de48378cdf18623e2c8658da9253e3fccab58f931fd2041c37c826d231a3dc485090bd28ca3fccab581071a8e350c3c394891b3e36b4a0154659ede39b4a6993d32006213c60284271dc23deca0a90d51e4e519427e8b05271e395488790dd1d66179494c806720ca43fc52793f8a8cb48042588f7928ca4a5285ed20109623de4a3983d320de30c47c58da91fe63fa437c826d1ee23e4cab58d471a86500485e8c311b525004a3991391cda0e84a9f8ff31f263acc80a553fa40212c48378f8b1b523fcc7f486f904da4634a399139280254fc793956b1a8e350ca7a955d1fae3d5a85ecf6f29123f5c7ab8e25185e53d29fcce7b243d395627e90eea9a70d54a714d9fa40212c47bc9465252952266a38d43291154fe1d090d51dc2221c090912aa02b406c9e58ecd19563b24868831f22dd43465388f391ef61b848689064a79739ec6b193caabdb317c62e91ac986344e4a3983d3240212c47bc8d471a8630c47f98f932bda3dc413694cb280240549418f6f074254fc90084b11ef23dc41368da719be552cab5818b1b3e326c8248e1f1c2632249db81eb21ba530c94b8c3f295954fe7eb8f56a507351c6a18389280540566d38cdf2a9655ac0c58e8d1d12538c9d190491fea367c905827aa9973fcc90084b11ef257b47b8826d1b4e337caa58d471a86532c8248d9f1fae3d5a6cfd003001a3ce4836956b1b3e3acc80a4d9f8316320c96692e91bfa37ec0f590dd1dcf328cab954ed9a8e350ca7655ed9fe655ac0c58d471a86320c7eb8f570f5a4b9497481eb21bb313c626829a986351cc1e9955b22723a3474494e318620f4caad8fdb21ba320caf650dda1ba3f6c0c583d32ab6351c6a18c4d189e3b9c6868ecb1b3e42848c6826d0df23fa46258cfb29c6318c62e8c5f189e31347ed891103160f4caad928319124edca9f94d1289a534c17881eb1caa4fe485e829b1e464e3c1f28e36a507343471c8cfb0a9a3a3474494e3293e26c4732900314da0034427905b20da420c98a944d22b63ab4a258e5506ba15cc9fc926b2b224a0c6408c3f260d3b9e6418ee725220a6c9728f5a98633e4c6418c31189e3134a1d938b1d2e46bc6a38d4304f616e49188dcd2416366414d51af9fea3ac47d594732272400c427800d24da3ce483691d11dc244e4a3983d31a8e350c67d8e3922b646bc98a4ff5989626c29c5d55b2a4a527c70992cd215226249c594e31fea3f447d194d127e53fd663092c8a717490c2558183293e50ec7e88c4d189e463c996955b2156330c7d193f3074233eca7e94d327f652f49c58b05205a4e247fa50ab9c3e42aaa1acd0d286a46129eccd0d2309373677390dc9baf34346eb4f739ee643727a6cd0d1d3a3d343838dcd1b6e32047c98fdb20364f6486d8fd7247208046a68cab1c523b249888eb312ce1eb47b786a516f624fc9518bc123023d946219187127e2dec3528dcd1b6e39ac9ee88631e823bdc9e6839d000e30147ac916f1e2240c48708f85111a4baa8c3d1871f0a43849a78e6727a636d29a7cdb71da23c44953934e9ecb46049518bc11e9a1c1c7c993d921b632047ed82011a9a38a498889671ede406c6558ec9127e3f5c5bd86a50f5a3acc71092391bda37346db91871f0a1f148e0868f1eca39ac9ee88631e823bdc9e68007180a3d648188f109ecb2f046db8ed11e224a9c9a78e071cce46dc9e98c471b694fee68693faa3bf34343e88f8525424a3a99fcd0d21b5365e6cb90dca31f4cfc8c75351a6a2477a865d0cb1ec935ce6868d72a33b34348ce51a19a1a46828cfcd0d233d487e686921e9ba334348ed51779a1a3d327e8cfd1231d4cb66868d9ea40334346e64c3199063e4ca92818b259a37f46a392911eb630bca32944cabdb3134627818b2bda50eca718c311d66070c0f5829b27da30fc6ff8355293e400ca569201001930c60c592cd1bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337c7f7938d231a3d7caa5826d283241229c6d20109623fbc9c654999fa25424a269499290e5462a4ccda719be477494f8f5f266a5262a8cd44d04a6313ca718c4d18be3174631926b053554266d38cdf1ade5424a8c544b9216367c5d594dd001a109c7748ff92106485c541944b25c6242ca7f86f904da4634850920109623de46cf94931ee22eaca6e800d1e720c7c8b78eb3048e4cd4628932ca5c7467c68392e2a66b51346a38d431fe655ac7c98f6f266a3f5c7ab54ff92162eac6cf94dd109e109c90b8ee915060034841944b1a0e4b8ca26949329fe556ca5e8253285230149288f391d62315ca6b90d92762425418f916f1d66091c8718fd1289a3ab409090b3160a54346f2905f137e0fa46e1861f23f647a4a478ec4a1c74c54a8190e322d14b8e6b692e29dbb28a476e912aa9ff369c66f8ff32ad63e4c7f48f5f253e4774155890b1b3e538c5d594dd001a420ca258f3920da524c75892010962535c62e915b06ba45bc75982471ede3874a7f8e1d29c6317408382ab289a4804258948709ca437482e944f252637a4810812119b953fe7dc94ff240212c4a6a54ffa2863aac1af94fea89b367ca4e920109623de46d38cdf289a41c494a8ff304da55ac7c986f90556552c7f48f5f253e341c9f894d728165004485945728ca50648ee904929265394a6e9297073a0034836915b06ba45bc1238f6f09ca387482e94d59bd23794a6a8cdca8cb5274a268ff3240212c47bc929504da369c66f954b1f26367c73489ad219a5194a89904929a6500282fcc4f271e0cd4582905f18920a6c0838c6d0bca40fa636c3352aba2c1482f8c932566325c103550ba40212c47bc8f712a155276683949ca9b73dcca0094daa93b52746368cfd1b3e334c82d8e69135a3d248278859002e483c6e782e91c72543c9a390c2a0b7538c82d94191ebe527ca2b94d0a93f0d547b9505ba0b64f4ca4f8f5f1fe6319c63c8f92a0b7367c636905b2a825372a77c52d29dd52763ed8c6c9ee7351c7b9536b92ce4daa7b9cf7328025272636cd0727e13656a6e8c39a08630e2a6dcf5f2832527a85ecedb21795416a7b930a99bb367c73194d71cde38fc66e92ff25fa3e5477490d929ba41ec6ba82dd2a09502e68393f11b4e337caa58d9f19a61be47f48f5f18ce534ca05904898cf369c66f8c66a8e713945b690749eab385c9644da9973a4ae2a6bcd0719f64fc2affcded2bfd31e6a00951329a1543e67d8d9f1cd226b4a879358a66b38946174fb39b3e39a42a28fb2a8cf4d547f4932d28cd367e6cf8c779a0e4fc26cfcd9f0a8a31dc99a8c7929ae36a47f9956b031648042588f7920de351c6a19297252a09b47eb86f91eae3fa464d8f8b25ca3d5263bcd471a8636a499a8ca71fae3d5a99acda91b3e3fcc48594010dd2535c7c9901b2ad62c442a68ea3240212c47bc906f1b4e337c99a8c7719063e2c86594731fd24a7ca6d946f0df247741369003231a4a547b8884f1fde3b846ca8f2721aa38ec7b7951b0f0e31b46d98ecd1d92558c8d253359b52351c6a1933529ae36a47f9956b031648042588f7920de37346d48d9f1fe6242ca0086e929ae3e4c80d8da719be552cab5854d132e30cc751920109623de4a71906f22b236a46cf890b28021ba4a6b8ff32ad60cd4488854d1f263f447519201096241bc6d38cdf040231d4a769489193a3e2c86594731ede3fa494f94db1cce52e487986f923ba39447e5826d21aa213c8c691d11fde3c9ca0a85bf29063fec27090dd1bd2310454a931527fa34fc6598ec698eb08046d48ff32ad6062c7c9906f2aba52546fe8e251ede31d46d48d9f121650047f9956b240212c46d38cdf1e4e508c0c592cca847432ca39929f29b6399c879942323b931d68c6826d0df23fa49668f8aa2b33dc47dc826d1fde1be48248fe928de3d7c7c5929f29b645648ee8f6f1cca400c879884f1f96474486a8f270b7e30242708c75188230fc71c8c5f18c2437498a81eb1a7e09046b681731d91373694b929504da1be47f48f8b25ca53b47aa53359fae3d5a6cac5bf1b293d567aa90dca9af1f6c6cf4da99866367c6d4949f1d46369c66f87db0a8a1ba4a26955b297a320ca6b93351a8e37f46e68f5f293a3f44a928d6f185e4daa6e6ce191c1a386c6fd8e071bfa41bc7ac8da719be4a7c62891dd265a42848c6826d0df23cc483d884f1dc23734a718dfb2ad64fb486e81eb152a57b26e6d5251fa2373430f904721aa4fec582868b1caa16fca705335a66a3d7c94f8c5129b647749968e6521de55acacc8f93031651bc8de92cb1ca207ac42790dd1dc24fb49c78c3f2a6a37fc9fd94ad19f643546549315013a3f9a877ce652a4a3f44966818b2486187cab084ab109e43bc7b18ee127f61e1ca5254d78fb6320c2a2955b289a242c74494e329ae4a0c7ed8dfb1c32062c9f68ff521ba50fc13d54e19ff647a41f44dcd9906351c6a1818b27da373486e4c339b3e41bca698c331f16384c64494e112161514941955aa9c3242ca004c33a9a630cc48594009b3f367ca70945b19f6367ca708da91912384c89c8d471a863704606801724a654ec6e080171f5230347798d331a8e34c46a193d7209a36bc3e48a771d664fec6cb8d351a62359453794d327e63764ab58f931d9a3dbc01694449b2f5134a6993f32ad655747eb8d96aa77) (q (ReplayFast.packedGroup 6 0x3f448238a85231e384c8478ec51f26144cade9299251e39ec6dc84b11d7a48147369507074243fc79d9062aa0f264430f85651fa25084a83535b9b3e062c7ed91271ef2060cb028fcf231a3dc42e18b872a0e28a42b28f27205a4a52828d0a913124142831cd9f1ac63de40c58fdb224e42a403a90251e062e1c48592971ee23ee4ad68fef248731549fb52059c2632249428063215201d44c48a85240a47ec0c5918f2486060cadc910320c6291cafa92c906aa31749ad8f731ade46ec3d68d9929c6524c63e931f1c5a38a46ef8f892299524e9428063150a48148fd818b231e060c7a294e91bbe45346528f8992d23e2465f90069adf490c42a91baa9c7490c25590a9132a3eec81f85a722a13dce8c7802d03ae401a9e7d07327ed50be7838f36995b32b4a8d8fdb27b143666478c950bf150c6a1a8caf995a32bca1853138a762f3c92e546999160e2470d92ccabb71bfcaed53559ac606c481253a9a39a3bcc74f8978ab63295c19f95b098ef31dc9d48f6f26aa4f6299fd2071a823d5c99f8ecb25314a4629d8dd11ac606c48b64c93979e0e1c93950ab990a3a5c8554def9bfa55eaa58cc512961540e62b9502a0131a048b050cd9cd24332a0dceb12835523e656948ea45f38f46b1922ea91b0b74a46531d9906386498e4eeb99fe136477554c39d62530a878ce8d21e133166568cc4a1a70b0486950bb9d123adc85d54a787de529a9d3cc3b274d4e56646868f272953ee712820129f54cce642933298a7402462953259bde4c92981cdef2605311e6239320a62f340c98b4cf999f24ad274fccf91d3d4ace64992b29bbf324c6ef4f9398ee3e4c94852999f261c1a859d29921654bb673092eca8f73fa4a3d54ad990652b2777ceb11ddd3b762e98edca1a30d8486853cb916a4f2aa73c46d29cd53f675894fca01f33ec8074f7780fe3dda648c7db192154061dd95009ca739f472954c992a25322ae1ce392b85573e67f95cea3b734348ed515d99f645729f7ce5f27dd4c166869304a19f093c86754e990aa53a2839cc8720e53e6e74e8f9a98ab30f462a552b987a54aa9d0cc8927414e0673093809e07223478153d5990a4f526dec52d1b79580e61d9602a6db4db47ef5547916a551a99ecc4d26794ede64493b6a1bf437ca3451719b3e1f2449f91711ac20c7c8b786c314e247647bd92c0a2e3367c73687c9127e4d1c8b8931320714b063529064a2e324fc13f820922e236148325347927e2dec35291711e7641927f1c7ad185d4fe69038fdf2ad6062c6a48d451c363f5c7ab838925cd483e868916e9f63371c37c8fe91d9e336c6688c83190e3e2ca07918b23114dd67ef9375217d334e6e386f91fd24d2c8ee951f1f16462a86aceb32075553e90c921f1cf64bc2680cd011a063b029d6ce3909b24eb2805d17720164cfa7d9d1770e0e3b347c94db98c3e463c7de54d789623c9a7eaceb71fa931de8029207a40e367e6cf8c76a93b1a4c6d4506f980a3dec87f54199c2e075c8474d9f9b3e50644d68e6920de367ca0c89ad293a535c71c8db910c63d0477b8fb31dc2474498a839d002e091caa790d522ae34fc1ae8d6322d93ecea0c8e3929ae341c7378d9f135a3ecc7348e3f19a6218c21a8fc51dee3ec498a920f1dda485c4e0841b002e4fe47f193592186455c9a38b5f0ae60d741fc92c1207a475404e84c50bf643648eb83cf1ff936e6a6b8e6f1b3e50644d68e3f1b724ae4a178727181a47540d593cea0df242c86693f9165e2abc6b95457a07a42daa0ccd9f2832515c8378f5f1ee63f44a718d6f020e1d849e98e6329265374a85800d109e30142138fc51e72420c8e88f7b1fc64e34a258ff31f263fa437c826d231a428468394290f0e52246a354299ede091ca1492b71b8a28dc22e916d1ac6487ca26949d1cae39fc69f8cdca89b43fc8848eab149e485ca2684fd189e480496092991ffa288c15b8eb9221e45ec32c8c450cda0a6a6a3d44d1a8e350c6d69402a0df5064a2b944d1b3e41bc7ac8da719be4a7c6288c6723ba50049f994db265a55ac7c98e632926537485081072ab600348c694871f8a420c13690dd0df23f8ca5e8b61152a46b4a268d9f1d66091ca2784e51edd46b6a1492b71e5e3a3c8d65457a8ae3dcca71954127a5515e7af8c6727e6536ca378f92a9c70d54a715419a8ae5062a25cc51265a42848c6826d0df23fa2a0cd4191ebe242ca259107266a4b8c7e895090a9a2e346cf94ff27a63d0477294b71eda52647f486f904da3e4c80d8c85121653fc7a094291b8a4f54a268d9f240212c47bc86c314e23db492a8f7b27f21fbc7b8825328ce3fa437c826d231a3e4ca4e8c85121653fc7728f41289a367c90084b1063e36cca388dc527aa00b47b78e6b202a4adc43a86891e4e456c620951ca8cf3744764946720363b246428d9f1b8a4f540eb8f6f1cd639ec4de8f212211519e0eb8f6f1cd64f2aa4cd3f90fde526473592b70d12535c8ad54999fe6556c7e88d4729324daca3354199216512c883933525c63f44a84944d240212c47bc8da719be4a7ca0c91dd2a96412413695191b3e1fbc85e9000aa333dc4a439518a35b10948d654299b3e4f9672e93e4a9ff0e74812916f1ac60c7c8cf52e39b3e48042588f791b4e337c7598693048e52647b8950b04da3d7ca0c90492a954cd690084b11b4e) (ReplayFast.packedGroup 6 0x495c538929919ba27341b9928f1fde54f4a535201a81e1f6c900938d09623de494a87db19fe3a748a89383292d45469038fdb0fb6341c94c8fd1251e4544a9e892b20a63a8469d5201a402463c1aa87871baa41548a08cbd24cd4806947953d1256414c9e28d3a99bb055c2b58f1ca89b367c903938d09623de47ed9127206e4a5486f8ed3253a342c68491d310c63dfc37c8fe91ebe495c6df8c85253e462494c8fd10c3e51eca448ea313221f6c947940f126256dc8179424a91329c47ed95891f25351e6858d0924514dce45a9372a8533f4405194b49f1f353c6a88d651fa23e3c80b90570c1e0e747fc92c49f1f33fc26c8f8f11d221aa850c67b1e093fce9ad93a2a0173b2c80553e1a7c2481a765d2071d964f82a25d2071fb631bc94c8f56a71b3f6c8c793d8aa173e2c94e8ed321bd4cf694f933c9f13477486f514d9b3e0d448a6912b0dfe4f6c370514d99f60d4489586e120da37029bcd379240d377e6cf8f7ea927334466d940f1d9d3dce7eb8ecb22ed56f642481c519f24592792cd9f1f9e552caf450a9996a405c7e84db99b3e26446b28aaf0aca4c2479c9271204a35546124c31a6b626b46184fe59c822164113921f1ce23a047f2535b9b3e481c0c58fdb1fa24d6c65a9017224e463c9ec84b11ef23dfc37c8fe91b724a6485489890c3e2a14a0c90471e4a56f4947910320c63dcc2b5835126fd3dce9038d9f03163f6c8938db90c3e3f449ad90a913125064823918f27b212c47bc8f7f0df23fa488190631e4a508494c8a852b7a4a3c75e8cb5202e39ec03a8f73240e062c7ed8fd126b632d480b8f251ac64a64542918f2b7a4a3c75e861f21522624a0c90471cf619841a8931a9ee743fc1d091bb1e1f358c787835127d654dc7519592a9373d7c94f91dd1b764fdca4d929d121636fc7c592d3a5a63caa792d207190a4d6c09d90a913124b3c8478e151c0e062c7ed8fd1196a405c30f9419208e36e494c83550ad64a3c1a8937eaa0f367c71c93db28c64d62880cf5f253e47746dd929d2202437a9bfcd9f059639ec7ed918f27b212c47bc8f7f0df23fa489394212376551c1d0941ca6b7367c903818b1fb6463c9ec84b11ef23dfc37c8fe91b724a647e89127215226245428fdd200e4d6c9bf90632a0e3ab465d93d5127e5084a1683550ad646ec94783a129c64fdc86f8cfb11563c926b7c86120c9538e6cf8fe91da64a747ac8f8b1e5e050c8328861000e4f6c7b48aa126b1541e6cf920703163f6c8c793d909623de47bf86f91fd2449c6dc935b26fe418c7e88fdd253224fca10950706aa15ac94791bb07420c7c7c986a520ca21847e28f3927ba45bc7c5890b29c5541e9038d9f03164dfca108fdb1fa23f7449f90a91312463c5429007190a291ca8391271b724d6c9ec84b11ef23dfc37c8fe920c63d7c94f9299030647a4afe942d1a7a56f46fd928f1ade367c903818b1fb64a64542918f21522624a1695bd251e32145238d3d26fe3f447ee91271b724d6c9ec84b11ef23dfc37c8fe91e1e0e847c98d9f284224fc7ed918f27b212c47bc8f7f0df23f44893861f0d4a2dec83288610cc23f1479c916f121651ec94e93cd1da63dcc5e04d6f9ade367c903818b1fb64a64542918f21522624a1695bd251e32145238d3d26fe50847e88fdd127e449c9ec84b11ef23dfc37c80750c3e0e8418f8f930d4a41944308fc51e7251ec8b7929d1d46242c76993eb27ed35be8ee8dbb267a341494e90df231a3d647c58f2f1e56050c7e28f4110c20e748849065289239fc75585c3201a35baa71d29d1da64fda8ddcf5f253e47746dd93f7253a437c67d90d31f1535be7fd8f269ee730ec9fb4f0f9b3e3d7c94f91dd1b764cf4682929d187630fc86f92951f163c3c9fb54219fb6144c7c95243a3ba4fdaaf8d5f12539541e6fe8cb725914dfe642818b231e2a147e890a91312187c66190471c2e4dfc63092c8a49f3ea492785a3222d548e5e090dea0c739b473590ab9b763e2c94e535ba15226248814ebf9bd6378c8f954278a264d1a6dccdb9284e2f0486f5427a40e062c7ed8e1319124a647e894271b3e062c7ed918f27b212c47bc8f7f0df23fa47af8ebea84f4a3c1aa9426a40b0b2c73d8e6d0742561a637cfdb1a823e4a75fcd9f03163f6c893954b1b72313c8548989253e3f3c6848c4d1d7e57d46cf8d0b03163f6c8938db91782342492b801727b627046ce918d189a46247098c89231e4f642588f791fa242a44c48a8518c228bc62f8c5d0ad64b2499e90b1198639b41d08cfb26b2242c1e9915b1ee202e40f58c6f1fdd36e69038d9f1b72062c7ed9127215201d48c7861f20a23f447ee920527b24a642588f7926b64a3c855953d20c6548c1d08f9316f61a9428990652a0e21847b88f392b5a490c8b750639c2632248548989148e4b229f0d29927c23e4a921cf791f7222344c8890b1fde490c94b5507970e45c29adce1319120d54a1350ab9b3e062c6dc90510c3e3f6c7e88f932156548c2899127231e4f642588f791efe1be47f48f5f253e481485489892b66440c68291dd21be3dc49fb83870b862e1c67d9532a157384c85550519ada3f747e84db9a40e384c64490a91312062c8c78fdb0c3e2a1465594190276423c9028db920a256f42588fd11d8a411c94c928f26b6481c0c5861f21522624a0c8fdb1956))) (q (q (ReplayFast.packedGroup 6 0x262493f8e1722823894a2554b79b3e4e342588f791efe1be47f48f8b296e5422ae1ced31b76570c9fb4cc58ba247a40be91fb12fa3312afdd38d09623f4430f8ead09b22c9c7628f271c5610ac6f395faa4033f447d1888124663a82871d207271a12c47bc9295231a51345e08fdb2532449caa590e31ee248049fb8c3b248224ac5938df7251d4906a269241240e51345e0938d09623de48718f711fb6449caa5920127ee055c61d8c87252a33fc8c692991fa24b5cac2960520e6372ca628e39251e3a8c7f7892b1aca1d44a9e91f525f5490691b8723271a12c47bc9295240255a49e48fc51c7233fc97d4df79e4e41cc7a28bbeaad3367ca268bc11fb6449caa593f718764e34258918f2c0a55a49cb54379c7251ac9e45201a40e4e342588f791fb64a5467f944d25324804a26938d09623de494a895321c63dc47ed9127178250dca26918d271a12c47bc929512a637dc8718f711fb6449c67f8bc11fa2187c75684d9164e3b147938e2b08561a2c80c8b150eca022c9208fa7289a2f04aa08de118fa4ca4a254fa7a46e429c86996051c0e049c7d35437ab8658140939437246e3b647c95201a51e0eec7f582271eda4802871cc6f1fb64e342588f79252a51347c98bcf21c6481ca268fdb1f260e1c94c8f57224e552c9c684b11ef24a5467f918d17823f4430f950d1b3e3f6c893938d09623de494a918d289a2f048c78e892b66563c79f8de71e1a3c9a79fcd9f240e3f6c9c684b11ef24a548c79127289a2f04ad98e892b1e30ec8c69299240641cc9478f0d2b9e3c9c3f382232bc642faa86d3f712a61bfc2eb909b181a37dca868d9f240e175c67f86ff2136005c7d48dcf1dca30347ed92991eae2f049c684b11fa2449c30f95c31e1a4eb479f8ead12563c9c7629047251e088c7168ca517ae0e2499891c4aa1b581470c95671e4e088c716950d18fa417c9038deb15b248c499490e723c1417e82e8eab06be54cc3999046aa1b481ca268bc11c32254c7ed8f93179e4a647ab938d09623de494a918d0446578c8f690bf11a645f482e89d521f9438e91b8dad0be63cdc77b81852911425675194889bef2f049c684b11fb6449c6f18de72c0a3c9c59395c2a40751345e08c3b190622045df8c7f246247b46fb9202a763481ca268bc1271a12c47ed92991f263d5c06588551fde47b45df94c4a17b33f477d4ed985820be477e8ed9280940062f98f36aa332c6c955536b9b3e4e342588f791efe1be47ed91271c2a382caf8d5f11b75582e6b5876b2c153c860c28d65063e3c4a80ad2071fb64a647e88ebd1f464a3c5c3831f22dd359e6b392aa9b674dcca2690eb1cd63cac7a0839d1fb645b429d8f92a6e74dcc7e8546792ce512a9dfcb2d277e52baa4cc90b2bb152de6cf938d09623de47bf86f91fd23d647c58f112a823dc47e754ff90aa512aa84d35b1c264b32971c2cb2a6d45c66cf94211fb64e342588f791efe1be47f48fd1224e36ec83187c922e24cd69e59016a20f06147ed8f392b123e4aaa0c7ad289546b60509140a97b1f6cac450dd9fa2187ca25955b2842411aaadc0a115aa38948a0532d9c32320c96654db9aca50a475253f39d663f4430f8d6528523a94733904722ff0e24a254ccb9d3e29ba99dcfd10f121c2c80b50619ad239f483050eb9fb62b847c94ea5863e4b6c814916c9e0f4f74783916c99bf3d048cd5361a4d2497c13e886b0e9e3a7aa00c1852b1151366cf944d271a12c47bc8cdd252a3f6c7e891271a16342486f93db19fe495c958800d2802367c9b08fdb224e4e342588f791efe1be47f48cdf2a16369c7ac944d21be4ac466e9295231a3d7c94f8c4f1d4a47729b0d2071b3e3f6c893938d09623de47bf86f91fd2337ca85944d21be4ac46d38f591a16342492b801727b600344e087351ebe337494a8cff231a313494f9189189e463c7b893611b3e3f6c8938d0b1a1243ac3de93db001a495c67f8fd1280238ca9b0d3612b1e477499d915719963cf48bf8fef1d0e314c7978a85152a2fa40fd9208a6c3341c7328e391e7a4d82a00ce392b4a4bf426c901699bf367c9c684b11ef23f6c893944d21be4ac46858d0927b600348c88cdd252a33fc7378fd11c7e398c83d90430c46405c6b58d2ca89b367c9c684b11ef23f6c8938f7f0df23fa4a268cdf2a15319e2d2944aa06f089c7b685d71fb656247c9544da6b64e8c759944c99bf337c9c684b11ef2337494a9403073a40dc7b88dad030a562266fcfdb1f25351e6cf8d469b4f3f6c893929d1da6437aa01cd9f1fb6449c6848d0b245136b67ed81dd1f25350e17c8f92a77332149ad93b8988b3e4c8bdc6a5202d499e9038fdb25323f4475e8fa319864a3c6b2899128424092750c3552859525e62391f2a2a33f4430f8eb32842411c8a08e25289533766cf8fdb224e336461595ad2bbd48064858fdb1fa254f49c684b11ef24a546b291730a763e4a81bcd9f240e32147ed9127271a12c47bc8f7f0df23fa47af929f23124a647e8861f1a16342468390df27b636fc92b91d3206e3b4c20586e1002e29c44318a47252a4a7475b8d6528f651347599421208e330c964817d076a2624922928d24fe02d49008d9f240e187c7ed91271a1634248e988631fa2437c769929d271a12c47bc8f7f0df251ec6428a47289a508466192c9076a421481b9295231a) (ReplayFast.packedGroup 6 0x552c74b938d09623de48c78f171e1234149cb9296a77f49e482e51719b3e481ca268bc1271a12c47bc8fdb25323f448b88fcf210232149df8dad277a56cc7d18cc3246e4a3c8758e6b27363d041ce9267252e2e1c2e19015266936b66cf917121024d6c7ed9127289a2f04ad68fcf27ee254c67d8dad1bd2378c68290a7115648dc8ab90e7002e57ac85f4dada40e367c7ed9127289a45c4ad693f719f6254c9df8fcf1e223d6494e9081148e4d6c94c8fd11b5a48dc6338d9f22e242047e78dad246e384c9ad8e1f289a2f046f588ab2746439c682944b22063274a4b4c6798ce367c7ed91711f9e449ca268bc12b5a4fdc8408dad246e384c67d8953148e32149ad8e1f1bd6455c1138f6d27ce499c96490e702fa17444c48c471bde38129f3cd9f1fb6449ca2691712b5a4fdc4a98fcf1e223d648f8938d09623de467d9157002e373c42c90811b5a48dc70993bf253a291c642935b252e41c40808f2727ce367c7ed91712102513451791292bf23e4a9f3cd052a1a38e4ace8efb217e3acca8b4c67a51e3e8c1aa8ea102fa0ed492291f9251a02d46338d9f240e45c48408fdb1fa24a649478fa31d4217441da817d277e4d6ca268bc127ce4a2c70c8c83259a439c6f18c1f18e24f046f08c7b264255ec8f94c679a0a543471c8ead22ae005c6e7959d217e2baca8b8c671d4e3f4430f8eab26b242dc7368e8b208e1e6c6d04ea79baa41ac1a78ea311213bee6cf82271eda30347ed8fd1224e187c7568351202e3b1480a8e2b259217448f78c8126e147c671e8121201d36b69038fdb271a12c47bc8cfb289a254c9df92990e460b046d68d9f22e251348538d0505824e342588cfb12a64efc7e8861f23e20284097904727323bdc00b909b1df63c9c6cf91711f9e4204a2690a71a0a440c4c49279145e385471f8e6f1fa2187c7538e3d2502367c8b89081289a429c68291030ba205f470a82c1271a33ec4a98e1f178237ac7e8861f1d2639746238eff23e63f1477b8e0910c2005c84d8ea3197a028482390eb2ad132f66cf917121023f447d19103248a02d42e891eb02fa28bc62b92dd197a3752940d0bf0ca6423405090471cd64e6473f8db310c53bee7dc85d720e147c66cf917121023f447d18fcf289a429c6829103248a02d44c49279145e38541608cfb12a642343298c69217e415472e8ea323e23bfa6d6d28f2a02455c94b80171b5a3bdca024db3a62e475aab4ceab17a644ec1ba90fca77f481c6cf8fdb224e45c47e79081190a51345e095ad25323f447d39237277e367c8b88fcf289a2f048408c851f4e48dc7ed91272b5a4e34258956920e236cc0908d171e4e379c77d8d9f289a2f046f3842b22e2420461d92812b713bee9fb8efb21a6341472e90cf217d36ce6cf956920e245c47e7944d210232147d392370e463f6c8938f111eb24a74ad6938d09623f446d98bc11bc6440c9f383b5127a421479391251c7a4fdc4a982c1201d36ce682950d286e4ef46958db319854efe9478fa306aa4ef49fb90a7277e3412ab4cd9f22e23f3ca269081190a3e9c91b872319fe24aca1b956924ff0b04a804fa7aa8254228b8cd9f240e4e342588f791efe3f6c94c918d252a438c82491711b3e481c7ed8fd11f464e342588f79224e3e9c1aa942d131249fc94e9331252a33fc8c6944d1efe1be494c861f030a35949d3944d17824e342588fd10c3e13645938ec51e4e379c662822328954e9e9d3938d09623de494a8d65030a33fc8c6944d17823f6c94c8fd11966405c18f9489240e35940c28de7198a3a64111886b1eae23a44f095a2a9133c9c1a1886b11d23db479088db1f254e9e76293a71e4e52246cf8d651fa23e8c9c684b11ef23dfc37c861f061623a47a08f6d28f6441c7ed8a3922a256247c95107a08e50849b99024a91321ac3b58f931eae0e1c46d8e2d2b12522498986c31dee3ae4aa3947b2402411a8b8d28f22e2481c7ed9299251e361c883517198de3f6c7e88f93125633fc6b2953d132214ec8b986c323963bcc43595671ce9361e7ed88db1f25441e9038a871256387c67f944d178237ac9c684b11fb64a647e8861f1aca54f48839489204a2064361827f239a3bcc776886b0d821dac1a18e9f1f263d5c79382e1029a1d449898de71c5a458c6c38497202e3f74a9b904725ea385ca0c8e93292f05f4a4b85d0a40328e471853a799fe38f41a18e8326c256c27d3cd9f26623f6c7e8938d09623de494a8cff231a51348938ed31f4e4e9c900944d224a2f029d3c5f7289a2f049d38c3b24023f6c7e8861f1b764fac7519171208e3ddc5e78f929eef51349c684b1168e3fbc0a682e11fb635940d18f771fa23e8c2fb942d2466055c523944d0ac220848d892411d163acc92c90949eef43f45d78f771f253e9e9fb89530bae576c60682271eda3e9c7e88fa31c2a52bc4c4927f1b3e089c7b68c0d271a12c47bc92950bae3f6c7e891271aca40dc9b88eb321ba3f727d3d5c309b2405c6b29370a6634e342588f79252a46347b892011fb63f447d18c85289a2f048938355285a17448f495fb26623f4430f8fa71bee1e1c96b4df79fa23e8c30f92411bee411a998d4b7253a3cfca8693bf9bc64efa79fd44d178230ec0ab89cd1b95543676993f712a6570a7d3cfd10c3e519c96bd0471bef35946d952dda31e4b749dd9006a483)) (q (ReplayFast.packedGroup 6 0x481caa98fdb25323a6422591371b463d5a8b8cf591b4d438e6cf8fdb224e4e342588f791efe1be47f48f5f253e4cb47c453f39ad64c6aaa9cd9f2aa63a8c9f98fdb21c6320c8b8944d1782449c9c684b11ef256149038d9f2aa64fcc8b88fdb253230e494790e31d2e4e342589127231e0e6cac78cff2a59561694a8fcf2b5a4fdc61d8f292b0a55c494b8e191c1a341485f8e392b55554e9038d9f27e645c47ed929918724a3c8718e97271a12c4893918f2aa6563c67f892b2a59554e903938d09623de494a91711fb64a6461c928f2aa63f4463f800d1e7246ac6c393e8a357481c6cf938d09623de494a8c7f001a49a467c8c051b9e420c79c8fdb253230e49479171224e3f3ca268bc127e656b49fb8c3b21c641c4aa98c8323564a5cb0295851cca541ca6282871fde3c9c17093c50ea245946f38d61276131fe9038d9f289a2f049f98fdb224e56b49fb8c3b21c645c494c8c39251e554c6418fd12ac2400c7038d0518fe44929f4d16f26aa0c7c80b53f3a40e3f6c94c8c39251e513467d93f312163faa9f9d20719f63f6c94c8c39251e45c4aa98fd1181a089c7748e51258a3934307931506a2405a61ccd9f271a12c47bc8c3919f6438c8b8944d17824fcc75995412852570c7e793e9252e1bfc2a28ef92a62341485f8de3024e52a29f9d0e3271a12c47bc8fdb224e4fcc542928523f21cac856818323d24e342588f79187233eca26918d252a1f6c7c786ff1ee23fac61c87db1aca45c4a148cfb289a2f0442c8c0d044e48547798f6d2bf6480c3604f8fa71a12c47bc929518721f6c6b291712852463467d944d12a62f0485d8efd1b0e30347b891cb1de657ec7c79578ab87254c94a8f710dfe42ea9f9d32d2a2e4fcc94a95c3253a3d646cf944d21c6545c9c684b11ef230e467d8c8322e23dfc37c8fd10c3e3cc4797953119c64ceca3692ccab8730e467d944d12a63a248b88fd11b76570c45584d91ba6183c80b53f39b3e30e48b8944d1f9e341485f88ab1c72537a856cd9f22e230e47ed91271f9e4e342588f7919f651344a990e328524fa48568d9f17824fcc006906d22ae22ac6828de31c3252d29f9cd9f200639446828e071bc652d2856d2970dfe151477c95311a0a42fc09390aca96b2cb482e53e9a2e250a461c8fdb19f651344a98d650fb63e4c8ad853b27d1480ea538e9e9873367c61c90e3190645c47ed938d09623de47e8912724063b4cad6929d252a38e467f8f59296a00344278f39275a4c5480b93f31b5a4b349c684b11ef24a548b8918d289a2f040c191e920ae0614afd8f70a4074fdc903944d178230ec8718fdb253224c4a6795711bf6480a6d6cd9f21c645c4a26938d09623de47bf86f91fa2187c70d8e0d208e3cbc1fa87e702865232901cc6f24063d5a61ccd9f21c6320c8b88e97289a2f049c684b11ef23f6c893918f2b1e4a54ad68d0527ee386461d8c7f279d4ceea2683f522e2396c7ed933b258e3014885914512b23e4aaa9d5531fa1438e6cf920722e23f6c9c684b11ef23dfc37c8fe925323f4489390e31f9e4a5461c92071b3e4e342588f7921c63f3c94a918d22e251345e08c1f1fb6449c7bf86f91fd23d7c94f92991fa2187c73187231b5a3f1479c92b7257a3c2475990eb1ee2411c9cb944d1782463c3c38f3f1bc6387462b905d0a162b644699279246a47ac4a692dd17ae2b5480352dd824e387483e91411c464b7279fcd9f0f0e51345e08c1f1fb6449c9c684b11ef23dfc37c8fe91ebe4a7c9e18c87139a3cfc03a927b29fe3eea9cbd28f272e481c7ed9299251e51345e0938d0962378c2728e1d18ae365482e884f15b2234cab3923523d247ac793842b1c4e41f478c8ffaa72f4f0c6ca8c3b109e559c7938f45177e53147f78bab294d36b68b89429001a53748b84c399f163b4494e8ed318724a3c6d68d9f271a12c47bc929519fe46348b88e97289a2f047bf86f91fb63f44893918f0c3e3a346f19397024e254ca6d944d271a12c47bc929519fe003483687db1fd5536e79e94db1e5e39347038e670ca6254482380a1211a142c469927923f63fdc8f4894d1fde204c8ad8c0d2ace4c547938ead09b2389c87c8ec525662f5c8fb54dba2e255847e84dad9b763994a5a884f275a405c6d68d9f1fb6449c9c684b11ef24a54a5a800d22e239946028dcf2a0e3aac67f8e39109e4c5430f8fd1275a3b1480b918d2ace3c9c9288f39289a3dfc37c904717ae536c7088f2f07ea1f9cace948d034602f47a154db9c564e342588f79252a45c4a268bc129b6415c7598d870fb645047b893f7111e30ec7a24dada842536aa5ad1711fa2400cad294b49873367c7698cff22e23a5ca268fdb271a12c47e89127231e24aca968dbb272e254c1dd915b181a089c98a8ee91c9a30e4728552da2e23f447328e392a5a4c54307884f202e180c7284f1999764b7a6cad1711cc636547e850e39b3e45c4a268bc11fb6449c78892371eb2398c871957d1e3236b44318fc5138200349df934d224a202403a91f924f242b485f82dd20654efe6cf91711cc638fc697944d1fa2341471c90032b4a2a84ace9017262e35d48eb4dad9b3e3f6c8938f111eb245c491b8f1921c651343918e6317823f4430f8f17256e36b468290eb1bc6449482380751c3a13949df4dad9b3e48dc8b8944d1fb655f48718723224e) (ReplayFast.packedGroup 6 0x57c480a94b71f2645ec43095cd000d42be2e88c85148e51b2a5bd38d09623de4a5b55f1a71a12c47bc8f7f0df23f6c8938e6d1cc257c26e9d38d09623de41d085c3296f52dc7b88d04a9c73f449e5902521a2405a80acfdb25323f447d1928f0b862e1c9e5901721a240529b5c5d12206291c9b594e31fb64a646e990af251e2efc2e88c851a7a51b4703937f8742554c61e8fd127d63a8c9bf83a1063e483a9bfd3cb202d4daea718fdb2532374c857928f177e17446429127271a12c47bc8f7f0df23fa47af929f1fa2554c7c48dbb2c0a291cadb95af253a3f3ca36936b1ee23e2c78785c3208a405c0a19064a9c73f6c94c8dd3215e4a3c76e938d09623de47bf86f91fd217446429127148e34f4a368e0723764cd61d08fdb271a12c47bc8f7f0df23f44893933527ee538c80b835126fd4cd61d08fd112163e4499a50af8ba23f447d18ea09ba717447ed92991fa2374c2b58fdb0ba232147588a4728da42bc7c94dd3a51e3e8c750546d9fa2187c8238cc31ea93b769ad90e71fb617449998fd127aa330c7058edd1f2656dc85755cd9ed2541a857cfdb224e4e342588f791efe1be47f4906325324a3c8dd83a122f621840038f692a0d3b762e89102a2f70e847e8920522f64192a09cfdb271a12c47bc8f7f0df23fa47af8fd1224e2f0499e950b1f26504c7ed9127271a12c47bc8f7f0df23fa47af933d07422f04a8594210d4a419476e8860a827405c6b1920510c23ce4af34edd9f8a4c327c8c3a128423f6c48590d122de2dec7c95247a1664462995d1c72656491a866c90b219942ce7b48006aaf322ac4a98cfb22ad4c3673593dca87b399c96d556da39e3b84ab653b19322530aa74d5530cb2187c7e8933b20a23b147118ca928ce4444a25533ba152358c99d944aa64b4124b02533ba152519caa98fdb271a12c47bc8f7f0df23fa494c8fd1224e329c7128201263e3e4c2e889a928324cec6668ccf17824c9461f94e91d561e1c272857500524a3ca9e93b11fb63f4494c8787251e54f4014857509ca3aac9c684b11ef23dfc37c8fe9224e0be4a1e930d190e5814abc949aa7634ec47c58ed121664a747888e2f190e3b4c7e78f9127ee4634ab0890b1dba3c9a99dd55304023894a338ca7263e1744a0c888f1fb63e4c854938d09623de47bf86f91fd23d7c94c912722e24cecaa9944b0402519c65390a9187e504c85795cca67757ec65f90b31d561e1c27285750052320c947933d261a542a76ecff91db955e67319048abf750a47ed938d09623de47bf86f91fd23d7c8938e071c363874708950b267a0be461c8f591e5e18747c7d2b7215b3d041ce95e6a82733748c6938d096215d4a0990aca7633f6c9c684b11ef23dfc37c8fe9224e386c7088f8b1da24a747888f2f1b763f3c9d8918ca15b3f6c94c8787251e15d49c684b119ba46347938a291fa2449ca9e93db26114c968289467264a554ca33888f18fe512a992d325197e3894a255325aaa62f0432c8c3f28ce512c65390aeabcf0be429d916c98ff329c63f55cd9c4a31fc4478cbea95324ec8b65171a71a12c47bc8e2f22e132fe8a08cbf20753cd66f38f34a16750f47ed8fd125321e1c947953d005215d42728eab1ac6414485994b72952554c9c684b11ef23dfc7ed91272b9a4a7476995232bce554ca0c85d118fe512aaf3ce2f20923b4485f951715d6579c1b68b6d150a37cc8fc90c6a87b3f6c7e892990f0e4a3ca9e80290aea13947558d6320a2449c9c684b11ef23dfc37c8fe91ebe4a7c9868dbb23ba58147e7918d1e4e28a49f4884f110e3f6c893929d1eb23f4494c8787251e54f47559553271a12c47bc94dd225638bc485941927ee0ed484295aea61b38fc7e8953d1ac639a4986918d19ba2a849ac89c11f8a50f2986ce71271a12c479390fd1d0628a49f48e3b26164c340dd8e591a064c94028912ea9534e349d8918d1f9e5614a849236a763397c2588f2721fa4fa471d8051037644baae6d38d09623de47bf86f91fd23d647c58e2f1e5e4d6ca8b54b79d3a3f6c9c684b11ef23dfc8938dbb2c0a4a74a5b9048a1673f6c7e892990f0e4a3ca9e80290aea13947558d6320a24e342588f791efe1be47f49127216639948d58f911b761fac94e92852a2e3e2a859d5531fb64e3425891271ca2213c6028dcf27d23c9c859918d1f9e3c9466e92372c0a30fc32c8b99225e4b346f495cca7d33a0c514931a9f23554c7ed938d09623de47bf86f91fd23d7c8938e65235636ec99e8b6d253a3e2caf38aeb1be63e428d5d38d09623de47bf86f91fb6449c7328e5b2be131fe7128201263d56ae712844b263d55c63bb9054aa5b4e342588f791cce39ac7178ed0a08b21847e28fdb208a3e4a61ccfdb224e400c006884f1f8a3cac9e655c79b3e571a94dd29b240d4ac66cf92b09c5f367c717558f9b3e563aafbcd9f2bed57266cf95c8ab5b367cad655c19b3e5702ae2cd9f2b8934166cf8d049a23367c6884d539b3e354a9edcd9f27b548a66cf9228a4af367c92b50599b3e4162947d28f240d4dee9bd92069eff367c7bf51999b3e466281ccd9f207147666cf91d8a4e3367c938525b9b3e496a6a5cd9f1a9546466cf91909eaf3d5c90350e59b3e43928e9cd9f23a54d166cf8c95191e4d1482c4fcf9b3e3f3aac2cd9f21015136aa9938d09621f240b6900c9b47)))) (q (q (ReplayFast.packedGroup 6 0x3d7c94f8f891a0a36ec8c6929d1f163cac7e288611f2243fc43a94171e8a3c9aa09cc532672504c70993b8abe357c47be90eb282e3e9c8dd91032b4e0ed28ddd063237543ae7be8fd1198657c4a108ebd0c3e43acaa98f7d1fb63f4466195f128423af4893938d09623de47bf86f91fd23d7c94f8cb3195232ec80b90cf198247749fb890b21a20c7c8b750cfabe242bc7ed938d09623de47bf86f91fd2449c8678fdb224e39aca718e6b2aa630fca1091e5271a12c47bc918d1f223b749708f711d46264498354e3ab5a538c9fb50cf9f164a747698dbb27ee440ca718e61219d43ae7628d631cf643ac6428e971fb6449c9c684b11ef23dfc37c8fe91ebe4a7c7488cc123ba52dc9fb8b87229943ae87594ef2206398473590cea9df43fc33083512a6d4d9e8578a471fb64a649478c85271a12c47bc8f7f0df23fa47e891272aa6187c9b39373284253bc61f902f263a56cc2b592cf076a4214acd91251d46418c9bf94171a0a3c3c8c690171d8a4b8465491eea63b4e348178fdb2be2505ca77942126e6291c6428e97224e12c47bc8f7f0df23fa47af929f263a39347038e611cd64b248678f891a0a52dc8ee918d170e4fdc67d94fd1fd63bbc77d8f26a63b3f6caf8942126e642bc70f9127271a12c47bc8f7f0df23fa47af929f29c64fdc76991dd2b5a4a74881931d231a3dc47c58b871ba5330670f931d22053df67ed8fd1198657c475e8a47189a449c9c684b11ef23dfc37c8fe91ebe4a7c8c48c4f18a64cf41c89103145e07ec0be8f7d19823f747ed9127178250849c684b11ef23dfc37c8fe91ebe4a7c8c48d0b1a12351c6ce839d281e242c6d64f91a3ce47a49c684b11fa2554c30f8e7f1cf63c9c762948f8026379ca4750cf990a387c9c684b11ef23dfc37c931d1bc63b448678f2ea82f12c47bc8eab0b8621d44de8f711f723c9c87e8d051bca281470a9103145e505aa71d42126e63f6c7e8890b27963e4c80b8b7b21a245ba6e9cdd31902538aaf8d42126e63f6c8938e6d074245ec43080071ed2541a817d4ef1fb64dcc8578c851fa2449caa98fa7205e57c41da8f9128424dcc7ed938d09623de47bf86f91fd23f4489395530c3e0ed492295a720c643ac7628ca91b7a47bc793887521fe21840038fc51ed2541c8804f91ab4e463487595ad1a0a405c7c893f6abe3554c8178c851f4e3f6ca109373271a12c47bc8f7f0df23fa489393d5220657c499a91baa1d743ac6678ccd1fb6449c9c684b11ef23dfc37c8fe920c650849b98d63293645ec33083512a6d43ae7ed938d09623de47bf86f91fd2449ca8590eb26d553be7ed9373224e4e342588f7917823c94a77935b2b9a3f6c8938f25231a50849b990af1fa2554c30f85c3170e47ac5c385c326b65734a1093caa3d7405c7628ca923de43fc4308f391b5953be7b894ef1ac639ec8f554efa6b657347ed91271e4a46345e0942126e642bc8f48fd12aa6187c7628ca923de53bc87f93db10c140be5238c85187a0b942b5959b205e4b3aa77cfdb224e3c948c6938d09623de47bf86f91fd23d7caa98eab074221d499e8f271bca53ba970d42126e63f6c87f88611e7245bc5bd8f92ab9b313c6268fdb224e4e342588f791efe1be47f48f5f253e46246298bc11cda39ac99e91b32a1547ae9ed835126114d9eaa99367194e512a9b3d46d076a491430f8fdb1fa2411c94c928f2aa64d9c6258fdb1fa24a64947953d215e47ac893938d09623de465590a92676358ca5a95cd25c23f4c857902d2aa53f4e5e08f251ee2361c5c390251a8e0e72ae6ceb718de4cec8548a47076a4a34842817d23f2385c7ed9299251e42bc8f291e3190a387caa98c4f1f263d5c6f68e252b9a2f0461f844b1e364c7c7598fd3145e449475f8c4716da194c6d080451efa22947d091530bf13f4e6b18fdb1fa254f49c684b11ef23dfc37c8fe9224e3f4c7e8953d271a12c47bc89d1241e3dc468290ad1e2d3f4e7c5923706a24a747e78dbb1ee225fc0d18b87070e44ac7e9911aab9b3f6c94c8f571c4a3e4c6b18fd12a7a4e342588f791efe1be47f48f5f224e554c66e950b231a3dc417c8b87204a0e743618f4127d23c9c60495cd1bca36a46f3933ca6cf41447ee936721223ab479f94e91d5a4e342589235271a12c47bc918d1ee23c9c2519056a46b48d47ed91271f9e3c447ac929d2b5a33741da90851fa254f46c38b87063e45bc1ce8f411dca4b74ad99125246e36a46dd52dda7ee33ec37f8dc0a46b3ee47938fdb224e3f3c7888f59253a56b466e83b5210a387cadc93f72a1a254c98e91f1058248da79fcfdb224e4e342588f791e4a46347938f3f215e554ca338c7f28953cfe7b88fd12a7a361c5c384a31b5a3ce4370912aa72f33ec6e04fe19b5a3dd47f05057970e361c7e8953d1b5a3ce4370912a9b5b0c7c8b754b59c2e32149ad944b07124b32907cb870be650bc81255cda3ce47a47fd8625256645e280acb1b255951b66428a4728d94dae7ed9127271a12c47bc8f7f0df23fa47af929f1f1143ae875936b22f6500c0034dd39dba47be9c684b11fa2554c30f8e091cfe39ec7938ec50a5a47ba76ece6b26d6170c87f8007208a500a9b5cfd106c20b2c80b517b9fb645ec7c950afa15e4dcca108a4726d6384c7488edd0ba2321474b8fdb25323f44893946d25923e8c94791031ba6) (q (ReplayFast.packedGroup 6 0x57ba658d1ab22fe3acc7ed905126763f349c684b11ef2449c6588e4d1c9e42ac7278e4d1ac63f6c9c684b11ef23dfc37c8fe9224e398c7328ed12a163e2c7888bc1253a3f3c6dd918d1ee2378c6d150aba2e238bcac28f591da246347b8929d1cd242ac6dd4cb19fa254f48d5917f1d66414499d8d63271a12c47bc8f8f1ee22e1c9699355073a3fe4ab051abaaa646ac653944aab03242cac04d939a2e475442792c4a3573f6c828933b1ac64e342588f792532449c8d594291b263c948c68f711b0e32c47938f930a7647247ed90512356364c8ae8bc11fb64e342588f791efe1be47f48f5f224e398c732950b267a438c6c8955aa2bb2b5494c933b271a12c47bc91271e4a3dc48c68cb11e4e45747ab8e251ac62f047c995fb1b0e50a429d916d073a1b0c7a08ff9279a3d647ed9429271a12c47bc8f7f0df23fa489392c727ba3cc4a858b6d2a2e364488a51c9a2da4a3c9f486c2996332c47ed92992aa6389c6378f5718124c7a6c9ccb12aa656aca2554a99e724c228aece812852358c6c38b1b255a02749845549a55a4aac00686c32a9146ae6588fcd2aa645c45e095ab289542ae5e08de31b0e358c6d1d553187e4e34258902d23da3c9c51484a31b4532c67ed90511f9a4e342588f791efe4a648938183111e32c4947955b215646ac71790492c0a397c73490bf2a2e3b42855cfdb20a2223c94c8cb1251e556c5df818326764cb46418e1b259946ae7ed938d09623de47bf86f91fd2449c8d58e631cca545c8555533870e54ca996cfdb1f9a4e342588f791efe449c7c7918d1ee24cb4a148d7722e241249589605235251b48ae93f6a65b3f6c6c38d631f9a449c9c684b11ef23dfc37c8fe91ebe4a7c9968ed32562477494e94a91f154cb66c38f8f231a358c9c684b12aa6483c99692d2a8db554c7e69171178230fc6438ac912623b0a8d4d38d09624cb4aa9520f9b0e3e3c8c6938d09623f44aa99561001a3ce49aa932d8a8a01fc9fb8fef126254aaa54cda91f8a3d04006839d29524b1a61ccfdb224e3c4491b96051eb230e2aadce1d2ab6512a7c7cfdb1ac63f347e78cdd2b0a50a47c74cb183063f6c6b18fd12a7a32c47e78cdd265a3e3c0c18c831c364b327c7d2371f26274417c8f8ea65b3f6c7e78f111f9a56148938e631cca3b4499696049963223c0c18fdb20a24cec7e6938d09623de47bf9127231a3dc4658920f265a545c8d5904923525812658d05126764e342588f791ee22e1c6c38fd12a7a358c65892d326aa0e747fc946ca41f2e1c6c38fd12a7a358c7e6938d09623de49078e071fb63f44a9e8d6320a24e342588f791efe1be47f4912726aa398c73286c31f164fa494e8f271b760d7c7138cbea41f45c47178ed10e46483aa36d5611fa14b4e7e6938d09623de48b88e2f25a63b42658c1831906386c966518faac23f42857cb871e723e5c8b68d5b22353e8e7e78cdd246e3cac7e2800d29b94d9e00390451ff250f2822d38d09623de48b88e2f208a3b42a58c127165a4152807c6ff1c7a254c80752459ee23b447e78f10a27743fc6be913a9f9b3f3492294b11fa24d9c7d190af2aa6463c658936706aa291c05a94b128da4dcca108fd11f4642a49dd87771ac63aac6c98ea32392313c85791e326ce554c3518fa11d4651b48548e7b29624dcca1091e526b63ad48b7944b0d8629c465395471ef643fcae68c3f0896136445851c9a3923ae483288611e724092658ccb1238e38a4a254fcd9fa24d9c7d18ea0a96351b49b994211fa24d9c7d190af2aa6463c30f8ead0f8a26d47628cb11ac6551c09d87771d420d54a5886c30cc205f475590651d723f3475a916ca8db3f449b38fa3215e321470f9553231e187c823946d1c2e05f48fc91fd148e0d54a978c1b1bd630fc93c8c690f8a26d465894b10eee208478d4c69a6ce3f447d1861f208e51b470b835524f2554c61f8deb1836291c92280b502fa47f48fc90af190a387c63493bb0eee208478d552fa6ce313c62690af231e0d547ed8fd11f4651b40be861f208e449c9c684b11ef23dfc37c8fe91ebe4a7c8c4955318a60e44a978fdb224e3c948c6938d09624d9c7e88fa3189a51b49228c4f215e463c8488f271ef23dfc37c8fe91ebe4a7c8c48c5307222f041aa817d0c3e411caa98e3b297e1f144da8cb129624ceca5a54bf9fa251b48579553231e52fc7ed91271e4a46349c684b126ce3f447d18c4d28da491462790911e4e38ec7bc8f7f0df23fa47af929f2312314c1c88bc106aa02d40be861f208e4ceca5a93baaa5f4cf40fd80a12a5e52c48288cb1136a4ffa78dd44b194e3894225931f1e3647b43cd8df31f9a120c2cd90c725aa54ba634cfd12aa6463ca5f5279a48a02d44c492792aa6378c050908d296231a44da906aa97f41449ff8cb0a96b52d4a978f711d56542c7458d87173a39a4a5f912ca1230d5405a861f1fa2411c7d195530b7e424451c93bb20a1330e9f48660a6cf3f6c94c928f190a4e342588f791efe1be47f48fd1224e554c9b38ebd198657c46278c4d148e3f6c893938d09623de47bf86f91fd23d7c94f91892aa630f40ab941302ae554c61e9421148e3f6c9c684b11ef23dfc37c8fe9224e56cc99c9063282e0e848bd8861000e3da4a8354179fb6449c85795b3271a12c47bc8f7f0df23fa45239553187a055c99c90632842) (ReplayFast.packedGroup 6 0x3994aa455ab996231bc7ed8fd10c3e411c99d90171f9a4e342588f791efe1be47f491272b564a747ac8f8b1c5e491499294291e563f147a0800d073a4b1c6c6916eab5736ec7698cb12a522efc6378fdb1f9a3134893938d09623de47bf86f91fd23d7c94f95ab285238bca368ed127864fdc92292b91dee005caec55ab9b763b4c30f8fdb1fa2411c637955326763b143e28ca91c462f5c8e18cb12a522efc80b8fcd189a449c9c684b11ef23dfc37c8fe91ebe4a7cad58e6517823f6c94c9003001a3ce48888f571ac240aaad5ce2f28da3b449e193f7248a4c9495c92d31dee34ac00b8feaa223554c7ed844b1f2644445bd8eb322dd32c6a9481830c3e3f446589046a2ff4634a948bbf2aa631bc5e08c3f271a12c48bf518f9fb63f4430f90472676405c7e69325231e2dec7c9518f9fb649147e8953d231a54a45df955318de2f0461f8fcd271a12c47bc91271e563f147a0800d073a463c8b792b122fd4c969c684b11ef23dfc7ed91271cd2398c992517f921630d49fb52459fb6350aa94d5530c3e3f6c7e8904726763b1480b8fcd271a12c47bc8f7f0df23fa494c91272a524a3ca9e924522fe56ac8bf95530c3e3f6c7e8904726763b146378bc123ce4a64a94928f271a12c47bc8de32b2647b4aa9861f1fb63f44823933b1d8a31bc5e091e7253254a4947953d202e4e342588f792a3246347938f711b0e2e1c2518fe11f2554668bf8fdb1fa24a64aa9861f208e4cec7629529251e54f47e695851cc6350c7d151ed9da23c447e7918d1ee23c9c8f68e852a3147b6aa98bc1187e3f6c94c8f57089647b2ad5cdbb2c0a4a748248f8b1fb63e4c17c8ed6ab27378c61f865923d954666b08fd12a7a361c5c395192b2545fe30f8fd1208e554c99d8ec5195231bc5e0917f2b56512a8f3d1e723d2523a922cc6f1782554c30f8fd1208e4cec7628ca9248a45fcad5944aa48b3f6c94c95530c3e3f44823933b1d8a54a49478c6f17823f349c684b11ef2449c9228de7250a463479382871f363f6c94c95530c3e3f44823933b1d8a54a49478c6f178249146f3938d09624a148c68f27050e2a8473493b328ce31fc7ab84032572218c7e291cf1dc227040908fae9f373b447178e65231e00346028dcf2a0d4a167468fdb1fa254f47e68fcf2b0a48dc7328d4318714916aa98c6f178230fc9c684b11ef240b48f686592766068c5509244a7673f6c7e892992aa6187c823933b1d8a54a4947953d18de2f0465490171f9a4e342588f7927664a149c684b127663a347e8953d1f9a3e6c7e795851cca48dc2018c38a50b3e4c7ab95ab1d664a147e8953d271a12c47bc8e65231e3e8c602918d1ee2373cac552859c5e56147688f71170e3f827cdcf79231a3dc47938b871f3546ae72c8c04aa5332a4a944c6f8c3e3f6c7e8904726763b1471195531952405c7e68c4d224e4e342588f791efe1be47f48f5f253e462494c8c4f19ba45c46378fd1202e50a47ed8f9305f23b5a637d50b1906386c8bf8c6f1f263d5c8d58f711b0e32c45428183250a56ac98f8c53181207ac8f991551be647e45bd8fcd22e250a49c684b11ef23dfc37c839103f63e646d392091eb23a6c7978ac11cb62d24963800d103649ca8aacc5722a947ce30f8fdb1fa24cec7628e23253231bc7ab917f2aa632a46588183263e3a646278c4d224e4e342588f791efe1be47f48f5f253e4624ad58c53250a1cac66e8c8323563dc46c390171f262dec70d8c711f9a45c4a14918d1c4247cc98793651fb63f348b88fd12676405c89395a527b600329b2d36b084a4d948a181271d5608fc94790fd170e168ca7c916e996345fc70d8c83259946e698791b8a35745fc70d955318fe060c9734ed79cc64b6c76b93dca677414499d938d09623de48d5917f1f3e3dc47ed8f93235645fc7cf918d19622efc7598d631f9a4e342588f7925323f448939113271a12c48d5917f1fb64a647c98cb1177e3acc6b18f791efe1be47f48fd1224e50a491f942923563acc6b18d6d1cc635747318f2b10c63d041ce92909abb42b495b8d5d22da500c1ce523faa163e2c5e0929d1da648fc7698bc103461bfc6dd912527ed48fe91f93f72bde36ec732920f2ac24a3c006897f215d444e8b88e2f25623b442f989d11e6e3d04856839d2a7a4a3c8d4853b1e2548fe7ed9127271a12c47bc8f7f0df23fa4a85854526aa0e7477295d8abdf2efc89250ad9ac642b27cfcfcd1f9e56147cf8f8e996346ac8bf8eb31fb6414499d8fcd271a12c47bc9299224e554c8f48cb1251e2b54af78f8f231a3dc491f8fdb1f2650a4af791ab1d66358c7e8853b22da0e747fc9560a47f45c471792b117823d6476894a3253a3cacae285f31e4e3d044e08f93070e57249fb923f1d56208405090fd222636ea783c53b1e0d57be7ed929919624a3c8f491ab22fe3acc6b1938d09623de47bf86f91fd2449caa98e4f2bde50a47318ed12a163c445e08fcf294646347938f930a7645b4361809d263557be7ed9051253232c49478ad523d246ac8bf8eb326763f349c684b11ef2449caa991711c5e4ac4ac28bc11eb23b448c68f7129464a747348f271b76028491f93f70a8a57ba91fd55312622b24a36923f2ae157be2f98d631fb6449caf785f31fb6449c77295c719e25722af7c7231e6e218c21a8f41073a57248128d771b3e))) (q (q (ReplayFast.packedGroup 6 0x4d5418f9016aa8332c47e8800d10c255047339560aa8354b48548fdb19624dcca108fcd271a12c47bc8f7f2532449caa99171209256145e09605231a39b48bd8c45251e3aaca2687c902da3dc4793954109fa40b4a3c552d9fb632c4a108fcd224e4e342588f791efe1be47f48fd12a5a4b4c61c8ed325624a747c58f2b001a558261cccb11f9a54b47ed9373271a12c47bc8c3920a23f44996800d2ac1414671790511da242b47c94c3999623f34a968fd1202e30e4aa9861f1fb63f447628ca926d63a8c8548cb11f9a4e342588f791efe4a648938eab1c563f4467590169c5745c48249585178258148c68f71187e19641d0816d251e3c9c3e28e2b23ce379c5df901928da2c543b293f71e5a4a243ed9600987331144308fc519d64142969ccb128423f449698fc51e7241449aa8ceb202d4b4e658937328423f4400692d3202e30e47e8800d19623f34a969560987341447a0839d21093cae7ed91271f8a3cac9ed5085863e45ba969ccb11f9a54b49b994211fa2358cab092d2a65b3f6c6588d6326e6508479c916d0a763e4a7c7cd59221141466588fcd2a5a50849c684b11ef245c47178f2b1da133ae7ed8cb11f9a54b49b99421271a12c47bc8f7f0df23fa4893831f287a3a94307800d180a34949328f9319ba3b5ca859313179e33ac384536b9d4632c47e6952d21523f6c9b9938d09623de47bf86f91fd24a647e891270a8a2e1c9fb928f26d63a746588fcd2a5a42a49b99421271a12c47bc8f7f20a2358c73d8f8f265a4634842893106d230e48248fc3258e43fc79c800722da3fe4ad44c3999623f34a9690a91fb64dcca1091272c0a30e43e4904521fd4dae80b936b19624dcc7e69366a6d731143e4936b1b76581494e90491f1650f4ae2800c9f874e3425895531d561b2c7e185bf1e4d42a67ed8cb126e650847e6938d09623de47bf90a922e24124af18d6f1fb6574465893732842578c6b190251f9a42a48b88bc11bc64e342588f79224e4ac4a94918d2532554caf08f712b9646a45c3928e9adf54b491b8f2b215a3e4aaf1c61f1fb63f4476290171f9a42a48b88bc11bc6554c61f938d09623de47bf90492a524634658937328424a64ae88cdd2bc635bc7ed8fd1202e3374af1861f1d8a38847e690a922e22f046f19553187e37aca94918d196231349c684b11ef24a6470c95e11ee24ab47048e7f1cfa3e447938f57030630248738de123714ab666e8fdb19624dcca10910910c23e4c5bd8c929adf48dc7958fc510c241948848eab1c1239fc73e8f271f263d5c2968c091ff62decaf3876522de35949448ea31a71578e7e690a922e22f046f19553187e4e342588f791efe4124a94918d1fb632c49b994212532393c730952d217e5784af18f711d32004c2258f271eae1b2c6b092ad1add57467e690a922e22f046f19553187e4e342588f791efe41247ed8cb128424a6436195d11c9e3984a9690bf2bc63a642258f571ac24aaaae8ca711ef60e747a08fcd215245c45e08de3271a12c47bc8f7f209232c4a1095531e56311491b8eab1c32574482e50a999623f4473395611962399c7ed9373284200346028f391ef642a46b18e7b22da44246ac8f92a15332c47338c051ef63114755800d1e72109c7ed8eb72a5246349b994211d763f349c684b125323f44aa9861f202e42a47628ca919ba44247048e7f1cfa3c9c7c98f570a5a37945bd8c0922de3fec7518b15204648ec796894d0c1e36c47fe81271d5e3efa66ecfdb19621a947c94c459fb632c49b99421188a3f42a94cfdb19624dcca108fcd1fa25614733952919623f34ac28e6719ba3f3c9b994211fa238647078f9f246e42fc80b8f2b158250a2a94d5291d5631bc6028f7b188931be6588e672ac23f42a94cfdb224e3c946f195532ba24172622d0ff20ca39ec62252c79962399c9b994211fa2003443092c721fe419473d8d89202d50a67e2800d258d32c67e68cb1285254a4469888f18de2f046f5861f1fa2411c99d8ec51c46554c6548e21189a470c70e8de31baa1f145eb80a1238a38c49958e05024e1dec8464dd59fb64a646ea928ea8533f3cac29429246e49147318fa29bab3f6c637861f1fa2411c99d8ec5178254a41f48583238637546588bbf202e4e342588f791efe1be47f491272a7a0d7c2728d871ee217cc37f8f8b253a3b4c89293f6aa7b3f4430f904718de54a48e18e1d11a62f046f1905c9b0f4e342588f791ee2361c7ed8fd12a7a463479384a31f262dec1c3916f1eea446a6ead38d09623de47ed92992aa63a8c6ea928f170e3dc4a33865909ca3eea6ead5530f8a2f5c05081271ba9470e8c69529177e554c6378bc1187e187c7ed8fd1208e4cec7628e2319523f34893938d09623de47bf86f91fd23d7c94f9299238646346588fdb1f9a4e342588f791efe1be47f49127231e3e2c7688f0518de2f04aa980130c3e3f6c7e8904726763b14296918f2a7a388c65490171f9a4e342588f791efe1be47f49299224e3e2c768929d1c5e3b4c6dd9003001a3ce4ad58fdb16f63e4aad5d5ab1a823d5c8bf916f1d66361c9948f71162a3cd2ad5cfdb1f253c1694e8e2f1e4e3b4c6dd828722fe048478251c3a51e1f145eb91c3238a4a2481194a31e4e56ac75194e91ee2361c0c2854500fe13847f78e99089631547ab93f71ac23a1495891dd2852) (ReplayFast.packedGroup 6 0x51248b3940f1e4e2ccc61e8f7105ca54728cbc27f1fbe55ac21b8d1f1a3239bc68a91971c0e43548b74d99a24e3f6c3ee82ab2696347c68d8cd123ba348c70e84e5217e532482e55539b6e12c47bc8d191a3a3b449c98e2f1f9e34bc94a94491aca0e7467f922ca7f3320c9fc52f19a3e352468d82dd21f63b0406892f0a95352a48b6552d9a9235141c48fcca74b346c68e8cd1063e183c6838cdd001a3ce4931926522de1c249cac88d121633d2854ceb31d564502a21d12720363b346558ec9170e4dec0c2854500fe3f6c44a8db709623de48c692951fde546c7b794431cfe1b2c89d90a9224e3f6ca8d8f6f203632ac7648b8d1b8e1be468f8d191e22412466a9333272a52bc79794931cc2050c9a88e39274942a67ac918b2312524c498952aa27750f47338c051ef644eaa21d1271fb62e1c9bd8ecd030a36dc2588f79252a546c7b787c5231a406c6558ec90a8a01fc68d8d1d19a23c9ca218cd521523d64717860f287a003493192650e1245c66838cf4a15306146db84b11ef24a548c68b8726f6462c8c491271fb622546db84b100fe15147f79493126254aa7e6cfd71ead4b7e65888951782334494e8ed325be36eaa6bce3f2325452e8ef914b29ad3bc66588c3f28564e3c6518f27201612c284bd1df21f9453e0d1959ca51b254c8ab50b5987a42d2aefcc3d15923b0a615cb2725f5336666c8c2b2b5a577a78fc93127d53f1e7e39358a5772a844e892ba98c3318496851439cda05b487f50f98a7645b2630cc612591503645a893f1ba1542e8588dbea5bf44949fb513789b24fca76fd0ff1dbe44da8fdcc3b1262533a809d29d1da6437a60dce39115644627ffc7e71e65309e61e8931216951c6352836120c955663f382dd2ab23cf2674c8ab1c7233ec728800d180a41b46e78ce922ad3d866588b8d2205312e658818b19064b2aa6ccf591962062c7f494d899e732c40c58c831c364b2a73cce6102864422729ce530f9205b473c4cf799ee33cc8ea4cdd8c1e4b1280bc92b19fe540a754d0e520914e367bc84b11d560f944de82cd1f3a31448bb8605271a31dc75491db12ce4e4480b8ca527bd3aa67bc84b11d560f944de82cd1f3a31448bb8fd727b2406c71686051d524e3419a8db721ca1be47f48f5f19ba312c7bc84b11d560f944de82cd1f3a3f4462891771fae4f649c6860519ba544c87286f91fd238b42bc8ea9066a32cc7b0943116f651c46f28c271ffe307460d92b324fa404a625d3df1d92312c76695130df231dc716938d086e0cd470e8de5197e55347ff8eb307123ab495991fb10824b7c6b18fe9271a36dc29d916d073a1b0c7a0931b1c9e4f74a85940d1781312e99e8de72a9a3ffc95991fb10824e3c96fceb118964b7a66ecc5122ee31dc7168ded1d524e3421b83350556302464f8cdd202e41f470e8de527be32ec626903b1c4243e48a191b6a723282c4b39390a2874acc10393270ef6450a613cbc11bda38b49c68e2118ee3874a938de51fd2329419a8b8d1b6e4e447ff8eb307124acca858b0b1dae313c8818c2720923c7ca914c1b9c5a3de4258938d1bda38846f28c771c3a46dca938eb7194a4f64758833512220aac60d82232c064e44aa68fff1d663ab4959820716164c9c94688af0a214a36946865325b2453c8468c6318be425c7a7888d22de3bc48b454719b6e3d7c94f8c5122ee3f5c5bd93df1ec232943ce8c77271a36ecb028cdd253a3f3c9c891051d660e248298f8b14e22b2c7c4850d24b93d8662893d91b6e14b460491db2a9a43946f38de51ec1405e62891771fae4f64a89901b1d9231dc716938d086e36dc65f8dfb1c22387470d8cdd272231f480b853b1ebe432c7f48dc505f21be4a38899120b1405e8d3933c99bb36dc505822321ca3d867b0933caa833dcc7c9516b965e26448298ef122d5476e9c6900b29f631daa91cc1b253a3b4ca915323a0b21be2a63c7331ee63e4aafeccb1171a57f2adace0b049e56d2a10ccff125650da9b9ccd117824a746288c3b112a45dc2589373251e321c89295b91e5236eca1095851f9e537c91b54219c723de45e08c3b1ee20b9494a94c72841537e7328e391a1239bc71f872315424f24a6f8863086a3f14991800d23ae3944ad28d7523b550864958cff1ef23dfc668931525f606eca10918d1e4e0a1ca838e691cca412491b5373978230ec44a9072a84356147e79305246d32c67ed8fd1196250849b995411e72337480b8d6322da14ec7c94cdd9fb633747e68b7b1f253f367e690a922e22f04ac295411e7254b46418fdb19624dcca10938d09623de494c955322da35847c98f57192636647b850a9aa823ce4a968c8321523f6c658937328424e3425892991fa2449caa9861f1cce4d547518f251962399c7e8932d000e3fe4ab0532d9962399c7ed937328424a647e8932d202e33748848e7d1eae5134622952d190642a47ed8cb126e650849c684b11ef23dfc37c8fe91ebe449caa985c322f63dc46cc933ca89b3f6c6588e672a823ce49b994211ada33748848e7f1f262dec8b68d2b1aca50f44278ee923a234fc72b92fe9e4b3f3c7929605187e55846028f7b188a4cb48bd8eab289a1f240b690171d8a4a3c66e8ca90f8a442473e8f931eae2dec6cc916d1f72359479384e12c1a520a996d32d2a814d56aa08f3919624dcca108fd122de)) (q (ReplayFast.packedGroup 6 0x3acc34990bf28e63dc29c1cecd1956388c9fc8ec91da24e0c67d8e6f063e554c8938f6f1fb610dc9a58d191a3634746b287db245a55541ce91dd20a63c4c70e937b1d6646b29c1d2952a364deca8990291b594276768952d2139560e6b18e711a3234747d58cfd0fb6560c7a88c0d242a1364a2e93831d3d51067119440aaa7449c7b7901b2aa635b47648ad526f63f6c6db84b11ef235246a292271e223f3c7248b8713223dc494a94fb1fae3d5a724d5531d7a3bac7249127244e3c447e7936d1b6e12c47bc8e2f1ede554c6b18ebd1b8e1be47f48fdb1a92346c6a29295272e3cbca8b8f8b20963dc4a7d8fd71ead392689392271e223f3c9b68db709623de47178f6f2036554c6b68ec915aa4dec6b18ebd231646241a88e49252a49b4893901b1ada3b247318fdf29ba4e74751884f224e32ac7668db709623de494a918d1fb6041c68d8fb7256e3dc475990c11ac63dbc9f493af1e4d49b661a926d1ca24b14727893b23ea4c2261ad18d224e3f6c44a8db70962242ca498c3d186949b68938f6f2036554c6b68ec915aa4dec6b18ebd1fb610dc9a58d491a8a00344278ee91e7249b498d8a83204a38248958eb31f023aac4bf8cbf1c3a4772913d5531d7a3bac9138f59231646248938f6f2036554c6b68ec915aa4dec6b18e711d7a3f6c0c58f671d46242ca498c871ea63b4470d952d25993d9e7b38fcf244e449c7b7901b2aa635b47648ad526f63af49cb90bf2a2e3f7c7684f53a9ba462c8c49493190e449c7ed88951a323474006926f18823ca27efcd6d18b20d44a6e800d084e3ba479c921715063c0c69d5517a24e3f6c0c5952d2a2d4e5eaa98d631ada3af472d9035221649549784f67a44e449c7b7901b2aa635b47648ad526f6358c75e8fdb031636dc2588f791a363d9c6db84b11ef24a548938f6f1fb635246a294fb1fae3d5a7b3cf71170e412c7688e1b2a5a320c973504b9cc63edc77b9034a44f449c7b7936d1b6e12c47bc8fdb1a923514ac28e49252a489c759909d0d263dc4a7d8fd71ead489e9b695851b6e12c47bc8e49252a46347ac918b2312449c7b7901b2aa635b47648ad526f6358c75e8fdb112a0d449d290251e06242c7f78c55292542768938fdb03163b4484e8c8325cd4e967ac918b231239c48938fdb0316346468d8d1d073a1b0c7a0922d263633ec7279493256e321c768909d2a5a4b32724d5531d7a3baaaa9d1271ede3b345eb937b203632ac764936d1d7a36dc2588f791b8e346468d8d1d27f2554c7598e492aa63acc8938f6f1d9a2f5c9bd901b19563b2475e93a49c93561471790491da240a46b28991204a0e747a092b71c9233fc9165029a24e376c8c68eb31ede3f6c44a8db709623de468d9295063e40a437093951ee22e1c8b7839d04fe3d049138f370fde524c62a8fef14ce412c2b98f66a72b449c7ed8d491a8a53ec7e650299a3633447e28f3924c24adc79b916f1cd22e1c4858e34aaa7449c76695531ede4fe45eb937b203632ac7648ebd1b6e12c47bc8fdb1a92346c68e8d45063e40a43078d07258a00342138ee91e72498c9328a830e124e548b9916f1a564e5c3498e631fbe492ca8f8f531eb23c447e78f7129f63f5c7ab4f53a2de1a4c68391271ede3f6c3ee82ab1b6e12c49a5918b23ba3d4c70e8fcf1b3242fc7dc94c920ba3aac1af94fd1e4d4e5e30792c5001a3ce418f91731a5645bc68e8d1b24ca1c247748a8324da498c8368d07224e3dbc6e386f91fd23f6c3ee82ab1b6e12c49a58d491a8a3e2c768939323163f3c8c68f671f024e5c77c880123ba492ca7e8e1d1e5e3c9ca6486531dc540a68938ecd2aa63dbc9fc8bd726f64db475e8db709623de46e395851c5e41247ac8dad1da1488661e94cea72b33449ca4dada24e406c6558ec9063e36b479c86e1224e376c8c6901b19563b246db84b12442223448590291fdd48861ce8ee504fe376c8c68fab063e36dc25892211b1e15cc8258fef1d9e524c67d915aa443489c77292212696462c8c6831f224e3dbc7ed81071b6e12c47bc8d1b1a3a1c247b3955501724e5c8ee8fef0fde3dc42729487289e3fb26d6cddb1b6e12c47bc8f532926321c0ab93491ee22e1c3498daca69330f48938fdb112a0b946e54f53a24e3dbc7ed8db709623de46a48d45121645bc3498f7129f63f5c7ab5029a9263b3e8938fdb112a31527b3cd0719a23d9c67a5553a24e3dbc9fc8bd726f6406c6558ec926da3af46db84b11ef2346468e95531d9e36dc2588f791e2238bc7e78e63289240a496d4ecf9eb23b3c893901b19563b2418f8db709623de468d8d1d0c1e398c7a992db001a109c7748fc51e72498c5418fb72692414ca2492971f9e398c893901b19563b24307918b1ede33446838d991fbe26b44468cf49d9f561494a94491aca1b0c737956b99fe47527efcd071a363344aaa8cf51ecf299c89395131b3e28046b68cb51ece449c7b78e231fbe55ac2a68db709623de47678dc719b6335c6a2913122d23aac7568047232e481c7558a01196a3d9c8938f6f1c463f7cab584371b8e347c6a48cd71a36351490992151dda48647fe892b1d724ad48b38b5525e64bbc4bf8d232496381c72e8e31207600b482494532725465e213827f232e104c7805197a58a414c8b793c5232e320475c91c1234600b493490832092420495a8ddb231a) (ReplayFast.packedGroup 6 0x346468d93c51016467473d91951c7a3c9c97c914706ea43f44ea8a052125458685f8e0f0ca653248b055f3a24e3f6c5c68dc726ea412464295f2aa8b0bfc9c15011a24e3f6c5c68dc726ea3b44afa9048a5f33c7c89393c51016467473d951510c21cd4668805525f226f480853c585fe1cd478f8d1f1a3633449e2516985fe1cd478f8db709623de46e386f91a3e346c6688e2f2bfa3cbc9e291271e3e5454405919d1cf60d44a7b53c5a1f63b041ba92f8a9ef358c98453819e3e449c7ed8b8d2036371c37c95fd190a335479792cf1d2a04ec9c08ec8a7a33cbcafe8e2ea883449c7ed87dd05565324ab755539f9e5614afe90bea7073c7c4059380a0ab396cad04f1f9e3e3ab482a937b224e4e0c7888fcf2aa63dbc6db84b11ef23f6c1a8892b1d9a510494a4f1fa70636dc2588f79224e41549bd8f111f9e3dbc7ed8d491a8a3c7c4c88b87252a3dc4a7d8fd71ead3c7e9c18db709623de48938f1f1c5e41549bd951327a21b842e994f71a564f129e8d3831b6e12c47bc91271e3e38bc82a937b2a263c447e7918d2aa6406c7ed93d11b6e449c9c18f111f9e463482a937b2a2644ac8b4857921fa3aac2588f791e3e38bcaa98f6f1fb610dc65587c31d9a41d46b18eb3204a0e74aa286c2a7a33b246b693d11b063b34962800d109e3ce48b994491a565114a3f4f1fa24e3dbc70b95531fb62e346428c60a0ab449c9c195531fb62e346db84b11ef2415489393831e223f3c6db84b11ef23c7c94a8d6528de3baa82acea11c5d3bae6978d191a3a3bac67f926f001a33748ce4f1fa24e4e0c7888fcf231a3dbc6db84b11ef23f6ca8d8ecd1ac63c7c717946f20aa449c9c18db709623de478f8e2f28de406c7ed8f6f2a363b346b68ec92aa610dc6e386f924aa4e0caa991271ede3f6c21b8dc70df2381c72d8d3aa4ab3944602910b24aa4bc47978e11235541567938e83013a41549858cfb29ed415682a9127270636dc2588f791e3e38bca37901b1fb63dbca8d8ecd1ada3b247388f111f9e4634aa984371b8e1be468f8d191cca400c602910b24aa38e4978922f1cb23cbc7938e091c222db49005055a24e4e0c6db84b11ef23c7c717946f20aa406c7ed8f6f2a363b346b68ec91ac63c447e7918d2aa6371c37c84371a0e492c7978e112a2e2db49da8f271d060274984812719a534ee79791ab96da4ed671392009e3f449c7ed8f6f2a363b348938f6f1c2e554c7ed8b8d203635b48478ec8a0ab449c7ed8f6f2a363b346db84b127063c447e7918d20aa28e47938e830142406c6b68ec91ce22e347bc8d1f1a325064717946f1e3e449c9c18db709623de480d8fdb1ede546c7668d6d1d922e34a0c8e2f28de3c447e7918d20aa28e47938e831ac639c468c8d1d013a33ec9da4f1f9e3e38ec73291ab20054b4670b8c8d25a13c7e8938fdb112a4d44a498c3d15924faa82ad1271fb62c44aa9901b1ede546c7668d6d1d924eee3bb93bb136a41529c1cf59224e4e0c78f946f1a76449c9c18f1f28de34bc7ac918b23123f6c44a8d191a3a54b49c18f1f1eb2462caa991271ede406c7ed8c811a56358c6b28ecd1956388c9fc8ec923823b447568f951c7a38e4893901b19563b24711934b23ba38748c48db7096232c421b8b8d0fba0aac8389127203632ac7648db709623de46a48d45196210dc5c6944520fa4a547598fcf1fae3c44597831f1eae0e244b38ed1252e2e1c8b79103073a1b0cac28ff91cc6557a838cf27231a41c47e78ca923823ab462c91032b0a448c66e924b001a3ba485f8f3915065324329900929260c7c485916f215244aaa96d52d001a4f149378ea312163104a498f531f623ca2a96d3831e3e449ca378f6f1fb6062ca6e8e511da2381ca9691be9a774dec69d91271ede3f6c0c58e1b2a5a46fa69dced11a76398c893946f1a5e462c8c48fdb112a36dc2588f791a363f147db92b71d66577c7e29553224e3dbc7ed84372696346468d8d1d19f6419c93791dd1ac6387405094bb1d99577ea49951f190e055c4988e392bbe3c744e68e5129024a5a69dc00d29b94f1679c8d07224e51bc6978d191a3a49bc8b98d17278a0c7c49d92c5084e3ba490b8a831a754e0eaa991271ede3f6c5c68c851c2e318278fcdb709623de4ac28f1f252a4e0c9bd8991224e544c6b28d191a3a39bc67f892b28ba3d449169215073a480a9c1d5851b6e12c47bc8f1f252a3d648c591892706524c6438d652b0a46348938fdb112a36dc2588f791a3234747378cff126248b41ce94251d462d1c4e68fef1ee24f1c34990791da13c7e7ac918b23124e0ca4991271fb6225461e8f1f213a3d648c591892706524c64391271fb622540ab8dad1eb2449c80d95851b8e41247d58f6f2a5a3b448148ec919563b346b18eb323164624a898c35274936b6613937aa13b3d648c591892706524c6438dc7209256148938f6f1b6e12c47bc951302ae427461a93491b5a3dc476686931ac64e9278fd37b15923c7a9d2c351274a4092814d1271ede3f6c6b68ecd2a364deca899028a707371c82495851eb2462c8938f6f1b6e12c47bc901b1fb64e0cac28db709623de47ac9583252a449c80d8d6d1d92358c7388dc72092462caa98f6f1fb610dc9a58d191a36347467d91931dee427483391dd28e6449c7b78db709623de43f793951ee151ce95e8f371cba))))) (q (q (q (ReplayFast.packedGroup 6 0x3f366a48d450f5a3f32a21d4431ee132be6db84b11ef2242c5c394931ee23f3c6ed4ee7a24e31346278c831fb6062c6a48d45259a4ba47eb8dfd1bf607ac7ab8ee711053f466578fd0a86350c47e85005a00a3ecc2a690d8a00b1f44802861f26be3ef2a88cfd1014606c4a885551aaa23f42820d0411fa13f9e7f38fd0a6a74d4c7e85369a78a346468e93689b273c7c89395391cce34bc9e28fdb05564d2c68c8d1d1ca2213c6c9937b1a0e4e0c7e78ddb270a449c6c9937b1e3e54e47338e51109e47446978fdb112a347c68c924b28ee3434aa154779c7241cc8eb8c411cf639fc69f9476a4974e0c7e78d071b264dec9a5924b1a0a4df4a2090bea70b524c67d926f270a4c546f48e39249634149be956f217d4e0e78f91272a724e0c6db84b11ef24a546b28eea9b27449c9c18db709623de46c992951f9e345c6958f151e3e54e47338e51109e4f146839385262a38e4a8f924b26e9364e6b28d179a3a346469793c524de3c5478f91272a72399c728884f1a0e345ca9b8d929e2b34bc9e28d191a3a3c544858d2b1e3e449ca9c93c524c23f148368cd11b824e14a0d95030b8643047194f1599f649ba9c1cf1f224e54e47338d2f278a49847e2906d1a32347466893831ca2213c67d926f270a4c5471c8f152182242ca818dc10b8638ca78ad1271e3e54e473393831ca2213c67d8d1d1a3234bc9e2926f270a4c5471e8e391cae30147bd925124c23ce47e2906d19a243046b18dd1063e3c542a281ab21fe44244a1915ea707341c9e293832a3e3ec478f91272a72399c728884f24ca371c37c8d1b1a3a492caab8e871e3e449ca9c8e671a5e347c68c8e7b1ac6475c68a95369d0f3744307831f0e123a1ca6c91271fb622549a5918b2312477409390b52925555e8938f1f2a72399c728884f26f6364c1a895469b27449c78f95391cce39444278ee9150634bc9e28d1f1a3234746e8860f1b26449c78f95391cce39444278dd10c1e3ba454193c524ca498c68d8d1d19a24e1418f870919ea2234aab4d93a4de364c68991d722664f1493292631a3634746688a671b16372a899d133077e3a926e5ccf50e114e0e78f91272a72399c6978fdb112a347c68c8e51109e4e0c8c59189292630f46438e3902ae475c6e58e7b20e63a8c6e8937b20560e8469593852a054e0e78f91272a72399c728884f084e30148859383278a3f148608dc70df253629c1cf1f1cce34bc68f8d191a92346c16e93831d8243ec028954f1c72475a9e2cf1f224e00349e28e6d270254e47285381a70257cc785916926f6371c9ba901106aa4122af9cf0b1eb2462c8c48f1f278a39b48b4937b13821cd48938fdb112a36dc2588f7919a24e04af9935d1e3e4f1473689c10e6a33444d69362a6bb524c6439363173a24c49ae55f3a2d24dec8938fdb171a3f3cac29333217d4e0678f93c51cda0bfc68f8d19270646747378e391cf64652785d16926f6449c7ed8b8d1b6e12c47bc8e2f19aa3a829e2d16926f60bfc6db84b11ef24f147858e2f06aa4e029e2c00d1e3e449c9e28e672a7239429e2d34b1eb2462c8ee93c51b8e57ccac29049231a451c70790bf2696462c8ee916926f60bfc78f91271fb60aac6db84b11a3e346c6b8937d1e4e04bca7b9092a28f57cc8b4937b05fe3c7c8938fdb055636dc2588dc71a3e346c6b881271ec25614824918d1e4e04bc6f2908d1d16194c5029147217d3c2e893800d1e3e399ca9c8e50a9ef3a2c5029146a78b45a49bd91271fb62e3466a94aea28f43f41ba9146abe73c7c7038e611cd645a49bd81272be545a60068f1f224e54548b48e671ca145a66839168aa8b39ec6b58565261145a68938f1f2a2a45a47309545278a202ca7b919caa8b3c7c7308e6f1a3e346471c9545232a39ec8ce5169a2d236dc2588f791b8e3c2c78f8e6d1cd6554c78f8e6b1b8e41249ba4f0b9e16449c78f951529ee46742b591271fb62e348818f1f2a2a1b844e0873519a24d44a49890b210a091caa983a11c7244bc95f9130a10b3c7c8939515063e242c842916f2aa60e848684f0b9c5e5614824918d1bb635c47938f0b18c6317462f9127217e376c7ed87dd055636dc2588f790d025324707937529263fb43f7905d127a3dc27f6ccfb231a36dc2588f79224e3f6c68d904f2a023a8c08082a5252a3dc47f7948724d63fb2785cf0b25ee270478f83a126b226b49ba52f7a926321c62f9127217e39bc78f95150dc2270439a8fdb031636dc2588f791a3e3464668868121ce3c2c76883a11c724d648979195173a4bdc73d8f71233a4d2413a9475252935c67378f1f1a3e34646b854f79cf60d44a7b5351a24e3c7ca8a886113821cd46e386f919a246249a8918b074238e489792f729b2293c1239064a10b33ec7378d191a36347495b88631e8247541ce8f1f224e54546b1890b210a4672aa9d1271b8e1be47ed8b8d2696440c8ee94d9231545a678f91691c0e398473595f2a2d3449c7378f1f2a2a1b844e087351b6e12c47bc8d1f1a3233448b483a11c724d648ca912f1cf64674aa292f72aa636dc2588f791b8e1be49e891271fb622547ac918b231240444d692212925554e13a9475252a554a8b4d1271fb61f74155934b1b8e45a47ac918b23ba3d848249161269645a47ac918b23ba3d84ac2918d224e39bc17f8f1f1fb60aac6db84b11a3e) (q (ReplayFast.packedGroup 6 0x3bdc9a1800d262e38e4ad28e5123ae35d48d04d579a3a3ce464c92711692355c9484c73996234746fc8dfb18e6469c3848e991b0a356490f8d6723b1347e61791bf1c364f8494d83a11edd4e16a379024a78b4f145d59024a70734a4839535f8ad64fda7deccd91f9e3c447ac92deabd357a468e8fcf2a95436694794439ede4a62851d60720323fec7139352aa4f544c5c3916eab9333d482c523dac0e347463b8f7f05f227445e082c11e6e3d041ce923d2946476c7ce90e5070e572291ed4bd20b13f1e5508e691f8e48f298cd46f2bb930ae67f8e3d185537d66588df5252955ae6b2956a9af3406c8b8cd191d9150366b2940d22d933d629d8d6519ea45b2975cd1d1a1634248e94cf5916a24fc8ce50fb92b243eaaebce7b059643fa692cbc120263fa47c5520d987e112c4584d119a3a39ac9ee88631a223d041ce84351eba48345658af5001a0ebc29d916d22de3494485888d2bae33d497587090d4a256496152eb95c24baa74acd1d1962552cb02960327ed334621b8cb09a372c446585607866a32c26edc911196153f62a68cb0a11f041c6584fcd971a32c261bc7dd196130be0c58cb0996f0aac6584d29912a32c296dc5d725b5351668e929d20263b4c7f593f6995f3fe480152db99fa576a800c7232001577626c8cff1ca25414aee884eaa0b35ac67f84d92a0940e668e93db001a3cf2809cd1d202553366588895299935267318d491a3a40e473188631f8a003496d8caf1ba140e69cd8bdb15c240e26a4c43527362b842138f932a723942657cfc5001a1c2c72852db8f124b6a846ce1d0142049c8464fdb8e465402931cde3024e55ba9bdcfc51f6d42667fc8e50ab6b3234ada54a19bce30eca5051fba3f64fdaae7c1a319fe38e494395cf12564264a7353939cca4d626c9c3f529194d2e7328e509fff347494e8ed31c723ffc86f4db7a54a28dc8b64d9d99fe4bf266ccd1d19b1503e5e08d09281e342c6ce54939a3a351a61ac14d23171d44ade50c19efe1be4a6c55c59a3a398cae28ee7801a39429e2d299251d486e1fc872724354fce1eb93f2a24f449c2704f1f99622e3480d8f6f28323b22893c6d111614b8e8ef8c7725c63eca6e3cf7f0df134666b68ecc9a3b347468c8dc7224e1be47f48f1f278a3f1477390c11f16462c8c48c351d9a39c46b1926f292636dc2588ee7224e3c7c9e28fc52696364c86093931f9e463479c8cd526f6498c61a8ecd1e063fbc7bc92951fb62254657549399f6524a61ad2631b6e12c47bc8ee7224e3c7c9e28fc52696364c86093931f9e4a546e386f91fd23e2c8c5918919aa4dec75e8f39203632ac764831f186a45bc6a48d4524c636dc2588f791dce449c78f93c51f8a4d2c86093931f9e4a547ed8d29196e3acc6178fd71ead364e7738d93278a3f1478f8db709623de471790c11da14d2e9318ee71b264f147e28f1f1b8e1be48938fe91b6e12c47bc8fdb2696346468e943321823e2c7689393231638bc7e79189186e463494a91dd1f9a524c84783551cde33ec9bd926f186a0e846b194fd1d9a5114793508f9b6e12c47bc8ee7224e3c7c9e28fc52182364c7688e2f1fb62e34a164fcd9b6e12c47bc8ee71e3e4f147e290c11b263b447e68e2e9a53498c6db84b11ef23b9c8938f1f278a3f1486093931f9e4a548c68dc70df23fa47c5918b2312364c7688e2f28663ce47ed88951ee211ac69490250a8a01fc84752639dce364c9e28fc51e3e36dc2588f7924c638bc8608ed0a4c73b9c9e28f391f8a3c7c6e386f9224e3fa480d8c8524c633549bd90c120a626447c58ec92316376c70a9606a4c730dc9e28fc51e3e43047738dc70df2449c7f48fdb171a3e2c8c59189285a0d547e6937b29260eecb034c37a24e3f6c5c691029f9b449c7ed8b8d0ad650b2b03cf1f224e54549a591dd0742530a9b4cd650fb640926edd1271956376c7668cfd26d1376e7738d931b8e1be48938fe91fb62e346db84b11ef23e2c768918b1c5e46247e0856b2925423ea498fef195f15aca954ee7a24e406c7738caf1fb62e34709908f1d92320c9648ddb1e3e50cc9e28f3903160c7c063960722dd3b9e6ed91271e3e50cc6c993c51e7256147738eb31f9a34a48124ddb9b2636dc2588f791bb64dec5c38c371bb64dec446890b195e320c9e2926524c6449c7ed8b8d2036346c68e8cd11c26423c9648ec91d2a0c7c8b887089bb732bc64191271fb62e346ed8d791b2636dc2588f790a8a30dc65791271fb62e347504d79a92635e470993189af3364c8938fdb112a36dc2588f792b0a3b9c8c68fcd1ee2061403f929518aa3fba61bd5851dce3f347b84ddb995e364c8938fdb171a371c6ed8ea1209132be6c991271fb622546db84b11ef2371c7738fcd195e46347b88c37030a2e1c2a2807f252a4dec7f78cd518aa41246ed9492986f30dc7738eb3224e3c7ca1993c51e724092657cc371dce3acc8938f1f28664f1479c90251dce35146a491271fb6364cac28fd71eae326c70993b9189e31344418cd526f6387c7e68c711d4632bc61d8d78986f3b9c7e68eb3224e3c7ca198c8318e2364c9e28f3920363f6c6408d631d9a38846558cb7186e3b2418f916f1a5256147098cd5277252b49bd8caf2a4e428a694d3c51e72449c78f94332036358c7668cab1d920c7c8b78d29190236dc2588f792885) (ReplayFast.packedGroup 6 0x4f0ca668c55190e24c47948f4f23be3a8c891930123154bfe2f98f711ef212c45e090e50df23fa47af8c5127b24a7c60f91051bd2469c6208c3b2786352463b8e1d20ba43c40508f9d23be38f4593912325fe3ba4a6e4f95a09231ac61d8f61278531ae5e0929f183e469c6fd8de318d64f0a980cff929b937a67318bc10be6439437c8f711ef212c47f48f5f253e307c6f48de71bc63e749e194cd19fe2c9c49893011f2a477c90f86032bb9581e74a96072091425e2f990769f5b39fc7d6540191b65002668cc7722973c7c0168d189a375504aa286a528614ade17c92b6ac0f3214b0393f71a3637ec6305607a53e3d848ee4d1b9876469aa7ed3d327aa37128fdc3891c3646faaf4ce2510aa259c6289311194a3eca6facdf52bd132de2f98fc5138239a49ac508d996e4232931ccb724c556d67e695b4a94352846584d299a5247ea893d4fd224d4eee68d93baa5a33f34968518da31a581c8a54ef19de24632630cfcd18c14ed666893b4a963346ca58559b9a52566a7aacfcd1ea93c9e8c68f27025e275484b4f279e4e12c47c38bd323bd541e68e9506aa473474a9152cd985e4b328dfcc2f237d32fe6688cbea7ab3f349ea4db99a3a36e287ed0fd23193f8e7f18cb09be73474a834d479a3a351a9e7cd29279d418e68e9062a8333f34a0c4f999f9a3a82a34cc2f28d157feaff8cb0ab87570caf4533d9a3a4cf2a22d445196150aea158cb0a907581ca4154a3ac0e528a972d2e519615256a4a8cb0985b30b4658555daaba32c2a7dd4fb1961571e68e95c6a3ff30bc8ff54af9f9a52ba651cca3196155be65886531c1e0aac3ee956f1be63e629b8cd1d1b3e4dc2a03cd1d280d376e6ed952098d73f346948c6aaa973474aa555f79a3a57da820d60720814cce7e69332a37b30bc8de55c19a3a57027b5cf6b2bd14fb69f68cb0ab6f3f34adb55b99a5256e2892cd29224956be69495aea98b34a4a624c559a5231529c3d18d1a524e1ab01d603196144768c6911d196154ae694952aabeb3f34afa5459a8b232c28d9cc2f2365439e61790e6a23f447c6584d39a9fa34e2a56d4ad19615216a428cb0a90f521c6584f479a523d1a6a9cd1d1aa5533e69494cea8733f34a1c542d9f9a50b29f5cd2927d5546ea8d8cb0a7b734749ed53b7985e4eda61bcc2f21cd495e68e9256a34f469c658538fa71e32c2988d3111961366e6cd95e89f6b3ed48c653579e4e46329d0d3a119613f067e68fc0a52b4a54af45105a20a57a2878d0f11961308e6119356a33334748cc51d99a3a4762938cd1d24e1496e68e925a9a9734746a551919a3a46427f7cfef23193dc67b895e8a3a734748e9529d9a3a4a7294fcd1d253d417665b905ca68b53f49a251b7a36e32c28e0d1c1196146d68da8cb0a73f57a49cf8cb0a0e734a48394f299a523ca284fcc2f213d4066b0390189b4330dc6d052e9985e4ba2973cc2f25cd45266949148a1ef30bc96652cb985e4b2a8a0ccd122814b267e692c89a7b3f3469e50a5986e429283accd120e9445666891149ff7581c7fd4fbf9a363efa874cd1b21d140ee668903a9c633344718508fa11e43da81fd08f207d443e847910ea18b53f4270520d9a3a367c4e24f4bac0e3dfc8728f9d1e96379c2158fb31976406266fc6a519be4a9264ad4fd192a323c9064fad95c24c3473588751f59395e4e088612232395cac352659a3a21840039265244643146809228a5673f3470b8c8518c149f668e8d6123b13e867bc8f4f09621a8c8ef4ca18582576276cc9531db155ce6588e251bc621544b395729c0337f47008ca0a2f314ecac84c1dac0e53f46f38c3f183a38b46048ca70b7e520c4589179224e2b3c7d0927d256556b6b038dfd1bf63fea830c82d20c13f3e824923699b33474399882d1a95309e6948c26a31b4634af455859aca4094657839cabd357a4ac28cd91f9e56b4b024eff9cba3bfab02cfcf2b0a5814af48cd91f9e440c70190a7246d581668e8f612c09380e6179585190a2bac965560f9c9e583a6bccd792531440e7e68d1d2b0a3f3c85f8cd92bd2440cb0295eb915655e471c95eb002d32866588c2f1942327470155ad9a3a38547099605214e48daa28cfcd28a1561661795e919b23f3cac28cfb2afa48dcad68c2f1a3a55f491b8cfb1a5e22ac37f8ce519c6439cb0290bf1c32396c16e8f3d291a46fc006884f180a109c7fc8eb320da3ce48858feb1d821f6c7218e471c8a4c549a191991ac25794937809d103e487c051916cab5b54c487390bea6872d2494855e99f9e57a49a19236abd334746948c2f196257a4ad693f7190e4d7c61d8fbd1d86452475188d112be4b2c67992e9276e37e47599585190234dc657839d20494d0e9af8fcf19b23ef49a190bf2bfa537cac252cf9f9a34f49678e1728864a3c1ff868f26a54d0e66c8fbd1dea3f144e08aa11c7256729afcd1d2b5a3f3c66c8fbd26be56146978e65268634a468e95e92b5a4fdc6438c3b1e5230bc68e8fbd2bd256b466c8fcf27ee4d7cac28e6521ce42fcaac8c3b27060fd43f3948d1e7a003442782dd24ca30146e7910b27de3914ace8ce11aae453c7238f39084e32c46438c3b1a3e3acc6398c811d463acc9c293c498e731cca56900b27c24a6c6ff8e2109620a1c89191a71d9a3de48069505048a4a5a9a1d2371c7e3bd455088631f8a))) (q (q (ReplayFast.packedGroup 6 0x486ca91517d9cde33ec809957910b230341138e8d1d124a74a8684d9223e005c6e792111eba3b94af58953115638e47698e6d2186306c6778ced22fa34846d983bf1cfa0aa48cd8c22a2fb39bc94e8ed30e124b0c6c495231846144c92e511f903e487c0fc91d92a4739046b48d2c9d1f404c5e08c7723be30bc8249237185a402a850d0132af23eac1138f6d1d1a3a2494e950d18a204841a8890b214212c49ec94352a260c7c8b7917323163d347b850a1a0264e7c5e04c91a33e50cc648516b9c5e3b42672d29d1b7633947688f611c5d33967bf8ce519f6404c5e0929d1b76378c70c905d1ec2412487390bf22d63acc8508e9d20262f0470c8c4b1d1e320c6f1905d1d56548c178911f2026254c74e8eab18a2175c96d917d2a66303400b8fd71f5245dc83f8f6b06863c9a88fd295187e50ac225900b0962447c75184bd02023fbc94d8bd31bb6325c46c92d8a23f1bfc5e095db1db6447a850ccfb20262f047b88df525ca24f4596900b253612c41dd90a126ad45ae7b0904922d648da850cfeb20da30aa672d2df202545ae70c91bea10f1bfc2eb908725b53f3e70d8e171f9d4e4667492ff1fa2550480bd01726194e366748e6325fe3f44aa093dd202f3b5c4318f3d9e820e749484ce9a01631449ec8f7319d23d348ed919f1cce3f4429d916d073a3fe47284ce999d2432c79e8c5127b2406c8bb91031f163fa437c8f7f1ef2416480b8e071cce396c7328c771b8a4cf44b38e2509ca450481d8cbf11d635e47648f87194a2f5c9c6939119614e368ef8f9d271a09d433d916aa02f440c6748f8b1fd21be482c8d651e7a3dfc86590171d56339463b84e50f0e15d499e91df1f3a26448505017a20633a47c58fe90df241646b28c5127b23dcc29d8fd1202e440c6748f8b1fd21be482c8d651e7a31449ec901b22ee3f444b38e2518fa2f047088dc52b424f6c0064c7da28232fc6bc8ec917ae40ac4c891dea02f31dc8cf916d073a3fe47284f3da20633a47c58fe90df23dfc79e8dfd1bf6405c805885518fa402c8818ce91f163cf480b8e071c1a503263ed05918fa3594aa0853b1c0e3f448cf8ea522da50c436195371d5a1df4ad68f9c98fb31dc4b3931118fa469a80bceab1bf6381c7f486f9290a41646b290171aca55047038fd11c221e1c6e291df05ba26448bc501799ca31da79ed10319d23e2c7f486f91e7a393c7338c77202e4164af4878723be402c64c948cabd33cf47338c77201657a4712896719663272a46cdb92bd1405e79e8e6718ee53ec8054f3da0163cf48ed940d1aca38347558ce49e7b402caa08855220633a47c58fe90df23dfc7e890590a76359479e910319d23e2c7f486f920b2402c42a8fd11c4a259c9888ca5193a3aac3c391df1322405a79ecc77233e3a948b694310d8629c473d95371ef63ab43be90ff1f3a3aac7168de71ff533968cf95411fa214ec752916d286229c473d8f7b2b0d50368ed919f194e55047e88c950a763d348b6839d1ff23942706d1db220633a47c58fe90df23dfc6b2919f2a823f4429d8ea522da50c43618f392a6e55143be9483a3be520c7ce4c9d997e35e462891769fe3273c33090ff2212250c7f8559185ba1d44ac84ce999d23fa437c8fd1193a37f47038e1b1c1a31dc6e2919f2b4200344278f39201655047f1853b281a416264ed00b0f5a46fa674cf5f19d2402c626929f23121eb464192e903d6313c6294ce9a5ca402aa85cd0b1a12542a701ce7f10ea561ab02cf8b0df23fa2a9cd55d1f39440e62893d9220631dca9c929d20262f04b0294871b763d3461f8ed3233e32bc1ce93851d46380c62893d918ee54e47328ce92025380e9fb8c871e51440eb0294fb2015581662893d9253a58146dd8e6528de440ab02d60518ee404c5e095732015440eb028c7720262f047df929d1da6404c5e08dbb195e3944674839d001a30149fb8dcf18765284ab68df3298a0a1c7da8f9d294e4a527dfcde31c3a52c6272905cac0b4a747698c5127b2404c73395392c0a31449ec95391cce404c74692df1ca233ec006884f20da3fac751890b0dd21f6c8ef9295165a049c7a7834f29623efc7568cbb2a8e3ecab02cdbb1ca233a40068c0527ee373cab683a11be548a66f39228a773384c9dc52298a5a40629a3c9911aca26ec8cf934720ca50c433085652a8d3406aa089911aca26ec8cf8e7f10ea561c9a3866127d250c28cfc5132a81575e7e288611e82575c8cf94712a81548670395b71cce39847358e6d1d1236aca6c92de9b3f22d449f9430a55331449544c2f98a24aa69ec8cd51f31394e5e091df159230ec9f54d61800e099473e862f1ac2394c95454dd9cfe05b4ac39540a26b144c6b2902522da1c145bd95471ba144ee3c4913aaadb477c5e08c3b20e53b8699f8ee11efe416460e853b2a36329c2258c951f3a48748628fb31c7629dc7568e832ada44b43149134a317236caa04fd1a8de06c40518fd127b14c062259494a99b386c8df8389201537a6a34900aa5ff0be4aa04ce18362028c6e853eb92624faaaa5cc771c2e56da9e1c1dd2a81307e5e085f321ca1be47f48f5f253e0b0460f93c327ee552c7b090489f2b2f042f990e50df23fa47af929f15420b0460f8e951f2a17cc7b88f7909622f0487286f91fd23d7c62893d9253e33846738c1f25fe30fc8d38de31bd2) (ReplayFast.packedGroup 6 0x4fda93fcce524c64a7493f928f299e36ecaec8ce524c649fca67901321364b7aaeccf712bb2404c67e8bc1165a378c82e8e0721a5533e947901317824a7476990bd27ee30ec8395373a0263a749b98cb0a4ff339480987232026508493f92dea4c7339494e9263299e5264a67926319ca404c39195d905825402a4ccdbb20261c8ca1055d9a0263a3496f54cfa4c6339494e8ed320262f0439194cf27ee0b04aec9013253a3b4ca6793f705823bd477b8017293157666dd8df50202571caec54cfa52a4a746438c271b7632dcad78f70996f25fc8098cb71de9309e80991251781498e9319013253a3b4c61392951dfe4fdc4a98ce5299e17cc3918cfb2b8e455a77fd013178230fc56493eaa99f404c5e09295187e4a747698f711bea13f46dd94cf214e404aa67d3eb27ed498e6729013184e3dfc5e0929d24c64a747699013214e4fdc49894cea4c736ec8b592df20920b044a99263217e3bfc77b80171df9426e16087232b8e4b6a613cce51efe404c613904921364af47b893c925be39a477a8863275a43246eb54cfa0262f0461d94cea147410465a90a2a793404c5e0929d1da64fdc61d91df252a1c8c64392df279238e465b8baf0f9243f4a218fff1e6642fc74589511c2223ac8528da11be20974aff929aa57b4a74769909b27ee4af48ef84b120262f0494e8ed327ee52849ab8e3d19fe2c9c809872325be51ac9e452bda52a321cad7509ba0262f0494e82c119f6429c6dd8de30e46254c84d89530e4633ec16095c722ad426e7b88df50fb6426c00b8ef7257a4e6470394b12885309e672929d1da6404c5e0916b214e56e49fb516ba53a3d846dd4ce59a0e33928a5d14b2885333e063945099cb3dfc37c929d1da6404c6728e39199e4fdc8b58c2720262f0494e8ed3199e4fdc61d8ce51c723dfc67f8f6921ee3394809911d150e573a88ecce52026068c88e929d1da6333c9fb916b178230ec7bf86f92ada12c49c390490ad656dcada95b32b36291ca168e071f9e3b449678ebd26063cbc3e489c107d61f9c1fa8c2924ee3fbc8768b4726f14e1e67f901317824a7476993f7187638e491b8c37270e42fc72f87e707ea3c348a7913f26ae27046f3925f24d2469c74f8e9921e93da67b894a12b7241cc8249237186e4b9485f929b2016397c4958d9d09624bec6e79357050e541a613d2952b5e3dc46139013253a3b4c9fb8bc11ed256e48244f6992fe404c0d18bc1253a3b4c9fb8c3b1c7248dc61b938f1e52315485f8ea31cbe1f9c1fa959d227e3da47f78fb50ba612c4090912b1bd226ec63b4c27aada12c4613901303462f0461d856b2b6a56ccacd952b1da23a8c7f78f2f05c205343a887e707ea48acade4c27a09248dc61b8c55217e3fbc72f87e707ea44fa88ed0f7253a3b4c66793f722d6404c5e08c3b19ca3dfcad78f71223a4a747698ccf27ee45ac0ab8c2719ca404c5e095af1ee2068c7a390f718763a347bf8c512b6e566c6fe8e071bf63f3c7518237250e4c0c8c689c11f2e53ca88ed049246e30dc79490bf1d46397c88e95cf2ada12c28b5cc8d191645aa968c56b25a23f040168d78a1ef3dfc6678eb321ee381c7e78ce5253a3b4c9fb8dfb1a3e3dc498181bb1efe333c75990f71f9e381c94e8ed327ee404c6728cff178230ec71c9315275a559c4958dd12ada12c49ab94a11ee2068c66c8c3b0f92510c839928e99b344644e083eb1e723364a21928f27d63a8c6b293709a3f321c8098bc11876469cadc90731e5221548248ea3246e347c9f0929b298654547b75303a53a3b4c66793f720262f0461d8ce503464a1c9ac87c928864f3c947512d8fce1f2489650f7a53a3b4c9fb8c872b6e412487b9236999f339471c8e8d1cde404c667929d1d1233ec45589532af25434af58859181a005c113906d1d5a4c0c90a8eed23963bcc6e792511eda447c67290132af2005c7bd8dcf181a474442c92111eba333c83695eb26063a34744929d2a1a254c4558e391cde3b4c7d590a11cda430c60d8ced02da0e8469f8d6d1cf635dc9618fe523ae308c69087091aaa3e3a850cfab19ca404cabc8e8d1d124a74a868ead1dca254c7bf90a11d1e12c48be8f7f19ca404c4a98e8d1d124a74a868fab21423a3c2588bc1187e55e47568ee51f4a53ec653844b1ee2449c2a28c351fdd3e965e0929b2946546c9ab809d1d9a4f828bed4431ede4a3c9f08bc1187e329c22590c5224e3a8c27e8fef186a3dc288fd29509b224ac593911f22fa487c7d28d81243e32d488f8eed242a3d74809895311562f042eb918b09624d5c6f3921b19de33b45cc90fd265e33bc720876b1a9e421c34a8db2a65f4cbc86c8ef30d2a2acc8eb8d211a4e1c245378d8f1ed543668438e992146189456790d89b0335943ed91731b0239d45378e9f22c62d6c67794569f4b3a348098e89253a543426c957910b239bc71c8cfb1156254caf58c0d1eba005c6e7921f22fa089c88f8b271f4a3a747378cfb202655e442c8c0d044e3a34744929d2a1a136488f8b2712563db400b92511b9e22ac71c94bd1eda47646b4960f1ad22e6481e91191c9e4aac3c18f12ac1f583c95587831e253e967b885d71f4a3ea494e8ed3202633bc67694e71b5e1dac9978c231b6649746908d890e113e9683b960f1f4a476273acd511ce93dae8b18e9ea43741dc85b91d91666)) (q (ReplayFast.packedGroup 6 0x36ec6f18e95234e3e5461f8fdb22093a266728f79096231448bb921920262f0494e8dbb1d12510cab9900a9d13486496f8ce51ef212c4ab691df253a48646dd901317823a246728f79096231449ec95151bc6402caa08855234e3104485919f0a76351485c916eaadb31446728f79096245dc90c916b1b564a746dd8d4127b23b4c8098eb12ada4fdca42895321a641248729059165a3dcc3ed8d651db2383c70e9443233e50cc85d8ce71c324094aa08ed114e24c4c4ac8f2ea1a733947bc84b121a64a74769901319ca3de42588eb12ada4fdca428953243236ec6a08c5122ee4f645e090e71c323f5c80590bf237e2f3c97283891d664414a2194330a7652f44ac90bb04fe339c90e50d3a46e434c8054ed9a0262f046f1905c9ee733947bc84b12016434ea429013253a3b4c6728f7909623ac4ab693f7178248646dd8de31a8231448bb90d319ca3de42588c5127b23dcc809929d1da63ac4ab68ed927ed434e882957310aa510c8d38e6b1882434aa42cce51ef212c490c929d1b76404c5e08c3f2856112c80552199a8231446728f79096245dc9ec901317824864a4290e52576477c7eb900b292a22ac6179013178231447bc84b122ee3acc77f8513288530be6178f79096230b4a218e6d192250cc60e8f9d1c7639fc0b69247228530be6179049214e48daa4acce51ef212c495d9013253a3b4cab693f6a57748646288ce51ef212c48bb901317824aeca4a8e6d28863bfc8055495a57633947bc84b118a24f648bb92192a26404c5e08fd72016112ca4a955d1c4a38a47ce94431f66380c6b18cc2a57731446728f79096245dc95d94432432404c5e0929d1da656049fb8d41290a4394672938f1f3a0a1c7e38de8a57733947bc84b124324a74769958127ee404c5e08c3f2016112c95d8c8b234e37fc6fd95ff04ba4b2a95dcce51ef212c41d08eb318a245dc94e8ed32b024fdc7eb8d7307d6404c73695d725763504a4290e50df248dc76890490ad657f47978e390fce44baac0d013243231446728f79096245dc9ec8bc12a26242cac082271eda42f47b990f929b942f66728f79201612c287cc44b1d66144ca4a8e252885537629d916ea90b48646728f790962476c62893d91ee63d348098bc1286652148cf8e6d29ba218479c90f8a90b3e746f39484a4333504672929d1da6404c5e09219220a416485e95eb27ee30ec74692e510aa48dc8d390491bf615aca2c4e8d99ca3de480584b0abd7350490c910519ca57ac744901312a622ac7468c511ef212c48bb8bc1253a55e4a8691f1002e3ab41a88f9d1b9e3ecc6f3842b20323aac2ba8c1b1cda510aaf5cce52432350488290bd20b23de4258901323be4aa4af59049246e30dc85f50bda53a3b4c8098ef51cd22a847e289c1217a429c9fb50bd9ef212c48098bc1294255b4a558f9ca43333947bc84b1253a3b4c80992190e4642f49fb94212ad948666a08ce5243243946288f79096245dc94e8ed3202638e467f90771256367498a92fb1b9e3034abc93f71bd2510c1d095212a0d41de6a08ce5243243947bc84b1253a3b4c80991df2ada30bc9fb90492bd648dc61b90be9bd3321c6288ce51ef212c48bb8de91f9e41dc91b52199d1a31447bc84b122ee4f6494e8ed320262f0490c8cff1c7231447bc84b127b24a747699013178224ac89e9315073a3034abc93f7187653147a79513294d4866ab693f72a1a22ac6488ead164e510c7ce85751c4e379c2158ffa9a8331446728f79096245dc94e8ed320263504805921927ee580cab68c8725be068c4bf9121288651a47128e39216e33947bc84b11a82486494e8ed327ee580c96f90132ada38e44e08dcf1f8a3bd472b911b20b142de85b9359229e2e647038e691f0e4b447688e571b563cbc82c88eb150e530cae78ebd1d66445288dc92b1b39395e94e8ed324324fdc6728f79096235048058c5122ee4b7c890944328d248dc6438fcf20ef4b4482452dfa5be404a890d0131ef212c4ab68c5127b25454a9085c32a821ccc1c381a32241580e8098f79096255b494e901317823de4258900b0896580c6dd8c5122ee550483b94430f9239b439981a3070e4f64a8a9121a2421f2473687332026068c1c38f8d1f2e395a890cd7307d612240769121203a39ca6b9d27728e248146b95077a0ee404c94e8bc10896580c6dd8f79096255b47bd8fa92026068c1c38c5122ee2f044bf911b28861ccc9029471286941de5389013178231447bc84b127b238949808eb320ee14eca9350779ef212c4ab69012a23738949808eb3170e446a8abcca71c521f148e053bb995a02846bc8ad52775520e7bc84b11d56170c3659482a43333ec80986ff19ca3de42588bc1253a550490c8dbb18a245dc9ec895322ae216411390771eda3a2c97a94430e661514a19853b22dd4bd667d9157044e3db46f18f79096242348ef918b0a76549a90cd0130dfe3de425889532af257ac42c8017044e486483b8dcf1eda2e6488c8545070e462c29d931322de35f497a51199c7239b43e491189a8331446728f79096245dc6a08fd699cb4a74769901319ca498c93f929526e63dc42f98cb71b76309c9fb89532b8e33ec8ab54cf9d0a2c6cad855c78be61c8cae34eff9c4a4c0265bd29d1da6404c65b928f1dfe429c9fb53739d224a7476990131782521c6dd9373214e) (ReplayFast.packedGroup 6 0x3fa437c93d32a8250c43528e7920ca3714a7e8eab26663d2c43a91de9c8f21d47a58bc11a8d39e640d8e791cc2202c72390faab93404c8058f1318ee367c8cf95410a763a74ae48bc1291a3f348098f41261a4d2c7c54fcd873a001c8b68d6328621a949a590651f164c347e68acb1ac650c40fc8c5127b23ecc66a802d23be31dc9528fc51e8221841ce94712a4e34427e6cfc51a22477c7e68ea0a91b3d645e08f1318ee367c8cf93912a8214ec788904920b235948b68d4707394e360f592e89e273d64aa08f111e2635946b1905928624e3497f924920923f4476b4f13aa823c4c17c8ce9291a4f4c924ce17190a3aec62893d919a23182a46d013237a3e2a789d0131e2652348098f1319d2402c75d92491f164f4c6688c5127b15236a468ce927a6321470b8c60a91b46f47c5524992ce320c70d92e6a71b3d648098ce92016259c75d8f110df241247e78fe9190a3e2c84f8c51018e4f646688f549e273d6480589671c4a55047898ef727ca4f749c691031c9e39a4924948d24923aec6688c5127b15236a7e914127aa3d7ca4693231e5d49267ac900b2a822b2c7898ef71e6e4f747348e4f27ca4e34881924912ce389429d8e9d1e2238bc82493d31b563de482c8f5f1e5e52348a0903b1d7a3ae4475916d24ba3e1c3618e9b19ce1eac8e68ef3211e40fc71a8e9f1d463a6467e8a6ea91b32642728787267a52348ef4f13a016550456589671c4a14ec538916d1e263af4751842f23be1e1c8a090751c0e3ae495b8435243a3a6c84751039eb2385c7088dab1e5d337e7fd8de526795726809900b2a824b947c58ae1261a3f147a0839d2b92337c756954115c24c34735900b2206575c8878eab2af1440e756900b23be34b47ac91df2a822b849868fc510c239ac9c88f111cfe440caa08ae1261a3d041ce8fc519e9440e82c86f920924ccc79789591b3e442266fccf525295726809954120164b947c58ae1261a3d041ce8fc51cd6572437c8fe919bd34b67ce868b1b75443e43a95d699bf404c80592e52a82144c7c593dd1b3e402c42a954110c63f147a0954710c20e74a1886a516f641948b78eab1d462b2c66f8e9b221d569664a8f4ca6971eb47f955799f3a36ee6f38223243338b47fd4dc79b8e4a7a769cf7f0df23fa47af929ea00751bc80153f59cc62b2c9fa4dc79b8e3d7a94ecad51af1353e006884f1b66353c93852879b56501a7accf592025371e6e38fe8a027404c5e09287253a3b4c90c93f7187641ca90cd219202655e46dd52199b76486442c8c0d044e3ba49a595a51c7233ec98a8d77243d4a1e6dd9219250e089c6968ee926954a1e9438dbb2af2404a943d2191b7639948098bc118a24a1c25893d922ee440c8ef9123200632bc813800d180a0e747b88dcf2a0e3aac1438f9d26324f7c914905322094c6690c910318a24f646dd90271ee2448c801800d1cca30146e79507050e3e74657839d109e50d498c910520165504aae8eb325214a1e94e8ed327ee48646dd8e6520263de49438f79253a3b4c9fb8c2b184a338482e9219202636ec0d18bc11cca40749cf4c2b9ee2321cad75287a52a4a1c6838f79252a321c90c9013178230ec6dd8e65294253149ab8f291fde559c6158ea305c206ec42788c70c7237ccad2907b03660a1c9bc8dc91276032c8b152879ee2068c786928726ae35940c2902b1af63ab426c8dd120262f046f38dbb034648640dd93932082088c94d4d7ba43236ec732901303464a1c67f8e39262a1b0ca009378a453004c9144c25a432404c6dd81a320ba39945e081bb203a4e7a82ecdbb20262f04786938f26ad428e75590a299c348646dd8e6507d63ba46708e50a01f3e747b852c599fa1f6c7f54d2d981a338490c4dbba53a36ec7698d2d20262f0494e91251b7534b69fb8d2d258a403c90c946f2531403e80790131782378c70e905ca58b404c5e08d2d1f7e314496285450fb6242c7b891051ef212c48bb93bb23bd4b1667d921920263fac60682271dd23db49628cdd127630946e853bb824e4eea807cc5122ee12c47bc901317823efc7b8835f01424d5c9478121201d34b667d92191a6e34b490c8d3719f6404c5e08e4d1cce31dc2588f791af633ec6068d2f262935ee7f585450fb637d2696ce51001a41b490c90131fd62f046f185450fb637d47bc84b12206441461f91a70896402a725c60309ce3742697c2271dd2303467d92191a5e39449628cdd1c96188c6e88d7b1a59409e80981a32432448c4bf9003204e4e4a6a0cea31d5a1c148625219a43235046728f790962404c5e0916b1d1243948248e95246e3a546728f79096255b48ef8c5127b245dcab994432a2a35048098bc1201655047d68d9aa46f48dc651900a9d2b48648b58d411d1243948248e951fb648da74acce51ef212c4ab691df253a48646dd9013178231448bb916b1a823a2487290491d2a55cca2193d921ce3864a1590bf187e39848828d01192243c47ce5573aae633947bc84b1201648648b58d411d1243948248fdb23f648daab9cce51ef212c4805929d243236ecab9835f1f3a3aac8b58d411d124394824956d23be404c5e08e990896328c88292370e464b7c1dd8cfd0cf60b046509377209d55ce94e92191b7638748098bc11bc641727edcce51ef212c490c916b1a823a2487290492ada477c8098bc1253a)))) (q (q (ReplayFast.packedGroup 6 0x14ec7cb86f929b239844ac881b1e7641944058861000e4994939922319de45127cbcf1321ca3e5c82c4eb7a0263c4c2e190e50df23adc7358e6129b13ade8098f130b86439437c8fe9220a402c7b888751f3a5574aa0919f1d76554475b8f831e26170c8828f7110ea3e74a388d09271e35ca7c1cf8b1f064f746288bd910c642b49758fb323ce2f026b9cf1321ca1be47f48f5f189a313c9a0d33d23664d02a38c3a11cda467caa08f3b28e235cc43083eb2a0d324e8c587c91cda3cec3e4918b2aa20c7caa086a520ca218464993da9e775544aa094310a76358c73d916d1e7643fa943d1dd25524a1a7cbd4c72aa2550429d8f9720265504a30853b1fa2531caa88d631cf645b43618a712396551c7d48f7b21fe41948768e071cce357c9658b8723be4e447c58c8329b2312c6678daaa597404c88b8e73145253648ef8dab272232147c58ccf25953e5ea1886a520ca21840038c931a8d5186aa094c72aa235940c29427286239eca30818510c2198479c8f9727e645bc6ad9116a8c341946af8d5922de1b0c53893f328c13f46a639551258355047358f0727ba358c7e2943110c24b029c8d39127a555466289550a13f0e2484f55519eb2404caa891df1fa23af47898f1127b250cc63b8cad25663e649e9904921ca41648c58185068650d47ac90131e263f447888ebd2aa2477c9ec9433195a4acc7cc904921ca41641a1818523164f4c63b8d7f1afa34647908e230d8609fc8e68ef32016550465291fb23823e2c7568acb1fb2487452c8e9ea86b50d46ba8d7720165504ac4839d1e723d04ad88e4d27ba3e2c70d8389237d4ace8098ebd1fa255448ef93d9286632b49598c7722ee3c4c9e38f7f21ca3e748c58f9927a6389c70d91031f164f947a0839d28025502713d0131472389c0c2918b2282402c7eb83892b123e2c1ce8f412002351a9e3cf591e223e6482452b39eb23c4482c8f99209132b67ac93d9286631dc8bb955123be3f4475e8f131e2232b47d98d791ac635d495993c71f5650649e98e2f20923d7c87293b51e26439497f8e3f18ee477c6568fb31ac639c48bb8e3b1e26439497f8c7723be2f0480085f30e4630fc43184351f8a2704aa08fa11ca60e1c7348ee09c774eecae48da91cd238ec4318fc5232a33dc68191d2a76b3e742df94a314724ed45e090e91c3a24a4ae48fd51e9d4ed62df8a39276a331c87453c7a7b250cc63b955123be32b48bb8d791fa248f6809941925ce4f4c7c54e53a53e477cae491dd1ca648f49fb4fa1a2ee4eec8ef52e79c36320c805838925cd4ace6b1943318ee55448ef8fd11d7a3a8c35192b318ee3eac7d052b3a5664f1c7ac90131e263c4475992ff2316439437c90491f9e3fa4a1c8f8b0c6a322483a8cc928a14ace7ac8c771e9e4acc7174fa19eb21b0c8e6839d1d463c4c7888cf9283238bc8248fa121ca1d448b2814d1a8d459613f8eed073a45941708d46aaa35544a8993d89e273c4c97484fd23be43ecaa89134a1f743ec8cf9344a1f743ec7f486f91efe3c4c97482531e9e3a8c7a68f391b3e35946b18c212339367e79c86e10d86367c87d8fe90df23dfc78992e904a63d3c27e91df27d246745338c211a1e21d48ed4f4da2de03c4aa04c21a1f63fa437c8f7f1e264ba41298f4f09fa477c533890104fe3bb436191cd073a3a8c67c8c2105c2351a6cfcf1325d213f48ef85591b3e43ec7f486f91efe3e746288f4d268a3aeca228cb5195650d486286c314e24b8c7bd8ead20165504716955d1fc648142bf90cb271e337a862d0fb1fd21be47bf8c51268a467c89a8f131e9a4ba41298f4f22da03c4aa0544598a251148bb90c51af15116628934521f63fa437c8f7f1f3a3c4ca228fb31cf6467c89a92e904a63d3c27e91df1b3e33a478194fd14e239847bd910912b25502974d2e92112391c87d8d9f19d23e649e952e99c8e3c4c97490fb1fd21be47bf8e471e2651147ce8c51196650d49a2919f226a3d3443a954116f651c479d916ca5d3477c8ab900a9c8f31449ec90fb1b3e33a49e98cd5211232cc72350c59966391ea1a93d921f6367c67493d319aa477c9a2919f226a3c4c7a691771fd21be474e8fd716f645b41ce8a711ef651c47558e46a113477c6289345233e3aec89a8f131e9a45dc6cf90fb1fd21be47bf8f791f66402c7eb8ca70402422464c93451cf636e2844c53b22da1b0c53892e327d23dec7568f9d240a42248628e2d1f0e30fc7f181cf1782432c7fd8de52b914d167898c7729f6402a89ad3d91e2650cc63b94fb2015367e78991db1cd65504570900b040243ec7f486f91b3e44d478991db2a822b847a0930ca26b0e74a438863215a44d4a188b7b1e0e3d348b78ea32689521e570930ca1f7404c87d94871f1639ac7898c511e9a3c1aa43d4871ebe4a7c8c48c4d189e314c64181eb25d21eb48055487a02643ec78994871e96418c7c595452a823c4c99f8f07194e5692aa2d0131aca43ec7a58f8b1e26521c8318f07a5fe55046cf8f069e974b9480550fb9e2631dca7d900aab934a7c7c450cda19a542a9c8d3331b893c4e80595411d3a14ec7898c772722467c6cf95c91fd21be47bf90591aca45b41ce86c314e23ce49118f7b21f63d2caa2953723be3ab43be8d2ca1f73c4c63b919f2a82367c29d95c91fd21be482c8d6522da0e745e08d469e97) (q (ReplayFast.packedGroup 6 0x4eec5e092eb10c553f69f294fd19a231449ec55399eb24eecaa09003159654e477f853b24ca31dc7888f13189e313494f933d18a246249ec8c5320b23e848568f6120924394a93839d1e823cdc3f7940f187a321c35b8681229141667ac8c5127b2400c77f954124ca31dcaa88f1120b249246b690491dae50c2856d5511dae398ca1890ad27b94eeeaa090031dfe14ecaa88f132776477c8828f5927ea3d7c9dd91df2a82400c56595391dfe402c6f6853b24ca55447888f13194e30fc2258c9527b246d47ca8f371e8242b41ce94312a4e3b5c7545105a20a2e1c8b7839d1e824004a494f959e263e548d38de32b914fd69dd91df20063bfc8058ded2a8214ec93295511e263fa437c90e520b22e1c6538c3f22de32541ce93d91e824fd29ddd003201637b4aa0926518ee554478993bb1ebe3fa437c90e520b2329c61f951b192a3ecc9ec90ad27e94eee9dd8f591d62400ca9c8eff201655049328c772aa23c4465392a92a3632547d08fb32b92394c856959720914eee6288f5920b2400c77f954124ca31dcaa88f1127b235b4a188fb31dae2f5c7cc9048a7eb46d49fa93d29adb3d6482c8f13220a400c77f95410a764994aa88f111ada358c78f916d20920e747a093f4a007404c80195391dfe550429d900b24ca31dcaa88f131f16432c7f486f91efe439482c8ca72776404c8018f8b1fd21be482c8f1321ca3dfc86595391dfe550429d900b24ca31dcaa88b8722de0e743618f391ff2379480995410a763bfcaa88f1320063e2c7f486f921ca2e1c8b7839d1ff2402c82c8ca71bda499461f8c9527b246d49e98cdd2026400c7c58fe90df24164aa0853b1dfe554478990e5170e45bc3618f7f2862358c9f4938f1f39379699e8c5127b237947b08cdd27a53796a188f1f1ac64f4c9f48f9d181237941af954d21323ab47279308a777477ca8d93bb183a30fc2258c951f3a3ecc7418d6322da1b0c8e6931b19f23ab46a091271e9e29648b253bba67a31449dd9176a36b31dc70f8c8519a246d40a38f54a0074994a668c76aa73404c77f95410a76402c9328c772aa254e48ef900320b21be46278c4d1fd23d7c94f9189213e3d64801905925ce3bfca9c91df2a8214ecaa88f11293a3d041ce916d1ac650c476b92a92091427e7c5900518a63d6437c8e251e22320c70d909f23fe0e2465180c71e5e4c44a288e5f19024124ad0916ca0073bfca9c91df2a8214ec805926518ee5544a8d8ca72006402c6538eff2a72477c9328c772a364b9caa09551293a218c8568fb3192a2f049755003a00632548bb8fb31af2358c91e916d195e0e72801d01318ee546caa88c5127b23ecc68c8d631e3e45b41ce8ff91aa640147c5900327a540166418e1b03d6427a973d0131dfe54e48ef954124ca31dcaa88f1321ca441437c951b1fd24b9c7c59005215a31447d94effa01655049328c771e263acc17c88db21ca441437c8eff25ce3492a9cd5392a8214ecaa88c55170e45bc79c86e1050e04848954c55a02654e4aa0853b2016499463b95511e2631347b890e5220a1be47f48f5f253e4b9c8c48f8b200a3f147a089c1073a45bc446890b1e9e3154a07844b1cd243347ca94aaaa73404c805954124ca31dcaa88f132a7239cc4bf8f7121ca44147ce86f92aba3fa41c48f8b200a3d04856839d1a7250c2739cf132a82402ca9c853b2aa239ccaa08f13239634e2739d4311ac6472c8b655399d66236c7b895392209472e1ce86c314e23d048e58fa91ce640148848fe90df243945c3907f1a8d4426809926518ee53347c550059cd24f7269cd5410a76402caa88f1322da45bc6408ea3170e242c7b890e5220a3e7437c8c091fd23d7c94f91891a7230f461f940e9a7335b469c900499bf38b46dd8cdeab430e747fc95a09dab399c4ac95a11daa4422932cf592aa23c44789926523be550480592191d6e550429d900b24ca477c8cf95511926521c7f486f91efe41647cb8eab0d96520c7ce8bc11c5a52a46048d4725d6437c7fd839d109e37948b692871ac650f4a185487a026324caa0853b24ca477c8cf95511ebe521c98695412aa21b2c73f92c114e23dec87695871cce4e42960cf5920263adcaa08c93290e402caa8919f0d964b047c58ca31f2e39fc7af853b24ca477c788916d22de358c2a2943118a244ec7d990490d1e581a986d30d1ebe4a7caa0853b2016467c9a08eab025e3e248ee8d2919f61514a99530d9f3a4a549868c3f253e55447788f8923ba4f3c4a99224a61b3e2c9869017086a3f148569391203e218473c9430a4333dc487291050df2329ca039219183a30fc2258c951f3a4f6471e906d1eb239fc805919f2aa23c44736914302da001c79d8caf1a3241243479156a0db4aa48248e6728563e248ee8d2919f6254c728800d109e41b498a8d4122b548667ac86f91fd255447888bc1290e4bac73692a9109e394482452258a8a1bfc9125341a95236eaa43d0131ebe34245e09487189a313c9a05487a5d63e2c4319486a953467caa88ead191e25f47d98d631cf652a29c8cf5919264e4493292a923bd4e4675b900b24ca477c7889391209238bc7af90591f2e3aaca4186cb267a3e746f285bf1812486275bcc99201549969328eb71932402a75bd013233e554475b8f9725825812932d2651932402a932ceb720263a448cf95512a82) (ReplayFast.packedGroup 6 0x3dfc37c8de30142049c846937b2a2232c29bdc65326f63cba7e4ce391f92377480e928e9daf34dc76b4f939ede3e4a8ecd29523b257140ee85f3070e3c247a085371f1a3f1420d843510c64c143918d492b82559c49d857322ea466c2849096ab8b3c244318e4b2b893cf67bf86f91fd23e2a83dce63001a117483d51d59cc64f6c006862320f547667378f0910c638fc94a8cff23b235a48ea86232b8145c646d89e1241950be3498acb285e500280dc02d03ae406aa37cbab28de4a6280dd17120354de676b9378a56f51bc9f04ed79cc60be476b92b71e7a55da95bcacb256d55de7318863109e55da9bdd05505d24dec006501da9464d5a641cc83203a46cc83283d3216540769dc8c4e99073dc43d68c82a16739b47f9938f1d664d5c8a190b32039326e74e846b2b8532e670993f718763fcca568cb91936212c90592aea60332341728f28a98b30eca6254559cda1f245209454a36746cca15cc3f285546ce8d98c4ea857112ca154c8399064c049c68c4e9ef33de46e34ed39ef23b4a626cc4d2a15404e8098f79218137d67bc8df4a9b353648094ddf9ef2377a618cc312025570e7bc95c2a5633de468e92b09eb33de47178f589e273c4c68e958ea6af3c4c9ab52959ef24a52858cc4d21613dfe7bc8f7e9f173e2c8094fef9e263fba7b8cf791ee1313e6278c4d18a53cbe7978f58a73f3c4c9cf55c99ef2404c7bf86f91fd23e2a94cd299251d41967bc8f7f0df24194ae45347a0c24d1a832cfe91ebd450e73f9142a1ff43fc8328e7b1cfa374435292709c033c4c365939ea6034fb46fd92cc9bd7320c61f8deb1c024c02932cf6f27c13de67bc8f138962404c789926521ca1be47f492ff18ee3974a668f8aa4cb49947d590131cba402c7c58fe90df23dfc865929f2a82477c8c59265030a359497f8c7728020e743618a711dca47347798fa919fe4bacaed911717820e1c74c83431f1a3e740d18de7234e30ec9fb91dd1c3a43c288bcccb222d402e97f8c7720160e2470d91bea3bf477c64c900aa3bf3aac8c59265030a477c809900b2a823aac97f955118ee39749329401073a3fe494e92ff18ee402c7128e1b0712450465f8bd71af231448bb529d9f1631448bb929d1c2e3844788529da53a3fa437c8f7f1ef23aac97f8c771c4a55448a08e311936470497f955118ee50645b68f10a38335e48e0897d1f3a1c3c9548f8727a623ac8cf51dfa3be18144bf84a3270a31448bb5385a4ca3594aa89299270a4a8494c901b25fe31dc8058e252a8249946b295510712401465f91411af23b2465c8b7b262245b46518d52a5434a840068f3920494a868099299270a4bfc72e8f8b21963fa437c8f7f1ef23e747c392a127a632146688c60a5434a649c292a125fe31dc8058e2524ca55446e295511cb639426e2cdc511d640ec7188c9f19be32ec7d98db91c9e39429c2d01324ca359497f955118ee39747038e171c363e2c9e99385073a3fe47284f11a7a6467e82a8dc4a53b4bfc63b8bd725394bfeaa88f592026397497f919f27a63e2c8059541189a313c7af8f131e2241248728e2f1e62477c93294c70d963e7499e8ead191e25f47d98d632a6e1b0ca0054c79eb2550478992ff1e22467c82490e5298e36ac932940114e23deca599002a67b4a7c8c48eab0f9236ec99e91b318a5467e80992651aca5544733919f1d4a39747898ff121ca1be4aa094311cf63b54a6c53479cfa50f27f8d2652a8255447339401073a3fe47284ccb94b2332aa1ec84f1cce4154a1e8ff09e633d6479892ff24ca3c44789934721ca412473395411aca467c4c89427279650c29a3d4c71e624994aa095511aca4d1aa59d0131cba3984a6c4f31a0263d6457a85c325fe3c4478990e52092399c72e86f91fd23e2c9328c371e62467ca594cfd99fa0eec7f554b39aca2644a5952ffa026397478992ff1d62346c75585c3201e313c62690e50df23fa47af8f8b1a8e3a4c8058e13190a3564716929f2312384c6388c851c3e4ee49db8c531bce36ec9c791b718b6031c99392c904563c626accd591a79351e8098e5d29b1356606393b69a374bfc8cf92651aca5544aa09347a68e346c6ac8f3922d9403e43a85c3201d4bfe95491de9cbb3974932955125fe58241ce8d471eb2499497f95511cba58241ce8f411e264f0c87290ad1e224124391939b1e6e552c60f5565950e128c33d924ea7874f0c72e92652aca4004aa896091a8e0e72ab2cf41073a559272ecf1325fe397487294af29fa3d041ce9564a95f3c4c72e90e525fe52bc8008f41073a5592a57cf59215a52bc9e98f5f253e46246d58c4d189e3c4c72e90e525fe477ca85956f1e26397487292ff27ca3d041ce9564aadf3cbcab78eff1e2639748728f41073a5592ab7d29f23122a94ab7912518a555be5f4956ea95f3c4c72e90e525fe477c99994af1ebe37149f28f41073a5592a57cf131cba4394a578f41073a5592a57cf131cba439497f91df1dfe52bc6288cd527b1559693295512ac939767ac91df215a499478886f920924ccc7978e5d278e31dc6b28f06a78f3d648ef90ad1e2241242bd93c6a9fb1fbc79b8acb2a8142b6aa092ff215954e63278a592439400eaa0906521fe1a9473d9430a4cb499464c900a9dff36a480095c89aa7354c1ce5265a4ca550477f90032a723d7c85693d329fa))) (q (q (ReplayFast.packedGroup 6 0x39be7378ebd2742359467f8bc11c3e1f6c96282271eda45cc40f853b2a46352a70fce1f28423d647d58ebd1aca33fc7bf86f9280e437c65c91dd2bea0d5471c92991256446c9d8941f262a4bec92682870d864d8473a96089d234b9494d53a1a7423d647488e1f1c26508494a8bc1187e57247bf86f91d7a335480d8f6f1fe653649cf94ad1d66398473f8c811952329c766929b27d221d4a0e55c997824a5461f93e0a8c738e473683a124ee518cae452779c263224a1089c103760fac93b90ff1d664b329d0cf5927425082809ce911c72567480953e19c3e384ca1094ad194e4f82ae4ce911c7256748094c89a84232247ac4e13a842384c7ac4e919d225086a1095c928423dfc37c928d1fd23e2aae4d5c91eb24f6c7b09064a7b74bac43193db13821cd47349067135a0ba49b1528da51a3d6464282c10e46254c67d90691eb2381c73594a718c14a361608cfb251a005c77b8d4328095086a1095c91a163d648c88dbf1da6377c7c48e152b6d46466848d0b25d61b0c4319257232236fc6ef8c8d1b5207740188d4a991b3dc46468d0b1eb236fc6ef8c3d2601323694a911b1eb232342b58a47285a4b3c75e82471aca36da6efcd091bbe42c437c94072311446e71c911aa84339bc7ac94211782517c7b88659187e3eacadc8e391efe1be47f48f5f1f1631ac71f87231dea39a44318fc51e82270494794ab26b256749ab8eab07423cbc6d98de724524f547048ebd1ff63ab4a1b8d2b2bce346478f55e7873a579c7f394fb27c13f9e7f38e8123314a3e7ac8a471f8a21847a08863178232149478f59148e32147cc83550d1e3af41ff92cf1af257dc6b091431eae30749ab528fa5324a3c8a592991f8a218443195f72866450c9cf514b9ede452c7aa545fab72068c7bf86f91fd23e2c77a8e691f8a2704430945f1eb23214734911925323d6452381a3190a3dfc37c93331f320d547978ebd259e1f9ca2a51199eb2068c71c8f7f0df24462a53d01b1edd508694a95b91efe1be47f48f8b1cde3d6477a8f41073a3f144e08e3f10c610d43919421154238e47bf86f9294e1c8c550942ea94f529c6b2956b103e4bb47ac8ebd203645b4afb8f6ea5db4f54ace8f2ea94f39bc7ac8a47190a3dfc37c929926663e641aa956b1e5e3af4967862307f21f9ca5392eca233446470b8e0b1ede44b479751199eb2318480d91191edd50bea1786931e6e218c21a8f4123320e74b058f21243d56e65e093f79eb23dfc37c940721be4774adc93f6a1bf3d847ac4e1f9c3e3d667bf86f91eb2437c79e8e91207253627accf5917823cf46b48e651ee24fb46fd938f26ae37fc9728c3f1efe1be48de8c37295a34dc7979265190232a49f090551cfe3b34427809d263535a66b48f3d17823a747b892e5237a4994748901312b23b2c94a8cff1b26338c3f395311e2539965e08d371782399475d8f7f0df23a449cf94d920aa00344278c05084e3ce47c98c2d22e248341c39343262548368b8920d24fa3a1480a4f9387ea3e4c1c3853b11b64d0c90e4d379a6e30b495b4ebb9cca2f0475d8d371cce1ccc7eb8eb3105a37ac7ab4e679cce3dfc37c8e911c024e7ca6c8e7f20de4152732cbc11cca4b6c7868ebb1a6e38f2786cf0d1a0e0e1c5e78cff17824e3c9ab8b270686510c61691711aca0614a00853b0d8629c413f921d2752493cab28eed242e0b848b183812ae9510e9c7935706863dfc37c940728864994a15940111b647745388d292aca4a3a71ece650e66399c5e0938f26ae2c9c71e83430d9639fc76f4e65978239940c28d651fae2c9c71e93e31cce0f8c23586cb29814f8e7c98c2d1eae45c49f14e65a71e4d5a786c1a31e1a4d5c6f380131cca34dca51946e9ccb399471c8cff1ca257744278c05262a373c75690a326b14b6e5e092db1dd2303469b946f2ace40729f1d3e3299d3a766b48f3d1d3a314469b8e1b071246fa628cd69252a3ba46288caf073a5002628d2951e7a31447894ee9a5b630341138ee91ca2337472791371ba13a7674e92951e7a3b2c0c288db256e570a6b4d29517823cf47eb8d691e7a39f494a81851aca399c1f1846b206a4d1c92d4e7d9f26386c73e8389237d39f694a81851d3a3cf476592b722e2570a6b4cf7125ca46f47ab92651ad239f473392b70c5e50f489b8ea51ba1570eae195851e253cf679e95c921be475473192eb10c64f6c83d8fb71ee24ac469b94fb256d4ac69ed800d1ca1437e95890dea3ab34246858e6f252a33fc9ed800d24ae398c8ea94d71ad6410c8ce4f3d9eb23cf45e093051f5637d47d58f0910c6473467c84350be62f0461f87232afa3dfc37c94071a920774ae294911fde3b5c9bc94a30d464d5c9f593f71bc637748ee5379a8de4de26a4cf091f8a218c2f98bc1187e1c8cabe8d491cc63dfc37c94071fae3e4c7e4927d266e3fbc77386a31bc64fac9214ee7a8de3b9a6facf711bea537c64395aea9bf55f47bf86f9280e4fdca6f91dca60b3cf4abe8e6317824a5498291d91ee2531476b8f7f0df2501c7df91dd27ee30eca50907326ae51bcab3884f1ca1531679e91d91ee24a54982957d1a922f047c98e6f1aca398c71f8f7f0df2501c7df91dd27ee321c61d94a1298a3ca483993571fde3a8ca378e3d2b22559cabb8d4f1ca1524668392171dda0b8432794912a72435c41295749bc7) (ReplayFast.packedGroup 3 0x3dbc641939f02424a6a759ceb318623d629f0d295187e4f82832d2c920c9406e80d8f5899073d649648c8328413d867b08f58989b4b246264e139eb2384c6448c60a77350849dc8f58ab6f384cadb8f58abeb5084afa8f589a13342497e5257a4ae3d22685c8691eb14bae97586c2a4af4bac6064d09a59234246859256a5d74bac964cc891eb250849648e6f20363dbc66a8ebd27422f047d593f719363dc4a8492e51d664a6c9b490b919f94fdea108ebd17824fdca318e6d03463a447b84e6da8c639b471c93a119fe2f04809959f037649dc9ab93151d563ab46dd929aa59332247098f5925923d64a1080c7276d)) (q (ReplayFast.packedGroup 1 0x3d848328f792312384c75e95b7189a57d46b292570fb63acc9759024abeb57d47b090651c723de48c495b7189a33ec6848e131a163af494a93e12036) (ReplayFast.packedGroup 0 0x1efe3b4c8c493b9189d3dfe7bf86f91fd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000000000040180012000000000040440000000040400800480000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000000000040180012000000000040440000000040400800480000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,31,34,47,58,66,102,106,114,157,160,175,176,186,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b23,b29,b33,b51,b53,b57,b78,b80,b87,b88,b93,b117,b120,b121]) rfl
