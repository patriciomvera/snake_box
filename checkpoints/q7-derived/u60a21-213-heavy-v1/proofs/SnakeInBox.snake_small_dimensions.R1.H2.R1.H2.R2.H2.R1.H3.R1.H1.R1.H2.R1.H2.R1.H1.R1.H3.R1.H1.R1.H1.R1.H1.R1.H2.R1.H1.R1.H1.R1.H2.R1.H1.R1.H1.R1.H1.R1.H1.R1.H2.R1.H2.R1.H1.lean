import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1084492905179650891422031331382)) (leaf 69825364418591)) (.fork (.fork (leaf 31339772813353) (leaf 4309321)) (leaf 4506063))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4440571)) (leaf 39035280089091)) (.fork (leaf 464449839883) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 95110776053797)) (leaf 965653078595662189055595044870)) (.fork (leaf 4530727) (leaf 55777923))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4440501)) (leaf 56138415)) (.fork (leaf 95111849844781) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 140200686117023)) (leaf 4505993)) (.fork (.fork (leaf 4358513) (leaf 140204577906811)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904835915945)) (leaf 56892171)) (.fork (leaf 62127843385361) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 57990033)) (leaf 106114751766673)) (.fork (leaf 66526426865689) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4374827) (leaf 123705863938201)) (leaf 4522465)) (.fork (leaf 635) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4391293)) (leaf 124801482793059)) (.fork (.fork (leaf 54663675) (leaf 657)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 16084304263614980227)) (leaf 66526426882133)) (.fork (leaf 110511187435657) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 52642485)) (leaf 1143928535060736335292688089166)) (.fork (leaf 70926889607261) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 43756789853) (leaf 46173003905)) (leaf 31339772813337)) (.fork (leaf 70926889525345) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 30239321546759)) (leaf 4210987)) (.fork (leaf 4391295) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 46734412161093)) (leaf 61029942616163)) (.fork (leaf 83022322917507) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 97318390276241)) (leaf 130304007577645)) (.fork (leaf 4211071) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 141304224768237)) (leaf 435857973953)) (.fork (leaf 56531679) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4309323)) (leaf 66526426767385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 931005867666333557036501762104)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4227425) (leaf 92919001325703)) (leaf 673482905652376172523805573128)) (.fork (leaf 58384693) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 124807791796355)) (leaf 66526426865737)) (.fork (leaf 1247920940039705221736103870584) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 476933612333) (leaf 53332287234073)) (leaf 846815668756404478836625424406)) (.fork (leaf 4276533) (leaf 53332555800609))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 70927023743041)) (leaf 4407731)) (.fork (leaf 1010214688548219814063071363096) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4358521) (leaf 123708011454617)) (leaf 1049843277800734667185996464168)) (.fork (leaf 136901614297269) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 66528037642341)) (leaf 4407743)) (.fork (leaf 69823216672815) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 49796268086) (leaf 29139004465157)) (leaf 4268551)) (.fork (leaf 1267728283084202655529647472768) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53332555735117)) (leaf 141304358985975)) (.fork (.fork (leaf 47834058006599) (leaf 56924943)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 445120127705)) (leaf 111610833232003)) (.fork (leaf 18143888236565) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1163730740281207899548793618518)) (leaf 43432789811215)) (.fork (leaf 139103322218653) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 693292363247137775041065943048)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56628003266567) (leaf 4243755))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4506059)) (leaf 70926889607285)) (.fork (leaf 55528894341157) (leaf 4342113))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 72018481422339)) (leaf 18144022437905)) (.fork (leaf 55073325) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 127008827564131)) (leaf 454248047345)) (.fork (leaf 128106594902153) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 437468783299)) (leaf 119311441764553)) (.fork (leaf 1044890913106887354177939357734) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1138976170883411369896697168012)) (leaf 434515632827)) (.fork (.fork (leaf 88521357598865) (leaf 1105924)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 454113813233)) (leaf 66527500640329)) (.fork (leaf 448207512287) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 26)) (leaf 911196408632676376074215096368)) (.fork (leaf 127008828317795) (leaf 4424073))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 53025075)) (leaf 4456865)) (.fork (leaf 4473315) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 127004935774343)) (leaf 66528440279095)) (.fork (leaf 123709622509781) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4227393) (leaf 85221748859011)) (leaf 990414901474535384244131266576)) (.fork (leaf 747768376060085868192602570766) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1257824460501553204927940493436)) (leaf 955748349207967563039883952259)) (.fork (leaf 68727060930605) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4571561) (leaf 4465183)) (leaf 72018749874179)) (.fork (leaf 437603017411) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 92919001391241)) (leaf 53331750395977)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 103916265447477)) (leaf 4538755))) (.fork (.fork (.fork (leaf 455724622579) (leaf 673482905652448238364382052364)) (leaf 55958169)) (.fork (leaf 68727597867061) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4440477)) (leaf 4440573)) (.fork (leaf 51132995575877) (leaf 4374825))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 58039191)) (leaf 4260129)) (.fork (leaf 101716973658265) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 39058595863)) (leaf 58384717)) (.fork (leaf 4522423) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4325715)) (leaf 103915996749877)) (.fork (leaf 30238247673863) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 61029808201775)) (leaf 51944013910)) (.fork (leaf 1005271995260933923337441165334) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 118207768879239)) (leaf 57269049)) (.fork (leaf 792339658304644129070137081888) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4309289)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4374801) (leaf 70926889590881)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 67627817787491)) (leaf 114912858317001)) (.fork (leaf 52212482138) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 85222151577731)) (leaf 45501833335)) (.fork (leaf 4555179) (leaf 4440451))) (.fork (.fork (.fork (leaf 4374809) (leaf 1208304440598833875863278780520)) (leaf 57731273269289)) (.fork (leaf 121506572230797) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 70925010280481)) (leaf 4587977)) (.fork (leaf 444985893593) (leaf 53002939))) (.fork (.fork (.fork (leaf 4374829) (leaf 70926084202601)) (leaf 139105067163771)) (.fork (leaf 56628540153895) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 66524279136309)) (leaf 448073278175)) (.fork (leaf 136905775308983) (leaf 4571545))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 54843921)) (leaf 24740957888517)) (.fork (leaf 1129071441495703231432567619656) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4227401)) (leaf 54494462076)) (.fork (.fork (leaf 623) (leaf 55531042086981)) (leaf 58384727))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 140204578889967)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 35738356146207)) (leaf 114912455172233)) (.fork (leaf 112707257344069) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4456841)) (leaf 463241732871)) (.fork (leaf 69827243729007) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 1109252612881106658073752371264)) (leaf 55253571)) (.fork (leaf 57662313) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 125908377215173)) (leaf 53332287332425)) (.fork (leaf 58384761) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4227369)) (leaf 436126442177)) (.fork (leaf 136904298930329) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4440533) (leaf 99517815234611)) (leaf 56351433)) (.fork (leaf 940910596906454227163330347068) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66524816023605)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 56515293)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 467537224469) (leaf 43435608825863)) (leaf 123709622509769)) (.fork (leaf 4325697) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1049828770395719859609753681960)) (leaf 35736342749201)) (.fork (leaf 464852542219) (leaf 43085619283))) (.fork (.fork (.fork (leaf 56367819) (leaf 121510330736797)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555201) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 123709085573325)) (leaf 29140078370853)) (.fork (.fork (leaf 141304224751841) (leaf 4555257)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 649)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53332287348809) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4489645)) (leaf 4456961)) (.fork (leaf 35737416622125) (leaf 4243789))) (.fork (.fork (.fork (leaf 58384741) (leaf 53332555702301)) (leaf 732911280207620468745741565960)) (.fork (leaf 123710025162959) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4211039)) (leaf 54303183)) (.fork (.fork (leaf 4276601) (leaf 53975463)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4424089)) (leaf 70927023743073)) (.fork (leaf 713101823203226734181224742928) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 911196409186092210183895384112)) (leaf 58006419)) (.fork (leaf 61029808365639) (leaf 47245819920))) (.fork (.fork (.fork (leaf 53926305) (leaf 443777786579)) (leaf 970605442699177659059233914888)) (.fork (leaf 48933703852101) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1030033819615609698665949691936)) (leaf 48934106603603)) (.fork (leaf 4473239) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 55450203) (leaf 55040553)) (leaf 4571537)) (.fork (leaf 88521223397517) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 119311307448473)) (leaf 1158785629363639204299945443412)) (.fork (leaf 127007083520135) (leaf 54483429))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1158785629363652716749034913876)) (leaf 121510062301261)) (.fork (leaf 1104319288879598739917588643902) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4292929)) (leaf 35737416605737)) (.fork (.fork (leaf 120407060602907) (leaf 53332287348761)) (leaf 4555191))) (.fork (.fork (.fork (leaf 54139323) (leaf 53328528744465)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4588027) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 50064736314)) (leaf 1208304440598833875861399470184)) (.fork (leaf 58384725) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 86322064891931)) (leaf 4473301)) (.fork (leaf 91818818592899) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 55974555)) (leaf 99509627953173)) (.fork (leaf 673482905652448238364382035976) (leaf 5021748))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4563499)) (leaf 250)) (.fork (leaf 112711552868493) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 118209782145159)) (leaf 4260161)) (.fork (leaf 443643552467) (leaf 4276553))) (.fork (.fork (.fork (leaf 4506083) (leaf 4374849)) (leaf 4506085)) (.fork (leaf 123709622493385) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 136904298930391)) (leaf 4227353)) (.fork (.fork (leaf 42334217707533) (leaf 4276581)) (leaf 4309291))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 58219437)) (leaf 56628003282983)) (.fork (leaf 4260169) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 136904835670185)) (leaf 35737953542169)) (.fork (leaf 53330676293663) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 643)) (leaf 139104127393965)) (.fork (leaf 1059748007188411278803332268172) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 466060649233)) (leaf 57731273482279)) (.fork (leaf 136905641205941) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 68727732084829)) (leaf 112707257376845)) (.fork (leaf 4497955) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4538849)) (leaf 4210999)) (.fork (leaf 69827109511271) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 66528305913909)) (leaf 812149115899509319876720771140)) (.fork (leaf 72019286728707) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 123709622395033)) (leaf 114912724033613)) (.fork (.fork (leaf 123709622493337) (leaf 54499815)) (leaf 4325657))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 625)) (leaf 4473241)) (.fork (leaf 123709085556881) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 139105067032699)) (leaf 57088803)) (.fork (leaf 4292907) (leaf 4424141))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4260209)) (leaf 74225826193411)) (.fork (leaf 101716973494325) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 48934106603545)) (leaf 123705863938193)) (.fork (leaf 812149115309177476872504115208) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 54696447) (leaf 827006209981051255601953849414)) (leaf 95111044505643)) (.fork (leaf 70926621089897) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4522453)) (leaf 120407194820635)) (.fork (leaf 4325729) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4506057)) (leaf 4407803)) (.fork (leaf 68727329169461) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 713101823203226734181090525200)) (leaf 58186665)) (.fork (.fork (leaf 4243837) (leaf 109410601984131)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4260159)) (leaf 653)) (.fork (leaf 123709622509721) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4243717)) (leaf 69827243532351)) (.fork (leaf 14844279480323) (leaf 58384695))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4211031)) (leaf 106114751766697)) (.fork (leaf 665) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 78624276406403)) (leaf 4489643)) (.fork (leaf 4571529) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1049843277800703140339202981928)) (leaf 123709890928845)) (.fork (leaf 48856629288) (leaf 851768033450251791294456725528)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 87421577420827)) (leaf 131407277777123)) (.fork (leaf 641) (leaf 478410187567))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 633)) (leaf 141304224751809)) (.fork (leaf 54532587) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 72019286777859)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 106115288703129)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4506029) (leaf 62126769446957)) (leaf 62128917192777)) (.fork (leaf 118208171548823) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 139103322218709)) (leaf 87420906365063)) (.fork (leaf 95115071037453) (leaf 4473289))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115557138605)) (leaf 25839664226311)) (.fork (leaf 48934106505241) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 95118293082253)) (leaf 46732801122309)) (.fork (leaf 58203051) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 4325757) (leaf 56875785)) (leaf 4325755)) (.fork (leaf 583) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 970595771292620742025836265480)) (leaf 114912724066449)) (.fork (leaf 4235779) (leaf 4227345))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 836910939368709853920291733522)) (leaf 41877512257)) (.fork (leaf 4391241) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4522393)) (leaf 4456887)) (.fork (.fork (leaf 53205321) (leaf 4456849)) (leaf 4571563))) (.fork (.fork (.fork (leaf 4424193) (leaf 4342041)) (leaf 52231030431771)) (.fork (leaf 35738356228129) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 62127843434573)) (leaf 4342049)) (.fork (leaf 57105189) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4440525)) (leaf 46440415236)) (.fork (leaf 52883652708) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 990405230067978467210733617168)) (leaf 53332690001951)) (.fork (leaf 575) (leaf 4235779))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 117110136348821)) (leaf 70926889394241)) (.fork (leaf 4555177) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4325753)) (leaf 67627683438675)) (.fork (leaf 4456905) (leaf 44025258081))) (.fork (.fork (.fork (leaf 55614063) (leaf 1129071441495734758279226654792)) (leaf 4211007)) (.fork (leaf 55401045) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 42951385169)) (leaf 615)) (.fork (.fork (leaf 140202833862871) (leaf 87421711769627)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4489629) (leaf 4358445)) (leaf 141304224555201)) (.fork (leaf 29138736029701) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4473337)) (leaf 52822711)) (.fork (leaf 34636696870935) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 4456857) (leaf 5021876)) (leaf 136901614280857)) (.fork (leaf 4243835) (leaf 4325719))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1188499817268455151218130681952)) (leaf 53778831)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 841863304062557166928214392852)) (leaf 4538835))) (.fork (.fork (.fork (leaf 4243787) (leaf 457335431929)) (leaf 30238650343447)) (.fork (leaf 58399683) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 76424849481731)) (leaf 53332555767885)) (.fork (leaf 141304358969569) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 57629541)) (leaf 54680061)) (.fork (leaf 35737953558581) (leaf 65428391780451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 56629748359175)) (leaf 5014110)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 33538661785629)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53332287299657)) (leaf 140204578889919)) (.fork (leaf 437334549187) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 35736342749209)) (leaf 70926621139049)) (.fork (leaf 117111747322053) (leaf 4555199))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 69823216607263)) (leaf 123710025162911)) (.fork (leaf 85214231748619) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 62129856716879)) (leaf 137997233119347)) (.fork (leaf 4276505) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4588005) (leaf 990414902064898750246649167888)) (leaf 4555235)) (.fork (leaf 4210975) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1267728283084220674327277469824)) (leaf 4522491)) (.fork (leaf 693292364427837485998026178580) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4407791) (leaf 34637770743847)) (leaf 35736342700049)) (.fork (leaf 4309265) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4456895)) (leaf 141304358772929)) (.fork (.fork (leaf 130307497500845) (leaf 7129)) (leaf 55827081))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53221707)) (leaf 124802288115811)) (.fork (leaf 130303739076653) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 65427989127267)) (leaf 123710025179351)) (.fork (leaf 1049843277800734667185862017064) (leaf 4555265))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 62125695688749)) (leaf 34637770743823)) (.fork (leaf 138003407855771) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 16084238292916330507)) (leaf 68725718556749)) (.fork (leaf 461496689413) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 58384681) (leaf 577)) (leaf 58384743)) (.fork (leaf 655) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53286355050)) (leaf 46843117578)) (.fork (leaf 113809185431687) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 47380054034)) (leaf 56630151028807)) (.fork (leaf 4243763) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 648721082183211673325238550535)) (leaf 4325759)) (.fork (.fork (leaf 453979579121) (leaf 4489665)) (leaf 55024167))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53331750395921)) (leaf 53942691)) (.fork (leaf 69826572574823) (leaf 4391257)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70926621089889)) (leaf 639)) (.fork (leaf 53008689) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 66528037642313)) (leaf 44535523156043)) (.fork (leaf 473846227747) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 88521223397525)) (leaf 124808194449539)) (.fork (leaf 4587981) (leaf 681))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 97318389293101)) (leaf 911196409186092209084383756336)) (.fork (leaf 935920755438411884356153589818) (leaf 4456937)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 46574649350)) (leaf 629)) (.fork (leaf 439213826761) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 44964896879) (leaf 112713163448397)) (leaf 4243739)) (.fork (leaf 58384647) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 123708011454623)) (leaf 35736342732817)) (.fork (.fork (leaf 57465681) (leaf 1188490447982663666200514658400)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 42334217674757)) (leaf 138004616012003)) (.fork (leaf 4358441) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4407723)) (leaf 4522397)) (.fork (leaf 990414902064898750246514917392) (leaf 53746059))) (.fork (.fork (.fork (leaf 54352341) (leaf 35736342732825)) (leaf 473980461859)) (.fork (leaf 4506001) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 478275953455)) (leaf 827006209981051255601953816590)) (.fork (leaf 4210971) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4563499) (leaf 30239724216359)) (leaf 55056939)) (.fork (leaf 70927023611969) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 61027123585067)) (leaf 136904835801289)) (.fork (leaf 56187573) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 18144022454287)) (leaf 97318390243373)) (.fork (leaf 121509793341517) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53385567)) (leaf 99517413531813)) (.fork (.fork (leaf 4292909) (leaf 585)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 140200686117047)) (leaf 101717107974313)) (.fork (leaf 4227417) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 57072417)) (leaf 4587989)) (.fork (leaf 99516339658901) (leaf 4506023))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4268551)) (leaf 470758843163)) (.fork (leaf 871577492225609516479488393248) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 762606125262424593148619816980)) (leaf 98)) (.fork (leaf 647) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1247920940039705221737177874552)) (leaf 599)) (.fork (leaf 4424129) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4211019)) (leaf 47833655336967)) (.fork (leaf 25840603750407) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 135802505322663)) (leaf 851768033450220264447797690392)) (.fork (leaf 4424161) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 137997233135739)) (leaf 4424169)) (.fork (.fork (leaf 7194383321030331514884) (leaf 136904835899561)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4522401) (leaf 851768033450251791294591041560)) (leaf 931005867666333555936184696888)) (.fork (leaf 56630687948871) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 40266702889)) (leaf 69823350956063)) (.fork (leaf 140204578660475) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1010224360840251973481320742936)) (leaf 455590388467)) (.fork (leaf 37934560485379) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 43891023967)) (leaf 464718308107)) (.fork (leaf 44535388905489) (leaf 4227441))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 112706183602251)) (leaf 95115071070253)) (.fork (leaf 4211023) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140202833862863)) (leaf 4276521)) (.fork (leaf 58022805) (leaf 56498907))) (.fork (.fork (.fork (leaf 40132468775) (leaf 737863646672391243276268879882)) (leaf 866625127531766708720460480542)) (.fork (leaf 69826572574767) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 138004750229731)) (leaf 457066963705)) (.fork (.fork (leaf 92918464454791) (leaf 4407779)) (leaf 172))) (.fork (.fork (.fork (leaf 470893077275) (leaf 70927023808609)) (leaf 4596271)) (.fork (leaf 53331750035473) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 443375084243)) (leaf 439079592649)) (.fork (leaf 4571549) (leaf 42414448713))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 53762445)) (leaf 125909315919971)) (.fork (leaf 66527500755017) (leaf 4506027))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 881482221023039860632889884708)) (leaf 134702322458677)) (.fork (leaf 4473267) (leaf 4522493))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 65427854876743)) (leaf 4210991)) (.fork (leaf 130) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 123709085556937)) (leaf 53330676293649)) (.fork (leaf 4432411) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 51129505521691)) (leaf 673482905652448238364382052360)) (.fork (leaf 56631493189671) (leaf 48934106505287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53614971)) (leaf 139103053652125)) (.fork (.fork (leaf 53565813) (leaf 4260113)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4276485) (leaf 4555237)) (leaf 4342043)) (.fork (leaf 129207986053219) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 58384753)) (leaf 121509793849421)) (.fork (leaf 99515801968661) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4505991)) (leaf 671)) (.fork (leaf 55530505150469) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 931005867666333557035696324664)) (leaf 4506061)) (.fork (.fork (leaf 62125695672361) (leaf 4473257)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4374841)) (leaf 42336097181701)) (.fork (leaf 140204578824383) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 846815668756377456688769843222)) (leaf 136904298930377)) (.fork (leaf 4407767) (leaf 4276487))) (.fork (.fork (.fork (leaf 122) (leaf 99509896421429)) (leaf 4301323)) (.fork (leaf 970605443289509498214958530568) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 42280214599)) (leaf 4407759)) (.fork (.fork (leaf 58384665) (leaf 473711993635)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 461630923525)) (leaf 85214231765019)) (.fork (leaf 121509793800269) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 112705378295821)) (leaf 4555181)) (.fork (leaf 50601672770) (leaf 4358465))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 66528440164409)) (leaf 53582199)) (.fork (leaf 101715094462601) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 57809787)) (leaf 1247920940039705215139034103928)) (.fork (leaf 457201197817) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4358443)) (leaf 452368769771)) (.fork (leaf 56908557) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 107212249784323)) (leaf 4358525)) (.fork (leaf 53823291506) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 62129454243913)) (leaf 4391281)) (.fork (leaf 80814775779332) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 54712833)) (leaf 68726792233005)) (.fork (.fork (leaf 56548065) (leaf 747768376060022817247728025614)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 130306155323469)) (leaf 445254361817)) (.fork (leaf 70927023825015) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4588003)) (leaf 56171187)) (.fork (leaf 44) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 812149115899509319876720754696)) (leaf 69827243728959)) (.fork (leaf 70926084153425) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 101717107974297)) (leaf 52229017165851)) (.fork (leaf 70927023349823) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4489723) (leaf 34636696870927)) (leaf 1054795642494563965795006758954)) (.fork (leaf 53959077) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 55630449)) (leaf 4588001)) (.fork (leaf 1143928535577249675705230868558) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4538769) (leaf 125909316690019)) (leaf 55433817)) (.fork (leaf 80823433846787) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4374811)) (leaf 62129453998121)) (.fork (.fork (leaf 4571573) (leaf 49259331630)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 53598585) (leaf 53332287348821)) (leaf 134705544077493)) (.fork (leaf 138004481728715) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 56154801)) (leaf 140202833862815)) (.fork (leaf 911196409186092210184164016208) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 48453926946) (leaf 66524279119897)) (leaf 87421577486363)) (.fork (leaf 4424149) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 47830836387863)) (leaf 98416693764227)) (.fork (leaf 106113677861009) (leaf 475322802985))) (.fork (.fork (.fork (leaf 57285435) (leaf 48934106112023)) (leaf 4424093)) (.fork (leaf 4424105) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 447939044063)) (leaf 110512261111943)) (.fork (leaf 88521223381137) (leaf 55990941))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4276569)) (leaf 4506089)) (.fork (leaf 138004481663099) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4407683)) (leaf 4309361)) (.fork (.fork (leaf 107211712913411) (leaf 732911281978543932467369508872)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 460020114175) (leaf 767577834835439091427274276902)) (leaf 461765157637)) (.fork (leaf 137997098901619) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 119311441764563)) (leaf 4309253)) (.fork (leaf 4243795) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 112707257475149)) (leaf 4440493)) (.fork (leaf 593) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 140204578824415)) (leaf 57645927)) (.fork (leaf 4473321) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4260137) (leaf 139104664461493)) (leaf 4456953)) (.fork (leaf 16079734143533146123) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 69827243663455)) (leaf 45631544647683)) (.fork (leaf 45636067449) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4571585) (leaf 464584073995)) (leaf 4309293)) (.fork (leaf 57449295) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 67627683438643)) (leaf 4301323)) (.fork (.fork (leaf 51407077454) (leaf 112705378295877)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 42817151055) (leaf 985462537371051437238592258062)) (leaf 4456927)) (.fork (leaf 76425118900227) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 66526963769429)) (leaf 693292364427837485998026178568)) (.fork (leaf 1079557465668652625655670014100) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571523) (leaf 4555261)) (leaf 136903762026697)) (.fork (leaf 35738356211759) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 708149458509379421723259224078)) (leaf 95111849811981)) (.fork (leaf 53795217) (leaf 460288582399))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58384737)) (leaf 91819355463811)) (.fork (leaf 46734143692805) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 14844950634499)) (leaf 87421443301511)) (.fork (leaf 31339638497305) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 110512261243017)) (leaf 35737416605713)) (.fork (leaf 732911281978543928618877485064) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 1158785629216065251710269030484)) (leaf 139100905971885)) (.fork (.fork (leaf 4489697) (leaf 871577492225609516479219892256)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4538837) (leaf 4292891)) (leaf 58383297)) (.fork (leaf 631) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 109411541508227)) (leaf 443509318355)) (.fork (leaf 4522451) (leaf 56711925))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4366867)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4432411) (leaf 123708011454621))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 441898509007)) (leaf 54876693)) (.fork (leaf 141304358985951) (leaf 467805692693))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1109271653573455062323789299776)) (leaf 4596271)) (.fork (leaf 101716972740661) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 438945358537)) (leaf 58384685)) (.fork (leaf 4489725) (leaf 133))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 58384705)) (leaf 110510650499207)) (.fork (leaf 86322065793051) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 673482904471784551806394269704)) (leaf 645)) (.fork (.fork (leaf 53330676293661) (leaf 95115071037483)) (leaf 4325717))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 15971647750865510403)) (leaf 62129856913457)) (.fork (leaf 1188499817268455153417153937504) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 140204444672215)) (leaf 4530727)) (.fork (leaf 4374789) (leaf 53401953))) (.fork (.fork (.fork (leaf 450892194535) (leaf 69827109511223)) (leaf 792339655980340863884071403552)) (.fork (leaf 455456154355) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 451026428647)) (leaf 139103322218701)) (.fork (leaf 99509896388629) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4325659) (leaf 23641312026627)) (leaf 119309428007063)) (.fork (leaf 140204713140347) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 72019286745091)) (leaf 822024830477183337389646970892)) (.fork (leaf 4342091) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 62129856897071)) (leaf 54335955)) (.fork (leaf 24740152582149) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31364db8be498971a1c5f24c4985de2f92623c80517c9311625a8be4988704c45f24c4191b22f9261fc5a117c930f61008be498770f0c5f24c3997c61c345f24c3797c60d7c5f24c3590d62f92619cbe50a722f8a618cbe5035a2f8a617cbe50c4e2f8a616cbe504fe2f8a615cbe50f462f8a614cbe308aa2f92613cbe5018e2f8a612cbe5138e2f8a611cbe50d2a2f8a610cbe513f22f8a60fcbe504e20a5a60ecbe50f2a0a5a54dca9b17c9306e5f2828717c5306622e8be4982f27445f24c158d422f92609c30317c9304636f81e6981f26d434280d8981b1a0429485810eee094c45b815f10aa239421d807a98171ff41534c0987f210e2603c01317fb0dd42864bd797ae2f4c509803b0b160b6c173825d03221bb45ee4be78fc62f945648ac517cd30165c988d30d3e150460185ab089e30145e98a1317ae2e3c12e81910dda0c645ee845b05ce0d9c2c58279027605dc5fe4c0585b60ecc56682e697fb197c5fe4c03971e17a45ff4c0184d61e4c5c08b8511612ffe3ec8bfd95960ef25fdc9530c4a0a2a5fcc98917f2292452588f309a6021c2414bf997a2228407e87cf010e23cc52784d297ef2fbc5fb85331376169c42f8be113e208f40438b5309a52fde5f7885f14f22fd65a7862e97df1a2c1038bf3905608f44c48bf117e6292c5278bee97e72fcc159876310560c8c11e89d3010e2c842694bf381fa120c4508bd1149223cc58d8b1d09a6274c32c83230ec52fc65268a5117df28245e888f317db1f3c4504beb85b60ecc2274be98812134a5f3c23f00d12f8e4c18be297cb19545f1c77908452f865f08a7716a2274a5f0cb4f0c5d2f7e21c8af70f152f7657c8afb17b710e45d4878a97b30b9c57c88d3175610e25ebc9a917ab24d45e9ca1306852f4636f85bc979f1bc42aa4bcd868e15525e5c84f0aa92f262918554978f06542aa4bc5927215525e1c6070aa92f0612f8554977f1e142aa4bbd886215525ddc03f0aa92ee64f08554976f1abc2aa4bb5845215525d9c55507ee071a5d8c5550536071a5d7c5550f7e071a5d6c555111a071a5d5c5550ab2071a5d4c55506fe071a5d3c5b50c752e96109863a97471d0431d4ba18f721b5c2aa4b9f8f720cdc2aa4b9d8f7220ec2aa4b9b8f72142c2aa4b9989da1ee25cbc0ef0f712e5638e87b897271ee40dd846a97231ee4144846a971f1ee44eb846a971b1ee4183846a971715540ee80de971315541c980de970f155400d80de970b1ee43e0837a97071ee4239837a97031ee4075837a96ff1ee4448837a96fb267431d4b7b898218ea5bcc8e10c752dde2d6863a96eb0ed431d4b738c7600f414b4b718c760c4c14b4b6f8c76138414b4b6d8c76055414b4b6b8c76172c14b4b6982ea037a5b3c08f01bd2d961cc80de96c7008406f4b618e22037a5afc36501bd2d7643980de96b7037c266888896b3037c476888896af037c2db888896ab037c10a888896a7037c1ef888896a3037c0308888969f037c5018888969b037c3e3837a9697037c23b837a9693037c078837a968f037c44c837a968b1c0431d4b4386aa18ea5a0c85d0c752cfe1bd853101bd2cf61bd81a301bd2cee1bd894901bd2ce61bd861901bd2cde44f837a966b15bc1bd4b3383be0dea598c39506f52cbe00e837a965b28b41bd4b2b8e1e0dea594c36106f52c9e436837a964b0dec473800096470dec107800096430dec1eb8000963f0dec02d8000963b0dec367800096370dec1978000963312b40e34b178242071a58ac8cf038d2c4e2cb81c696230ee40e34b0f8d66071a586c317038d2c2e03a81c6961325d40e34b078c8a071a582c2a1038d2c0e23881c69603071c520855495ff071c391855495fb0dcc0e34afb838e118c2aa4af9838e0c3c2aa4af7838e206c2aa4af5838e20bc2354af3838e13f42354af1838e24642354aef882e0a5a576c097052d2bae334829695d30b2414b4ae78fca0a5a572c3fb08d52b8e03c846a95c325ec2354adf8c9611aa56ec2a508d52b6e3e1846a95b311d42354ad781da11aa56ac89308d52b4e2b0846a95a311ac47887b8959f11ac2dd87b8959b11ac28987b8959711ac21087b89593288c14b4ac782f60a5a562c91d052d2b0e2f782969583091c14b4abf8ede0a5a55ec415052d2aee4c982969573199414b4ab7858a0a5a55ac7df052d2ace14b89730c752ac63208296955f0a5c14e863a955b0a5c237863a95570a5c072863a95530a5c2ad863a954f0a5c0e5863a954b0a5c1c0863a95470a5c51f863a95430a5c440863a953f0a5c2a6863a953b0a5c06a863a9537111414b4a998a7a222254bc1b111112a564ab8888952718ac4444a9185062222547c7a711112a3622b88889517032c4444a8993962222543c69b11112a164fd888895071b444444a818662222253fc889012a037a53ec889132a037a53dc667111129e644483a301bd29de444802901bd29d6444852701bd29ce44484cf000129c64448145000129be44488ef000129b60b3829694d7242c14b4a698bb20a5a533c235052d29961ff829694c700044bf888894c30004328888894bf0004156888894bb14040004a5b8ed6000252cc39b0001295e00088c306f52956000858d06f5294e000881d06f5294600088ff06f5293e00085c906f5293600083f506f5292e000807306f52926000897106f5) (q (ReplayFast.packedGroup 6 0x1f242a54dc5815e10e45e986769a77327c37a8d3a9b87182c6984dc185ca01726dfca27175e36f6252878b109610b26ddc51f04ba0b6c1d982e69b5712345ec85e9077a2e346d54da599ce17a424683670d3e116c2a08319115636943b44d9d999636726a6c5671a99352e0df8d4a9a9323dc6a44bd797ae008a5f7c25917dd35ce6b9828497b32f6432f4db98d3a0dd410f4d9f9b3e23026dbc9c3144e0b9a6afcb8f17260ef446982e7020a289c3b489c30e6134760fe85d708f20dc43d7881707da145c68e8d5f05aa1d6c2d3859b054e34446768cf29b6b0a9c6d9c59b0eb536c664d8ba7194a232468c82df1b5f0dd42ca4dad897e000a6b5c6f7098e35aa6d5c2e711a636a61d98d829b4f365c6b44da5975a2ecc21c82e711a6181439884a5144e270a6d1c8550875368628787e69b3f1e2c42587809b3b2bc457980049b3703346ccc14b06f9365e6648b4c9a3b34745f74d9586ea1a726c3cafb175a2ec45d984390f16361c4694bdd8a3e10b4302884b17b92f6e252842d0c0a212c5ed4d93850219ea69dcc6f1a753646661873e99cf339c1734d8f85aa1c0a5c4cb8905cd363628784969b171fcc3a54d1f8dee35aa692cbef1a4a2fcc68f87ac9b130a044e64d8799c616ac302844f094a1c1a6c2c7310ed1360e22785aa9a37346c4b24d819936232268fcbe91a3e0db25f4cc6d17d135fe1f58d7d873e0b1a6bdc06d0bfd35e60a68d7780da24c25f2ccb717c92f8e4e78a0497cb10143af8be5027e2f8a6bacccd03ed35ce5188bd7857a2f660bb8bd917ae09e26b4c0b110aa35a445b4d718dee1e326aec44306ae0b546ae85fe9adf1bdc1f08d6d8bf2125a5ffcbff10ea010a6b5c26700f52f561d98bd5015d35a62fc8927092e057c37b8d6304ce0a8c03d4d67991a0a4a6b2c53b0db1358e4f28c810d6135863d788169abf26ec299849f126235760368895029a1f242a5845e9ab7117c0a6806c97132eb45d9843917d7234c5e98beb0b55347668e8258969b2d345c28b8903993566667876c9aaf04144ae4d558ef6034c2e18a0c9aa71f642a04bd9841604ec5ec844e9aa318bc6a288949a7701f44fe8d3b0eb1353e5c782a7036e166c3ad8d289a9b18cc6a5c9d904423526372842517dd351e50488f29a8b338424f877b141a170c069896501e61d6c0fe859b0bae11e43e483710a961ebc22f8817029a0fb4036818b0bfe269416a80370e06110c4dd81370b4e2f844898bf113a627c411e8d11054d350e0af807b124e10ec6a0c8b710a934fe29d81c895b3283c56c85c49a7b32d429a8c430b8934ee3f982fc9a731ffc1174d3798da070a69ac89503a21f2443f4d299a522924479848317ee127c3bd8a0d0b86034c4b280f3112934ce57f83f89a63229455482b6967331bc5c7836b0e2e0bec4e4880f0b1e317c59c8b3d16e934be2a88b2b052534b65328cab068234ae0c38a8904a934a65e888a101fa2fdc24f877b141a170c069896501e62252693cced13a534964dd8533093e348e3bd8895141a03cc2e1896501a5348658d84d29a3f096468eca0d0b86034c4b28d1b81e6225267bccf7148d346666582a311ca31a40ad4d1786fa343c0de4d15870a052c47a4be9992622125f8ca5317d22fc2689cc4f056a1f8c1f44be18d7e0f242d389bb0e062f82688cb1f16462fe2687c95503ad34365a18ba708fe0c344044d0b86ea291a684c7f31379341e0f288a913921d2c28a4d05873e109a681c9550709340629d856499ff1bac12a4cfd8fe607e267dc74b11ea27244aa88a9070a079463b862c99f31a7467bc375002533d61c584bf001533ce5928b2313a6294c5f884d308122f84489870319de1afa678c9f113a533be4dd85a699db27c411e4bef836e22ec0d28bee97ff17a45ff4bd991a62eac5d78bd919c61e2c57b8afb19d52f6638384a504ba181416d83b317b133ae21c82e717a60b6c1d94ce999c61e2a673c25d05b60ecc22783cf0b56270c4698a271756339625286050871338e50986ec97a72f4c0c84bd597aa029a670c85f17dd2fce46f8bf299bf028c4d04cdd8ce60b3a66dc7eb093133662c381f299af0eb40194cd594421bf2669c35310b5334629681a0999f251430b4ccd84d61e4a665c43f016d33264da8684998f0bb44014cc5896604ba661c3c1009133064f686ba997f0c7c4134cbd89e605a265dc90d0bb932e611c875c996f100c0414cb581f2226a659c56b03b532c61c78016995f28ac3854cad86ba21a2655c9530c4932a613e87a0994f14dc5f14ca583522f8a651c94f17c5328630f8be2993f09d45f14c9d8f3a2f8a64dcbe3083e18ea64ccbe3013e18ea5becb7d17c5325e2c18be2992b07bc5f14c9387522f8a648c02f17c5323e50e8be2991b1be45f14c8b86a22f8a644c85717c5321e2958be2990b06745f14c83855e2f8a640cbe30f962f9263fcbe308f62f9263ecbe301ea2f9263dcbe30ad22f9263ccbe303b22f9263bcbe3071a2f9263acbe3002a2f92639cbe314522f92638cbe30e122f92637cbe30efe18ea636cbe3085618ea635c97d17c531a63268be298cf0aac5f14c658dbe2372631c6df0b49318636f83c698bf1b7c264837a98bb1cbc5f24c5b879a2f9262cc05117c9315e4fa8be498ab1b0c5f24c5386522f92628cbe5006a0a5a564cac917c9313e5f286ff052d) (ReplayFast.packedGroup 6 0xfa41d580310e922b0c6678923198e3964352807b0d7a383273eccbb0c5939ce714875b008e1a042948581013a1b6c5aa831906022e4c4698bd305b637ac43a804312ba357c2528e731cef14943c58ce30c0a0e8421c4e739c521d6c02386810a52160404e86db16aa0c641808b9311a62f4c16d8deb10ea010c2a089cf140a1ddc45b88550162094c4ae8d5f094a2ed42e682fb076e15dc7398e7b1cee1e2a73dcce31cf6181457484389cf3337c73c8cd11ce539e666f8e290eb6011c34085290b02027436d8b5506320c045c988d317a60b6c6f58541139e2814129895d1abe12942168e791cfa39e45b18b6117262d545da85cd05f604f466f873511c63244714875b008e1a042948581013a1b6c18c830111a62f4c16d8deb10ea010c2a089cf140a1ddc45b8855016207f42eb843b04a625746af84a5076e24945a78d11047a2c945918af70872225430287c90a3e152c4b7845f029a06dc0368d5d1a8a17fc09b862f05aa38f43298cf313e212ec3018e750b0a00c43528ccf01561eb4737866d02be0c847384e7d8f16338c42586050e5210e46288ae91a66316c4c2815e98132e145bf815f18d632842724e7999be38a43ad80470d0214a42c0809d0db62d5418c83011726234c5e982db1bd621d40218541139e28143bb88b710aa02c4129895d1abe12942168bb50b9a0bec1db8577170a2dfc73b878b19c6212c3028729087231445778e79181139ee2168b8516fe338c42586050e5210e46288d331cf330e462d815f18d6139273bc1fd0bae357c2528c99169e29f4688823d164a2c8c57b8439112a18143e4851f0a9625bc22f8603029a06dc0368d5d1a8a17fc09b862f05aa38f43298cf31cea161401889f10d4a02ac65884bb1682079463387ac9ceb1f4449980309ce738a43ad80470d0214a42c0809d0db62d5418c83011726234c5e982db1bd621d40218541139e28143bb88b710aa02c40fe85d704a625746af84a5176a173417d83b70aee32645a78a7d1a222e145bf8b2516461a4441884c30872057c3028d6318d6147c6718ccf12de1e2c44a81b71aba351409b862f1c7a194c50f8cb10fa207945a086a49ce315e403d4e6f99962e145bf81411942207a6d5cacd1b5539b632783709cd7293452586dd05ba092c53d4e69995e0942733cc4f02262adc10e4d2599ba146c56a86e89a3b2c7c153859b0eb632bc0db8d1d1a4a24441b64e65836e127c29989bb17e61a3c3d64e6387b61222730cab7189e21441ed87d3043a37c66f8840e9a9703cc6a54e5f99ba30cc6148a10969b33244478b4c9c33279c70c4e5d8eea31dc4cd4be186ae110c09b8be102de2d4c5fc4e5b9962013272cc77b141a170c069896501e6175c48487c90f8a152c6218d789caf27c42f04da991f636a43ac87f30c920bf45964cf19496294c52b8a7914122fd45fc85a7047a2d446784e5593561d545584e5391f2136c16e842f0496205410e806915162a0c53d4e518116393e2e384da9c9b136c2e388149c971ddc45b4e499536088a5eacbd505cd391e36f82049c8b32646338b450f9a079270ace1517e9350605887771a81390e6628b8117060b5a720c4af185219fa70fccb51c3d38fe53c8bf5022a1dec50685c301a6259407988949c7b012c27c816f17e20f244e94c038bd212341b380cf042e0614165802d0c26235c3fe878d054e1bdc60184970a8217e434f83e09c7703f424188a111e629245e84dbb9bee33a25eecbdd1b7538e63b383e29c6f166c1194e35941a1dea6adcd5b0bfd2cb666089fd165a16c25fac9bb0e062fd256cccb515362b62719ccb5153607ec62582229b5331bc324807c9bd737ac6d48c029c632ba41d081009c5f2df465d88789c5b2e0c5bf8ba70cae2022715c1fd0bad38a658f8d29036d389e0378c2b108d2f7e5d88bad17a709745e98ce317bd3896655812b0fa220fa711cd4d112933fe56387d119fd388625f838a9c3f20a45f44e1d88ce31e44b54e1b996a20a417b8e109c2732ec6278e129c331df42444e178fee191c0914e15968a326453e8cb10fa215c402187ad0f9a319c0f24e13914631142df4e1198da2214707ccf717f538367008cf917f5343e1c28d0f17f5362e6658b8516fe358c5058d8b03f132ce65983f09c1732ac55c859d030d382648487c49c0f097433b4e05833621244b64e0396fa18b40a388789c032dfc5c082109bff326c23f8ba7119137f617d8a3b172937ee5be8413108206d26fcc18b134935be1ba888298170c646b98217030a0b2c016861311ae302c3c68c051add37de5d48baf17d710e45f582e69beb292c6c84df387c637c63b383049bdf0a8c6f289fd1bdb362441e4deb959a0b9a6f4c45f09b1338624f8ce10c5d2e265fe8a329b572b2c6d54dbf9b7e2bdc6734dc1833637025d9cbb311a616ac5c4844e9bcf331c4944d7988be35e41b64b8997622e226f2cc6911ca19b25c4cb8915ee2be43c582e719c6361e1d9825d05b52e266c38b889bc7316c5214ddf8a3e377a6f0c4a5085a377e302884b17bd357e5668acb1abd37763bb810e9bb70b740048afc9bb322ac2a04dd796fe2e0439d4dbf9b76113c1e785ab1386234c6df82e69bab192469d4dd39996290a6e8c53b039d373e27887c49b9b300c2a04dc38d6e370a6e5c8451b9317e43f3822e9b07360c4694dc7912a))) (q (q (ReplayFast.packedGroup 6 0x1f2671ccc10e75391665581bc9ce3313c7384e7d96fa39f2733ccbb1ccd34e655f8ad89c9332d47244dd79982375a700ccc11c01380e65d8e029b870ccc6e14be9996a2fa25f3ccbb17cd358e6658d629c3b337470e4e5d995e3972608cc1d182134ce6288d329c4f33747134e41995e3902696cac71a5938ce55a85351c65387e5bc8e1e9b4b2b346d24e739ce60f9a71ecb7d191e39f26f3ca9b1892283a6c9c15f124e22da6ffcaff17062dfc6868dff1b26111a70ac4bf0c0139c665d806904ae16fa737cc691cdd2fd65f885a717ea0b540db4e7f996e20026b3c3750f1d33c645c8ab71c252f8612282c317a538ee27488b70e861dda6a3cb5116a62fec706871f18be0e7c4074b3d8e3e28f41cf87f31116163c5ba8b3d153a155a527cb3d0aad348632c82b3090634845278a4b1a8d34866908e3a9bf31ebc40b83ed1bf1351601682cb17bf06146d5c2171ae735cc06783671b560b6c5ef83189a9b353444a4d5d86ce116a52bc6db19db02746d9c5811c4714a43408bd197a20ff47114c0382ca302e6058bb318052f46023875b077e2f42694cd290eb6166c59282a697ef06dc58e8bf69a5306dc58e8d2897a338a41534bdd8e0e2f742524b23964636cc5e84b2396460a9a58dc1b716362fde71d849f17ed2f460db8b1b1a512fb65f68bd09c7f33cc71f85a699e733cc6768a5714963542679ca531ce6274a6a8ca0917f139ce7398d5101be24841bd4d519aa2222442980de9aa3000449f837a9ce739cc6a880010c1e0dea6a8c889069e037a739c0df03020dea6efccb705a2243a6afcab5196a2a6c4a58c3d0b8937ae66e829097e3344411e8b2516461afc4f8891317e2274a5e9cb9311a62f4c16d8deb0a8238a43ad80470d0214a42c0809d0db6344411e8b55176a173417d8319060225746af84a50cee21d44e78a050eee094c45b810f10aa02c421d81fd0bae377c7398d51112a1f242a5845f029a01b42ff81b705aa33cc4f88d5d097607f42eb88950f92152c22f814d00da17fc0db82d51a2208f467989f10b4e2c7c5a78b23164a35143178be119e22d94498877b141a13642e180d310fe1e7c1bc82270ea60edc346836b0aee32645c18b7f1ace39fc7388ab316da2dbc5bd86a5146e04ac53387cd101238546f34e7199be29dc65d8227170a2dfc73e895f18ee31e46468c8f0d06324465c836d0f5a074405785431ce2086c60987f7199e0b0440f815e9acf22540fe85d716ca34445928b230f92359c2a58e3d08be04dc0a6844300da0d5c2ff82d5036d359e0fe85d70f92152c22f879f0d1a0dac64c8b8316fe1dec50684d91ace32443648e7d15662db45b78b7b0d4a28dc53387cd1012331c4228d39030d359e2bb836b03fa175c3e4854b08be053403689311cfe1e7c20d83b706ee1a240578d670f3e15dc53e8e449acf1eb46b38b8516fe338c62b82c1015a146a671c15f01f6358c63584e5199e0f5461c851b0f1201ea6b3c36d18da2ddc6b38b4f164a2c8c67182c1182a1fdc0918a870c5e35140db4ce3993229f45c28b7f163e057c07d8d6318d60f540f28b4118c5359e6b38b91171e2e145bf8cd7133239e40af80fb07aa358a6a8ce731c521d6c02386810a52160404e86db16aa0c64180895d1abe12946ef872906f2277c5c988d317a60b6c6f58541139e28143bb88b710aa02c40fe89090bae10ec1298677176a173417d83b70aee24945a78b1f1c762fdc688823d164a2c8c3e28c4f1aa238a40fe89090f8a357c2528ce30c0a10e46278b8516fe07b45748e771cf62c24229815f1812358c0578ccf07aa311c28d89b300f535463c588950f92152c22f814d036e01b424f8d5d1a8a17fc09b862f05aa38f424d8cf313e212ec6a88e29121221443e24d519aa230dc72c8c45188e1eb40578c6713820be43368ac510520fa424286a49aa3126c6278a7d0e92228c3d68cb11c8939c654d86ad02a621841f784a317c92d9658f8e3b17ee127c0db4e7998ae0b0428d4e7f8f3e29f473f86c9015e313472287ac9cff30dc3cf8c9914fa39f45bb836d189239143d64e7799a203ec6998c5b02bd39ce714875b008e1a042948581013a1b6c5aa8319060225746af84a51bbe1ca44ef8b9311a62f4c16d8deb0a82273c5028777116e215405881fd121221d45a78b251646010c7398cd11cee39fc5c98b5511a638a43ad80470d0214a42c0809d0db60c64180895d1abe12945e982db1bd615044e78a050eee22dc42a80b103fa377c2eb8d11164a2c8c73c8e3d026e35740db4e7999322e4c5aa8bb50b9a0bec1b588d31c521d6c02386810a52160404e86db06320c044ae8d5f094a2f4c33b82db1bd615044e78a050eee22dc42a80b110ea010c73c8e7316c239dc5b28253169e2c9459189df12de1ca473884390c0a338c3c581b71aa22c7c71d8bf7093e334405881fd0bae344411e8b2514ee274c44a89f10ca6357474084bb0fa22d8c5bd86a49d03334430180309cff1f146278e7f1c5207f448487c5164a2c8c44a8ac5036e3514317849b1a2539fe3c58ce30c0a10e444a8ae9158a06dc6998d45185618bc15a80689bbf377c2164e7199a231445748d3318b626140af4e75856a2b0c1f48a991ce92d8e3298b631cfa323c64887ad015e03fc04883aa96c7194c71480b103fa24243ad804708761f1462782b50936) (ReplayFast.packedGroup 6 0x39e268bcb79196a32545a18c6d19561af426e88b51a2e0a4a702cc6d196a13dc7024dfb9976202c6fd4d3d95362af469e4db195fe195c6d84b49969232b41745001953632d43a74fff953632d45074d13958a32ec6894b8799a62e1c05d4ffd99a6176a65cccb901493fee6278cbb0e913fe66278cbb00d13fde6278cbb07d13fd654d8cb5141d3fce54d8cb50b893fc66278cbb04393fbe6278cbb0b7d2e7666c8b9d003d3fb665d8b7d0a893fae65d8b7d12bd3fa665c83e49fcf32e43a34fe599762df40da4b3b99522cec4974fe398da32d44424d37996a34da7f0cc6d196a25b2697ccb518da34ba539ccb518da0a4a5c5ccb518da1542661cb8319862e2c3d44cc9999229cc4ee4fdf80ce134c47986bf1bc5303e5398c0e9cef2b3c0a589071ced3f7656784bf0baa39da6f4cacf0fe61d6473b4d77959e058c73b4c03912a0744601864f0e41352e44a8d4b03a139b644a8c031cd93c5e51b836d1e2e35da5f7ca3706da37a45f74d7b946e3c5c6bd4e35946e37a471a4d49946e034c6a44d6186da35841f685169fb70db45f780d30b85363e0db8d8f0c5d338667081b69bf337e40db4fd9836e0b541ab4e37836e127c2994d879b0e0b9a6aec3bd00861f6443a4bd9877a0c645ec8d5c9c470ef40218bd90e25354e6a983bc9aaf355c1de4ced863213a467689cf00c52f5e18c804317ae116a6d0c319091a35725f1cbe30631295e52b8301063136ae0af822f1b5636826d9cdb304a6057a6c6c15f1b5636325efcbdf0cde08ba6eec22f1bba388a6a2c2a700f635144a181289a9b0a9c3e28e371a9935c61538d7102513f5e01b862e9b3f367c21c4e079c0e02ba6b9cd730b7213a27eac74309d1368e03d8da317a136166c288d29fa7010c24687129817010c45588749b9f302c6e74ab18ece173c5584c118ece123c6084fd18ece20427e7c767081d3f363b380529f971d9c5004fc98ece206261ac5c7072230d2745c5c70d8e3a2a7e3c5c7020e30427e2c5c704493f0e2e389f69f83171c36a4fbf8b8e098a5cac14b0ac62e525bac14b094e2dd27dec14b0d253eee0a58a449f73052c3514fb7829618527dac4bf03aa2e527d9c4bf023a2dd252ac4bf130e295262fc4bf0f4a317a7d8c4bf0bed3ebe25f88709f5b12fc3554fab897e1d327d4c4bf08813e9e25f84469f4b0dd41c48b9499070dd403f8c829f470dd40648c5e9f430dd41274f9f86ea099277bc0d1128e3bda7cec0d102b22ac253dc0d1106e29ea7cdc0d1057e30427ccc0d113a93e5e06886a89f2b03440cc4f9381a208627c8c99f12062ac2699c99f09ce34ca7c7c99f04813e364cf81509f17267c3534f89933e0c2a7c3c55f046e320a7c2c55f0fde2dd27c1c55f035e317a7c0c55f04d92ed61cf85cd17693dfe1cf81e29efb0e7c0734f7b873e13425b1c67d05c22d8a744c67d06c63a227bcc67d049629ea7bbc67d10493dd633e89ac9ee719f41ad4f718cfa23aa7b7c67d0bf93db633e87b29ed719f427a4f698cfa15ea57ec5d107062bf27b3c5d1003230d27b2c5d10be629ea7b1c5d1045a34ca7b0c5d1115a30427afc5d10f793d762e8828e9eb717443624f598ba2050a7abc7ad04de0bca7aac7ad088612ea5f9c7ad13762fca72bc9d30d4a0f240b74d2193a61a9472b8d209ea71fcc4808bb49ea31fcc0088b949e9f1fcc4c08c829e9b1fcc2c78b749e971fcc34c8c5e9e9309845b14f4788662d8a7a2c8211a653d0e0ae8d329e831ca46994f3f81d22bf279ec55d15f93afe2a98ebe9e770c4461a4f3984562ac279bc4df15613cd648f8a7a9e6705fc53d4f318a0e29ea797c3f31d153cb63ed8c109e5701c46084f2982ae2ed2793c31517693c962718bb49e47225c5ca4f21918a2dd278fc62918bd3c7643389c29e3721540584f19888604da78bc7af06112fbe5068bee97db13e45f64de392262fb62048bec9c1b33047064de7996a379a6c5ccd51b1537566608acf174a375270bccaf1c2d39e666e8e789a5732ac6954de5995e3792665cccb1bc53c5666688c69e2733343f84f11999a1642787cccb00093c3666a806a9e17335419f4cc5998a0b5a784ccc509413c1e66287ec9e0b32bc4d84f0399ae1252780ccab0a913bfe65589629dfb32ac3184efb995621f277cccd70cd53bde61b80b89deb32c41924ef3996220b2778cccf0bd53bbe667891a9ddb333c1214eeb999e05e265bccb702593ba6655883e9dcf32dc2cf4ee5995e1fda771ccdd0a353b8666584e49dbf32640f24edd99ba1ed276dcccb103d3b66665815a9daf33543714ed599aa210a769ccaf08393b46657809a9d9f335428a4ecd999a042a765ccc107b13b2666082109d8f330402e4ec5995e19b2761ccc10b61295652a84809d8333745084ebf95a21d5a75eccb702d53aee66e86369d73337406d4eb79962219275accd5143d3ace65781229d6332bc1714eaf99aa07c2756ccd50b093aae66a83aa9d5333743744ea799820262752ccc108313a8e66089969d4333041264e9f998a112a74eccdf07a13a6e66f88e29d33335437d4e9799aa00c274accab04a93a4e66085f49d2333043b84e8f959e21ea746ccab12513a2e52a88329d1329fc4374e8799561442742ccab0bf53a0e655818696c72c043fa4e81998a030272cccc50c393026662894c9cf733143cd4e7798de)) (q (ReplayFast.packedGroup 6 0x432e3a98d6d164a2e146888b1f1fb22fd478c8a7714f2395c53390c71a3e430c4668d692192378c0ff8e86a193003c82f50c794ce29e453b87531d0e07fc10d90c598263082861c8fb2175430671490b38bae42cc70450b59b2615e468f4d7d96aa38a45f88be32172392c78d81fd0bae3824859905302123d5485fcfd91b8e356a859cbf1164a2e4c6888d831b8e2f746ad875313be3f645fa8f191eaa29dc72b8ac314ce384c54a8e8c9c572d745b0879f0d1e030c7158b6516aa42cc85f8ecd17c6392c78d81fd0bae371c6ad8bf51fb23c645c98d8317ba1d4c6888b2514ee395c7c38e34a17f2e4c6c18bdd0ea62d546028ccf164a2e145bf8d11132228540488acd17aa42fc6b18ca1119a35f47ea8e4b1e36368c0fe90bb0bae371c6ad8fd917ea3c6453b8e570a32299c85a50bf9726360c0848bdd0ea62d5460283e116ca2c946888d931e3607f42eb8dc71ab63f645fa8f1914ee395c7c38e34a16b42d46ee50b7a16e358a859cb5517e23d547ec8d5b1b8e175c0fe8f1b1c962f8c7668acd17e23d547ec8d5b1b8e175c0fe8f1b1c9639b46fc8b4f1fae28947ab8b931b062d5460283e11ada333c5c28b7f2166364c6b188cd217a347c1a286611faa42dc5ea4ecd971e416285ecd11164a29dc72b90bd217542ce5c98d831b0e2fc47aa8fd91ab6371c2eb81fd1e36392c6888e6d1bf228947ab8b25169e3f5c53b8e5717ba25bc5aa8c0507c235b4667857901c624dc4578d1f1faa2f5485e90bb01261c948598c9d17a633ac45f8ecd19a60e8474b50b39726360c5ee896f216622fc67486530a4a3a5a85ecf1b14ce33fa85dcd891f522e045bf8b1f18cb380476182f118c933fe5c98d8317ba1d4c28c90b51b9138ae5aa8bf11b9a414c5668e2b199e2dfc5c28d6316aa2fc45f18e4b1e3607f42eb8dc71ab63f645fa8f191eaa28540488ced216e344453b8b251cae295c6ab8db71c0e147c3a98a6719fd38ae85c81091eaa2f8c7ec8e4b1ab63c6c7158dc6a1732f8c6d950b7994235f285ac4b1158e3a327c3cab902563a125b8cab9202304ac7464d7d876e35f408f8fbb1b5e12ac64c8b25192242cc16c88bf17a617b48088b711f0d42ce6488ecd1bd62f04858c5ed17a5414e2f48a57171e414a857cac1086e15ca814cbf116ca356c6bc8fd9158210dc6f38f549f0b3e1454e8ba10abe18f45274c218a8e3caa7c3cf87184240a2856d017147a3bea6abcb93171e355a855cacb1aa542a678290a79f7e2052852cba500ee3f72766cb8517023b32851c56d108a3c32850cb5916ae3d2a84fcacd1bee17a284ecac1158a42446bc509b864e103478650998d2215f47a050979eaa270476f50959b6a346a62fcb5316a2317a81fcf55207d413e55d904ea1270ebc7f850919b9e371a5dfcbbf17963c2a5e1cbcf17863c2a5adcb5b17692fde610837504f6031258dcb6516362fdc7a54ea998ae3aa2847cb4f19c1423634f8acb17b2354c5d985e8a11721440f68dbaa11308ec4888f551a41421e6d18e4b16aa2f8a842ca65145e34aa776cdd31e1e3bb4232832b1eda3322776cdd31e1e119477650839cd242065fe9004a0ff2de411d8c9514362fec83eccf714e5350e5a78ce097a32f4400785471a8530366068bd0a0f736dc6c250799c9637740928da2a0ef316c82b50759b26368a755c6531d5541ce0d38ff2a0e3408c0468e54a0df2d1480b506d95d63cda835cc951a5d41a65268a5120cf28247ef4a5796aa295a832c8d12029418e4ff86b70fa541864ef8aef0d2213ec7a08c2b1ff1417e5358c191e5541764a58be49bc3147c6f0505b99ca2bec67450599596388a82bcf0f1996119466450559a363552829cacb1ab9355e6c28d56a0a3277c28f8f9919ca381c0138c531e89355e5658d56a09f27fc70c504d97e62d3c6c7504b98ce3b12824cd5b1ae24122590ce071b8a2ea46744b1d969e363a690cd21163a1a9435f816e963b2c745908bf8a093175c6e35047971a2e9459e4e1b893a13bc603cefb180e39a25f4cc6716f22d145f48e1b0e4e41162f29016a0872d1464c8b53171a2e3c5d28b3d1df62fec59885e518be400a820cc8d1fc540fe5a98b511a4e354281ecb7716f635e458d8bf71cae35426f7ccc111ca37ba683ca7d1932341a5f6c06709a623cc4e986a504de201c3958bec9ceb32ec66a8e7499f732ec5be8cfaa077178c6558ac31c2637cc41f4e1196f232d47084da9974a2b3c6d44d3b99822b3c69d4de380ce134c47989d30792378a81cc06709a623cc352804b17d9386e5bc8c931c3540de6278cbb075e16fa70ccaeb1c31370627b8cc11b813a3e60f8767001a3a3a81aca9d0ece18d44ed5033983e171c51a8e8ea06330842e387370d95360657f814b135e3602817cba1097e1eec527502d953a03440e089daa0572a744cf896713b53b7e53e855f05763b7a814c39f08a20312813cba1073e222c5275025984219f402b86caa0472a7433e846113b5408660f85d10e323a3a80fcc210ba20f4c365501d953a17443d889daa0372bfc3f984a91b0140665d087f301c2293a80bca7d0fe622a476f5015983e07147475013953a0a344ed501195fe0b7c6c0500f95fe02a46c0500d95fe19ec6c0500b974211b4527500994fa15dc76f500794fa1f5c76f500594fa040c76f500394fa122c76f4e79989a) (ReplayFast.packedGroup 6 0x2d5460283e1170a2dfc7258d93216e3f52786cacd1e1a3c647ec8e6d222a2adc6bd511597262d548838f19169e3f5c7ec8d5b1b8e175c0fe8f1b1c962f8c6e68d831b0e3e044ef8e2b222a3b340cf80b51fee3fe42ba849b18563d046dd511597262d548838f191fb2356c6e385d703fa3c6c7258be31b9a360c6c38f8113be28944e08f57188a422c7fc4f0da19e295c6ab8db71e1a3c6c7258b5517c6433c7158dcd222a2e4c6c18bdd1e362d5460283e11ada2d845a790cf1586441c7158cc7199e2fc45c28b7f138242ec12d90cca1773d547eb825b1a3e42ec4668d63221a364a88ac9331d993c360fe85d71e1a38ac5c98dcd1b06371c5ee8d5b1c2627044998ecc9e1b3c345c98d831b8e2f746ad911317e93c366e38d5b1fb22fd45aa8be316c2433c7158cc7199e2fc45c28b7f04b624cc08b9113210e414c6ee851f13823d5485d88cd0b82358c6d982c1109a381c6768be1078a3c32889c9df0ea62b0c5338ee9152a440c7f79085222330a4795510f91b62f4a886c75314ce3ba4881908520bd384e4ef875315862fc47ec8bf51eaa384c54a8a671dd1442e8458ff8a2132ecc5f151079cda37e2882cd7b14ce2dc2881ca61164a2c7c53b81ff1bc5440629283a111662c82743c73d02013a167428aa71d0d43fe5c98bdd1b06371c6e685d703fa3c6c7258be3175a2ec46f050db95d6122285ec4532167316c7a04d699892054c55a8ad8a16b304c10d4d7d97622eb46c390e5a1c233aa876cdc51c0e438657b8ce8a1bf2ad46f34eb7956e22e47fb50fd99d233925afc7e31a262a6474b4e2b96aa2d847158b5f089a0bdc87e8d5b2122356c56290f696bf38ac5aa8e2917262d7c4e08eb71cda37e45a78b551fb2356c8488fd721be371c7c085d703fa3c6c7258be31d9a2b148704eb79e32433c75b8a571aae2b0c8768a6721cd43b656690531b6e299c8768bf521ca39d487487531d293ade704909103fa356c78d8bf51c962f8c6e68d8317ba1d4c87790f096bf38ac5af8b6116aa38a475b90d71b9a2f8c7258f1b03fa175c70490d3219e42fc78c4eb79c562d5460283e116c22d3c6678e29170a2dfc75b811b0b1233f46b18d7d1b9a3b3485a8109132235a40fe90b2a16b39b46fc8a2516aa30141f08d6d169e333c5f88f551eae3f647eb8d5b1b8e175c0fe8f1b217a42d287bcb551b8e175c0fe8f1b1c962f8c76690dd1f02277c7368df9169e2fc47fc8c451eaa3f5c86f90e0a1fb38a45f88fd917ea3d5487e8c0507c235b46678e29172604244c8809121ee43ec8438d1f1b9a07f46c18e0917ba311486e89df12de436c7fd50f794ae355c7148b65170a2dfc87b8b651c522e4c6c18bdd13be43fc5c98d8317ba277c0a98c0507c235b45b28b81170a2dfc78d8d1f1c96364c5f18d63119a362488084b90d7a3b0c66b8de71af2424467890e0a203137470050ff83fa175c7048dc719e238d287bcdcd159a2f8c85c90871b6e392c6b18f1b119a07f46c485d71c12371c62290f721f2335c6f38d79116a381c3f1851f13be3fe287ececd17c6392c78d81fd1c123114868cb9320a6360c5ee89df158a43447fc50fb980a0f847148b93170a2dfc87d8dcd1b062b345ea90fd21f20bf467e8d631b263c6c0fe8ac51c1143ee7148b6517022e145bf8be32172392c6b18f1b119a07f46c485d71c12371c55e8d7909ba43ea87ecb65116a427287dc6bd1d9143e65c08b7f1d9612e476150f782a6393c87488151ff143d657590f38e7a1222878ca671a5543be5b28ab91c6939d653c8a671586313c73a8a7914ee299c5618c4f152a2a5c0ff8ff7043605241828f8b183a408c558867121dd39d674686dd0e8a281c7c98f8b01423fe473a8c27131e41c2877c98f1d2d43b65618d5b1f021d4c74a50eb9b3629ca872ca571aae36dc5618bf521ca04ac45c90e91fee0c1471c8e84a1d3147c2be834b17b5439e5c98d8317ba1d4c5618e94a1cb1d4c561812b1d09438e80d854f1d71436e86e8b931b9a360c24d8a991d2e1a4486d50e1a1ba25bc4ef8a79189e3fe47fb8c2709362a6474b808d131e1a4479b9035159a3cf286ecb931b9a43746c150df9f02277c55b8b55172622e46e38ff70bae07f478d8e4b17c637347668d8321bb15f41a590db959a36ec6c350d9944a39b46fc4c65969e33c47eb8e6d1bf13e065aa8b9317ba360c6e38dcd0bae35065f18d4103f9434e8698b4f17e233bc6c78dc71ab5434e5618bf116ca371c6ad8fd91eaa434c3a28f8b19e238d2869ca671a55435e5aa8c0507c235b45a78ccf17e22e4c6c18e6d17ba37e43a989df144a43040fe8f1b21ae43040fe8b931b062f744ef8b55180a0f8466790cb1ab642446228ac521a23fe286bcf551eae3f647eb90cf1ab6424456190d714f229dc8678b931b062f743a98b25163e430c8698d1ea1af170486b90d51a3d435e5c08b7f163e23ec86b8273017a3e046ca8c64a1af2b0c5aa8c0507c22e0c5bf8809174e299c5e98e8d152a12c47fb8dc919be236c78650d594f229dc5928b1f21a734b46f181ff1d094346566908b1b0d43366228f1b1c962e4c6c18b55180a0f846b68ccf170a347c47d90c3119a35a4160884d1faa2b1486650cf964a344458f90399cae29345288a53207143362e08bdd13be1c1c7388ff919be3c341018bd319d22e9c7038c9d2019)))) (q (q (q (ReplayFast.packedGroup 6 0x42ee53c8a77044e445c88d821a9afb35f488a50cb9fb23d52884d1090c06432a860cbe31bb9432e8658b552182356c5f18e4b1e3607f42eb8dc6a183295c6ab8acd1b6e442486590c10186443417b90bb17ea375c7258f1b03fa175c73a911321d139d65f88fd91eaa31145fa8e7521ee3fe47fd8eb51552126c54881110ce21fa46ed8fbf0d22447c6994e7582923e2c3388eb51d32194c853c6911bb5444e8608b651b8e2fc417b8d5b1fb23d544ef80c3221a33c471a5109a1964304061910d05ee11345f88b651726414c6c1910917ba392c4ef8f1b03fa175c6e38d5b1fb22fd47aa8cf11c69432e86590c1089a180c76650f797e23f645fa8f55153231147fd50e7956e31147fc50cba182030c86590c1089a439c8488ac521ed439e860844d1d9a432c5c98dcd1b062f744b78227159a361c85d8bf11ab63f645fa8f551c26439c7578a931c81439e6e68acd1726360c6c386911bee149467450cb85ee4302709ceb51d32194c70951038986374a860d0c1220a433c88190cb2182441486791031266434c5618a67220a42ec5f88b931ab63f645fa90e71ab6444c5fa50e797ba360c82989c11eaa439c6228a95151e3fbc8538e40a1cf3ba481d806515223efc72050cba21a24cc53390bb17e22e4c3cf868f20a6360c8848bdd1c96089c78d81fd0bae371c6ad8fd917ea3d5453b8a791c8206cc10d8c13145e3caa869cb552229440e8818f1b03fa175c6e390c1220a433c86990cb14ce42ec5f88d5b1fb22fd43478a7714f23d548738a0700ca3e4c7df80a11c822a4c0d98eaf0436304c3ea8f60a1cf2d945b88e34a20743046eb8e4aa197432c884879f20a5432e7258f1b03fa175c865879f20a5431e3a98227218d432e85d8bf11726360c5ee8753044e371c6ad8fd917ea1a3c86550d3a18244148678a672176295c6ab910d1586434c5668db72206356c87f87531d29434e8609105219e299c8609105219e2d545f18e4b1e3607f42eb90d321ce433a869d0531382434a881ca571aae36dc5338bf5220643a473a8b711be63ada881ca791586313c533875312de3a345b88a97220639d47578c1d069615f44c78f3f205a3cda6ebcb5517c544367148e0903fa3c6c7258b5517c543368848f0d1b8d441678c8fd916aa44546ad4e2b98923aca877c3d51b2543065a790c11d9a43bc4998b5d16c238ac85d9107144a433c78c8fd91fae356c848868f1eae37348678f191fb2356c6e385d703fa2ecc60283e11ada10a468f8dcd159a433c78c8fd91ab6371c2eb81fd1e36392c53c8a771726360c5ee8227176630148838a25164a2c7c72081b310ee2fb47ea8c1314d63acc7958c4d001e2f5436690b6a1df2d745b090c11d9a38ac6e68b931b062f743a98e6d2176441c51290ef1e323f647eb8d5b21221a3c7ab91051b9a356c6e385d703fa3c6c5d98c0507c235b45c98d8317ba447468f90cd14f229dc5c98dcd1b062f744b78227159a441c5128b25163e390454981b310ee3abc5f684c3182642dc88650efa19e38ac6e68b931b062f743a98e6d14ce43bc74a8ab91af543be5c98d8317ba089c3a990bb17e23f645fa90cb0d1e42445c98d8317ba1d4c87790f0a1d743ac6eb4d9b9b36338a88fcc331d6144368868eb2a19b392c5c98dcd1b062f744b78acd1b0e2ecc60290cca23b29e453b8227220e28945928b1f222e2fb488dcc13223329ac6105117836639027c3cf8717e944366268bd4a19b4334329847d19d23f546fb86cd0d222f5450c8e98a19b2e4c6e68d8317ba25bc5d98c0507c22b346c38eaf1d6a1a442618df71b2633a42d7893b17a9432e7aa90c79d0a2a3c72050c19c5643043cf90911ab63f6478c818d219d43067158dcd176630141f08d6d1726360c5ee8227159a42ec5f88b6113821e7c860909103fa356c78d8fd917ea392c78c8f55219e431c8658c651a3d35060d9821a98cb0f542828b19898e364c7ea8bd5182a21dc6268eb09c572d3c7158ecd21ba2e4c6e68d8317ba277c73690bb220e2c6449990cf1e323f647eb8eb71af52c6676690dd172637346c18bdd12de2b346c391071d323ad458c90cf1e323f5c3298e1399d21a446fb4b19a1ba2e4c6e68d8317ba277c5668d8715863fdc58c8ce920c237da715cdcd1726360c5ee89df1cda27047158e13031a433c6328d7a9c272e4c6e68d8317ba277c3a98acd1b0e441c5128e131eae31146a050fb988e39c47fc8ce9004e37da632d107144a3c646328f569a832b148854e13a19e2b0c5338e949c573f647098e2aa22b2f8c6e38f0d9c96175c78d81fc9c573c6486750d99a3e07f285dcb551c5242ec6e690d9217638ac786844d0c06414a86cd0d9222a030c6a08e08a1772d547158e2921762e4c6c18bdd13be2d845a78b551c562fc45b28f0d089a0bdc87d81fd0bae371c6ad8fd917ea3d546788e34a177436488a844d018638240fe8f1b1c962f8c3018ecca1f72e4c6c18bdd13be30141f08d6d1cda3c6c7258be31d9a248c0cf8d1f21f6067c5c98d8317ba277c8838bf121762f744ef8c451ff22adc6bd50bb9eaa3f5c75b8d7aa1f732ec6678bf11fb23d546228109012243ec7fc50d99e323f646ad8ccf17262d545b08b5d21b242443cf868f1eae371c2eb81fd1e36392c5f18dcd159a3b346c18109142a024485b8bd4a22b38ac0c690cea16f) (ReplayFast.packedGroup 6 0x1d4c5f88cef1fb2363c78c90cf158e43c286ecaeb1b9a2b348918b931b06361c8898bdd110e277c56290dd1ff204046158b1717e9453e5a08bf1199e024433088af229e364c78d8da303fa13742eb8e0d1b8e0c8489d4b199e362d046b68ccf228a364c2bc8b1909ba347a8a8cbfd2095453e5a28b8516fe261486b84ab1ac5451e5f889910af2451c7aa4dbb943224ec6dd514da282448a8a5cca51c5a195c7d3900ca293327480d51479cde364a8a2cc6b130a3b6c8a1cedf09552c665a08bf1163e15e40848d1f16323d528a0cb931b9a360c5ee8887159a361c301911315762bac4ff8100a27f36c46c950fb9a06401a89ec7ff1d1943768918b931b9a360c5ee89df21ba3fda5e0c69115de28645e04edb970a2dfc6358ca11db538a67148d869783314c7a0513598a644d289dcd5b219544be5668b931b9a360c6c3912f2275448e53e9122a16f3c6c1068d929c530b0c12290e4a24f3b3c6c088f4a247448c7668b931b9a360c5ee89df159a361c8938be122422f548949091224238a46e68acd1726360c6c38bdd13be2f845ea91291c1207f478d87cd061a2d3c5d98c0507c235b4113910917e233bc5c18b7f1ab63f646c790b704e634345e98ceb178244dc6678d9307aa083468f90bb1ea92f066e68bb3180a0f845c98d8317ba2b346fb8bc1226e362c6c95127a2462d045a78ecd22122e0c5bf8b1f224e371c2eb81fd061a1f3489e90fb21222dec67d90d71e1609cc6868bd31786236c7f5800b1c423eac59d8efea27b3b343e6830d15d637345668dc70bae07f478d8b41176630141f08b931b06361c5ee8b8316fe341c7678c8118d617046ff8d931f4e33ac4048c5b08a62dbc7a091312116424285bcb411dbe306c6358c671b263d5416090b6a2772bac5c98dcd1b062f744438abb20c543ee5758dcd176630141f08d6d1726360c5ee89df159a361c8458ac521f62f542638d1f22731df4896513798ae2bac22991358de63d0286acc1522672584665510b92c23a8a893cb651c6a3b343e69123061a37345668b931b062f744ef8d8717e2356c7ec91271eaa442c5a78b41221238a45b28b8316fe2c7c8998d7916f243540fe8e0921ae33ec64682731e1639f4686800b17a638847d588db16763bfa899cb931b9a360c5ee81530082437a893cdcd17262bac5a08ecd1b062f744438acd22122d945c18b7f18ce0c343e68d07202e3b7c17c8a3d0e2e09cc5ea8d0d101233ac5b786f318a62fec71e8f41105207846bc909d015a15ca892cbc71da92c661908d46a26333ec76750d5969e2fc46778d5b1b1e2d047668dcd176630141f08d6d1726360c5ee8227159a442478d8e4b21aa347c8988e0d16322d0458f8cc10a0a035c6a34b19999e0f5458c5131972637346c18bdd02a62d9435e8d7918922ad456c50d5976630141f08b931b062f7488490bb199e1f746c98c6598d603ec6834a91901a0c8470651239d9a448c5488b931b9a360c5ee89df159a361c632912122164242632cdcd15222e4c6c18bdd0ea631945338ac7031a3a52891cecd15222e4c6e68d8317ba277c5668d8722462f845ea912122524242891cb931b9a360c7668a911b8e175c0fe912317ba1d4c86a913115d62d145668b931b9a360c5d98c0507c2371c2eb81fd1e3644945a78bdd13be361c8849107144a3c647ab8fd718ce405c8018edf0e2e3e9c25591271b9a2ecc60283e11ada2e4c6c18bdd110e39b45c18b7f1c7a2dbc5bb88091ac2331c47d90af1a3d449e8488ac521f63fe47fb8bd51856126c7378ce9224e364a898d0cf14ce2b1c0c68e94a23b44746c350d79ba23b7c63b8e7ca23b104c28190e4a16f31347594c65969e32bc6e68acd1b8e175c0fe8f1b1c962ecc60283e11ada2e4c6c18bdd044e442488390cf1e323f5c3e68c650f9a2d148838b4f219e3c647eb8caf1e3637345d98c0507c235b45c98d8317ba331c47d8d1f216e4472632cc650f9a2d148838b4f219e3c647eb8caf172637346c18bdd223a1df485b4c659a3e3194861d0c30b823b3a885cac5221542de85b90d698cb333c63250b7a20e2d3c8678f191fae37345d98c0507c22e4c6c18bdd159a447466787dd073a10446c98bd518d603ec85b512f8c161bcc6dd512d972637346c18bdd110e04045698572a2572bac5c98dcd1b062f74443810115a615ca6e5c7ff1b9544a656290faa24f37dc2298f40a24b2f7466882b101f633ac6c98aef2165448e6e68ecd1522371c2eb81fd1726360c5ee875319be43548918a67158e063474a512399be37345668dc70bae07f478d8bb3180a0f846b68b931b062f744438e6d1b0e44248838a2517062dfc8678f5718ce422c5759091168a1f3480190171f4e1c5c71e8ab316de2ddc4048d7b1ac2331c47d88451a3e3724879c43721e533fe7d39002a1ab2d3c78d8bb3180a0f846b68b931b062f743a9910917e233bc7ec8d8f1e323d548678c6714ce2b1c0c690d51a3e2d143e6880d19fe341a548cdcd1ab63f6478c8a91219d4486209850317a5447e6468e7c9523356c5f88cef169e363c5c98d8317ba1d4c5b28a671c6a2aa655c8ffb82563ba25d6cdc70bae07f478d8e4b17c62eb45d890fca1ef39046568ee6a22714941d08dbaa21731148854e7596aa43025fad0991b75350628e8eb515263902715ca7914ee38ac7208c131a81)) (q (ReplayFast.packedGroup 6 0x39f467d8bc322c9414646d8b3aa28b38845fa90d322c62d040a9916116f644245b29145210e13745fd86bd20a235e28b2cc791bfe2f4a828cc4915822b6287cce2b21be333c66b90f8a2af2ad40a98dbb17aa39bc85c896120be086c0d385992001455666f90b117aa2bac55d90629f0339f46468c851af2357c69a4c6598ca42e28a2cb5517ea42ec66784110fba2f5476dcedb217136ee62587891fe9458e5fa910522c636ec49990ce9b772d3c6dd51299d4208c4676514da29a2f526ddcbf5220a433c8b18a571aae36dc5f88cef1b762fd48829129219d36ee87f8d5b1b1e2b1c5758dbb0dba1d147c791590ae62b4c08051598a4a0e846ed4dbb958e43c2894ca670ea62fd48a78ab91d29456e292911787b6040280ec57921714306330893b1d6938065aa9114a2c72fd488290cf031a458a7d8cb8117222dfc5c78d891f623b0c70082f11df13e1e20985031bc143ae66b90eaa2c7458c5fa9105219e3e1c3a28ac715d63e3c2b98ad30201458e5a78bf5220a433c0c69162a1a3405c17e516397ea44148678bf119de2e4c8b18bf5220a433c66f8a571aae36dc8b0910917e233bc5b28d5517062dfc868851f21fe356c6c78b55168a1f347c38be30e8a281c0328e4b1f123e3c7df8f1b03fa175c860901d222e421c8798b6f16ee20246bc82730f2e357c6e88edf1a6a31dc6408fe51b0224ac5e95163a0a6360c8668bdd1ab61d4c6c78ac721e143ce3e68b4514fa337c8b0910917062dfc86b913104e6131c4048e07174e1bcc672511794ce1f345a28d5b1fb245845f88b8316fe445c5b78b77101240a41398caf18ce425a860caeb14ce1f345a28b551ab63f64563916117ea2d9442288fb2182421c88b8b77229e43cc6bc511796aa45848848bf121ae12ac88b8f5518ce43ee87d8e3ca1a31d4c5fa9105219e2b1c5338e949f0f2fd488290cf21a6356c7c3901d97ea453a88bcbf5170a2dfc88b90b91ac6333c124901d1c81445e53c8a7712c230543ee8f61222e086a709cc5b1ec542ce5ee90b319d52eb65778f44a1332f6c5628c4f1f163e3c8ae8ff70202309c4658f9099ef33dc7f14b8789262e1a80ec87719d92f6e28f81ed10a22f6a8b0cbf5221a458466f901d159a180c5628aeb169e42645d683051f9e04045698572a03b45845fa910d22122d9458f901d16822b347098cc70efa421c8688bf5221a45845628acd1c26295c6ab8db715d6337c5f0914f03c2458c28f8bad1c0e0c147e79062a1a3414c868915b219a44a462183210d2e35e45bc8d46a2c7277c7fc8ff71856311c0898f411641384e5628aeb19be384c5d683051f9e040456985729c272b145758cdf110e04045698572a2532e4c6c18bdd1b0e2f544ef9128a03b2fd48869161158a2bac66f910514ae355c5c990cf14ce063480e851f17ba360c56690531b6e2f847038e13188e1d147c5915ca2c32b345fa8b4f221a2bac56291610fc6180c84c8bad060a3f3c0808ad30ae545865fa910d15d6295c6ab8db716aa44245f8916122c622f43be81e1145e43046dd91091726319c8ac905321a245146c14dbba2b636ec8ac851f1f0232046358d5b1bfe42e47ec8ce51eaa316c0f68f63188a13548ae5163958a2bac52b8d571b6e2fc48b18dbb13be2d3c5fa8bf119de2e4c8aa90531b0643346c38d5b2116455c6c751639f02356c7ec916317262f746c19053061a1f3428f8b45158a2bac5aa8bf522122e0c5bf8c671632400c6838e071f4e0834623810d1a1a42e47fc905108a633928b1cf55188a45740a4830522a63f3c0808ad30ae545865fa910d158a2bac8828b4f189e2fc467790cf14ce384c3a986dd0e8a281c7c08f8b1ab6363c53c91531d6e3fe48118c271ca92eb65fa8b4f17e233bc7c08d5b1b1e3adc8a7515f90522fa284cc6030fc62b145758a571aae36dc5fa89df110e3fe47fb810118562c5c84c915f175a356a8afcaeb158a1f8c4ef8ff918564264301888702023fdc58b8c2712de313c5f88cef1b1e3cfc53c8eb716be40b40468f36a03b2b14627875313be221c7468ff91fee04045308c2718762a5458b86091e6e32e480e892ca2b72fd48ad8bf0a2bb147c5628ff91ce207b45ed515ba0a643448668c45227536ee5fa914f13be2d3c5fa8dbb21a6356a8acc30d0f9a2d145c18b7f202e400c3a58fa7221f3c2c686910ea2af3adc8a7515598ce03745a28b5517ea44245c18b7f0f9a0c3480b90031a0e1d2c7d38ccf101a08341968f0b1a1a421c85c8bd312c2236c8608ea1046233b28a9c1ed10a2376a709c18d14ce3a528a7cb6521a638d26ddcbf119de3f646c78cf11ea945166578b4516aa2fd45f18bdd052a44246158c29188e3bb45ea90b9181a451258ccc6705f2341a891c7cd168a341a86ecc77202d2fd65c98dcd1b062b345fa90dd21ca2f548918bdd110e361c3018bc11bee370c67450e59b0e198c2f690e4a29b2f0467550b18cc642c286ed1230c06448c8a090dc97eb448c3018bf51cda45346bd4bf597ea453486e8b7b169e448c5c98dcd1b062f744b78bb3180a0f845668d8722122fc46778b651fb2363c58c8bf5229a43745bd9123172637346c18bdd12de2ecc60283e1159a361c8848dbb229e384a58ccbd52226384c58c81fd0bae371c71a50dd96ca43748488e3497eb45347368d7b169e37345c98d8317ba) (ReplayFast.packedGroup 6 0x3c647ab8fd91772373456690cf1e323f646ad8dc70bae07f478d8b4518ce2ecc60283e11726360c5ee8cff196233543e690051dbe36bc1398bf51b262c646e690cf1e323f646ad8dc70bae07f478d8bb3180a0f848838fd718ce2d1467f8cb10f9a40146d78bf51b262a245468a7914ee331c47d88451b9a2ecc60283e11ada433c78c8fd91ab6371c2eb81fd1a3e258478d8dc91726360c5ee87b701ba441c5128b25163e417c5f689051d3e3a4429f895922552c667c08ceb226e2f547148b1897733b348a08d7a9bcf33fc5f88cef1fb2363c78c8571219d38ae6e48d478ffe3a0a7decc4b17a93a6e4b085791d454426576901497eb2e145bf80fb041a358a67fcacd169e33fa8b0cfb3205f2a748175163905229ca67fccff0c06458c5a08cff198e45845bd8a571aae36dc5fa910917e233bc5c98b8316fe3a6c5fa8fbd21a6356a7dec153044e458c5a08cff198e45845bd8bf522122fc46778b6517022dfc7ec8d8f21a61df48438fbd1eaa351c0058e211b122fec35e8d791c56333c7618cd71582379a6a3cbf5210e434c1139163168245845bd8b7d22122d945c98d47199e38ac6bc8c6d191a1af473e8e0317f62f4c5dc8b3c9a8f45848b18b7b17ea421c8698b4122122d9458f8d470d7a35e46b4914e9d37147c5ee90ff1b06356c8298fd91b1e448474d8d0f1eaa22f46328e751cfa002c6e887cd1f4e135c887511596aa445274dcbf50efa421a7decb4122c22dec8848c67191e0c846878bfb224242c451e81d7202e340c7de8e9a9a1f2dec71e83211a1d33fe8b0916316f6295c6ab8db717ea44245f88cef16ca33fc28f90ff1ab63f646c78b41205243cc814916314ae355c6db8cff21fe356c5f88cef1b1e3f645fa91572052458c52b8d571b6e33fc87f8d5b17e233bc6c784dd18ce458c5a08bf52212421c86087170bca405a8abcf5522ae29e453b89911f19455e26e9086a1e743cc7aa915715d6350400587171c4233f45fd86bd1af22b0476d8e2b086a3e5486f915901423ad474c8b15214d455e5f88a571aae36dc87f8d5b1fb243cc7aa8a7914ee2fd484389911f193b6e6678edb1f61437e21a893d22b23e3c0804d41a2c645845bd8a571aae36dc5fa8d411c0e02448a78b4122c22dec5be910916ca2e4c86f8d7918da323435e8e0322ae2fea86fc0ad1c56437c7e4860c96231a446298a191ec543ce66a9163168245845bd8bf522122c7c6338c8f15d643cc52b8d5718ce458c5a08b551b6e43fc28f916116f62fd48848b652182279c00587171c423e9c80b8bfb19a220a46bc8ac11f02261467290b90742316c5888572a1e7421c1908d4717f61a5c51e81d7202e340c7de8e3d1d37380c5dd8e9a96233f3c7a14edb96aa333c0848eda9a8345848848c91216239f27c6c9e71f1a20e41ee8fc122b23e543f48d409f1b3a8c75385471046086a860d161191e147c8b18b7b14ae355c6db91091c7a380c66f90b11b7a381c32990c1136619843388f8d1f1e389c5888d309d13268c7445029a2c6295c6ab8db719fe43fc6ad8b4114fa2d545f88cef1b1e3f645c98bdd1b06147c8b08b7b17ea44245b29053224240a41869162a05340a48b08b931b06414c890916316822dec8848c671c7a1c5c3e69016a0533d548148c651cfa002c7108bfb0d7a35e43e690f32262333c26383d51c56381c85c893d015a3e3473c502994ae355c8b08db721fe356c8908bf516aa2f8c7258f1b03fa175c5f88cef1b1e29e453b91631682147c5bd910917062dfc58f9087205239f40058dd11c423e9c7d584d71dfe1f346868f0b17a6236c59d4deb9f6244946f54c65a2c244845aa8bf522122d946468c911af2381c56080ad1bce3e2449e8e2b199e0b04632502997e2356c7ec8f5522c22d946aa8c8d192232148148e071a6a3e24208893d1c8145166c98f1a99ff2d5467f8bf517c6392c78d81fd0bae371a67fcb1f19fe002c7d5910922c62d048a2916116f6388477f8b3b17f638546c48fa90e2e2fd48a78dd702a6089c5f88cef16ca356c7ec8d8f217635e480e8f5521f23182721cc511e6d407655a888712de458c5fa8321203a421c6698e4319b22bac21b848899ff45145fa8dd721a645848b18b7b168233fc5fa914f17e233bc5b28d5b1fb2363c7aa91551ad235e28aacb4122c22dec5be9109172631b464690bb1c062fec8abcbd3174e2cf28a2cbf5229e458c44386e709ba39d48438abb0e7a38627c0cb8316fe101c5d38808a16b312456084371fe933fe8b0910919fe38f280ecb4116aa2fd48848c670642405c8438cd1130a407475750bb97ea42ec5f84cffa2c244245c18b7f18ce323c7018bd317722eec67f8808a17720a435e8f552176421a720ce41187e0da485a8eb2a177264485d4b879d9e2e1c7854feb958202b47fa4dd79bae356c5fa90d2996f32dc61f8c029baf458c5a0916116f62fd48848bf119de2e4c5c18b7f163e3f646c78dd721a6392c78d81fd0bae453c7f5800b0e2e37447108fa71f56135c7c08cfd1c422fd48698a7914ee458c5a08b5522c22dec8848bf116ca45147aa8c67202e17945fd83211052421c8ab8d789f03360c829830d22421f346868eff1e1641445e94feba2c62d0453e916116f644245c98feb110e054c8b0916316f644245b28d5522aa3e027f5cd8320a60c3489087cd1fd6))) (q (q (ReplayFast.packedGroup 6 0x33bc6f38d51157242145358bf902a632bc82f8f2b155234ac6af8db3185232c4663825b1a963fd48438c8919ae05b46f74bc3879e2b346db5165930a05048a8512b991e1d848958b0d0e3e004c7bd8bfd1fd233ee35c8e68969b12145b84dbf964634a46da8d1b1aaa38dc6778de717f244544888c9318da319c64c8caf2186060c3938d1d031e2cd46a58e691962399485a8d4c99cf339c57c8dbe9baf375c5d98be31c963c6c6da8d1b1a913df651e8cfd0e3e3df47708b4d1db1407655f90849baf2ecc5f18e4b1e36375c6da8d1b1aaa38dc5f98b4f17662f8c7258f1b164634a46da8d1b1aaa38dc6778de71aa22ebc6c18bdd223640748434dd797662f8c7258f1b1a522c8c6eb8cfb1bc236d468d8d551c6e33bc5f98de71aa2446c8438b4f1c963c6c5918d291c6e33bc6f38bf91b6a38fc6a890bb1a42177c5a189df19c233c46a68b7b01862c3451e902920be36ca67dcbb317c6392c78d8d2916460f3c6db8af91b6a339c68d8d551c6e33bc5f98de71aa2446c8438b4f203945563838d82a1f33234697501d9c963c6c5918d291c6e33bc6f38bf91b6a38fc6a890bb1a42177c5a189df19c233c46a68b7b01862c3451e902920be36ca85dc7532175375e5d98be31c963c6c6da8d1b1aaa38dc6eb8bf2a177367c5a78ce09baf2ecc5f18e4b1e362c8c6948db51a36355471b8cef1bce354471f8aff1bae339c3a98d9f169e33826ebcd2119ce277c88d9087169e2c8c6948e3719de379c5fc85df16862e9c64d8bab19c233c42038d4d16f6030c5868a3d167a31f480b4bf59932319c5a28bf49c8311fc8a4512398ce448a892c7d10eca3d92715cab9198e14647154b3b8a6a166480050a7985a3d8258aceb312ee3c1281bd0370e5a393655a83af1abe39347f84f95968a1f348a84d279a06380a8a8cc6722a240126f3cde714a6349a76dcb5517c535065a98b511bce2fe258ecb1d19dd367e55c8a65025615c47744ffb957229947fd4af195e22bd47b34f1d9686137435e8cf799ee3912673cbdd0a3e0f3c6c18ce71e3a2eac5d78afb1b3d3e3650d8d2f1a7e35da6dfc51f1b7d41ce55a8c4920e543063e6844d21b9455e7f182f1171543765fd8e1121ba28f2765c4dd191a1af47084d5d9db2223c7704d63997a2f8c6678d63199e32f452b81d3021221346ae8ced00561fe47654d639b663b646b18c711b2e235473f50f3987e150c782503b825622e481d5029968a31ac4c29016a153228c2a18c4521523fba887cff51e0a3acc66b8877199e319676387f919d9453e0a98ff497db09dc5f68efaa06f310c55a8d5f1c9a40da6b4cb43061a18845fd512b968609dc5868bed9c42323c0058e2ea0af33940138e06961b13745fd4be591ca0a8c5964ebd974a192473b4cad8afe2cdc76350699832310c71f909720d22adc627836f195a32246a583af1296357c47c814f1c9e3dac7b68f791ebe3d8440a8d9d1ca642d45438ebd17ca308c58690571bb532b66218c67209639a46678cad0d72352c1d7894b1abe23e40a78f6b1ebe3af46118dd29b9736d482ad05517e544b65948ed29dbf29d46da8b18a25314d402090009c8f2d142038ba717eb2dd48035105985644126d7cb4513821f3447d8daea12f33bc82ad0551c6d2c666918ce0a22b346c7ed50ef86de3caa861cba117363d326f1ca091bc5296e634820d1d8929860cb8dbca16b30ec81b51058c7e374a883cc19220d29be5ee82951b3a374c62b8bd49e772bc457a8f3aa20f0dbc7b0814f15b138067f7872d1fe1379e8348d269a4341a469050fb98ce2d1467f8cb10f9a448487d4bb99772379c6ad8e011772379c6ad8acd1b9a371c2eb81fd1e362ecc60283e11ada2e4c6c18a571aae36dc87f8753195e33fc6589107168a29bc6ad8dcd19fe228c54380ff212244147664a6f9fae3c6486789150bc6299c7669091223a1f348828a6f158e063485a8e831a3e298452d88fb0436430c86490eea20b2e4c6ad8acd1b0644743e68b451b8e175c0fe8f1b176630141f08d6d14ae355c6db90ff044e44146578cff196223ec8618ccf07aa131c6c98bd5182a313477251059a3e1df485acd5b159a371c2eb81fd1e362ecc60283e11cda295c6ab8db721fe03740a98caf19fe32c458f8cc1216a35846468b771cfa002c38b8dad1f52405c6318c6b14e6364c66b910b8fba442a5dccbf119de2ee488290cf222a2ee45f88cef16322ee488290cf19fe12148868a6719622fc45c18b7f163e2d548698b450f9a44846ad8fd91eaa323c6339097202e09cc25589b903061c5c5fa8e7d21722acc5b78b771012331c47d8845210e391c73a8d2b12c2412c0328ccf065a3f048944b199b1e38046ad5115a22a299c67f8b930fa2414c6c18bdd0ea62b1c0c68d2aa22b363c88a8d5aa0bf003c82f4be199fe32c43e68b4518ce400c47d880d1b5e2f847d84bb999fe2e4c6e68acd1b06361c5ee888717722c645dc8a67220e2fc46778aeb031a3b7c5dc8dcd172606345638a671b062f743a98d2a9dbf3f5c6c78f551b9a2b346ad8dc70bae07f478d8ac7176630141f08b931b062f743a98e6d1b0e33fc6588b8316fe2d143e68c67202e3b7c38b8273225a337c84590911c7a3a0c5b788091b9635ea58ccecd06762bac563911302022b4c2b94daf99aa20346338d06977339b48838a25219e) (ReplayFast.packedGroup 6 0x3c6c76d8e4aa0bb312456c5193a3262c8c69491551bce354482e8a4b1a422c8c69491551bce35446da8b5517c62fe48ca91671a3635528b3c68f191e2d146338c9916aa2f8c5918d291bce35445fc8ce122ce2fa43478c8f168a2ae453591791c7e34ac8438cc703c2045c0b6907922f630648b45167a22a31b44888b7722ce391c8618f291a3946566a68df3222a3edc8c051939b6a460a6e0c4591d8e37048c8c02b1e45463e4998e8ca31b36b47028d2f00563ed28c5ce6b029e357a8c4ce2f220f002c5198dad1c0a34bc0158fa4a20b151c5358c190af2130c6089105220d461e6da9182a2872d146338985228634628c2ca9516312ac60a4830520462ac28c1cd1b1a9130365a291689f1733043a28a071f1639ac6d98c0d1bca3b4465886b9216a352a735ca6b001e30647b04d479572045c6a34ded9bda3b228bfc9c122fd46068c08a6b0e8a281c7c58f6118523f9c73551819cfe338468d8d54a2ff20347ca4e7f890a3fea7f3cab911723ee62428fee9f6f24446498b451572319c5358cbd145e151c0078c0d1b6626148a88cb11d2a1d147c590b51a961ae40c78ed103060ce467e8fb71f723b647f38c711cfd37ce6f98ce11a3635526f9cc43157222e42428fef1be63fea8bed17d18862ae445c8485203a37cc7f7517d99c2346c6aa51699b6630348b4517b82da2d146338a6b1e5a30447c4863f1abe352c35c8e69107a060c6c49029202e36cc1938ec919c6333c66b8dd318563fd28bcc745140e3e247b08c291a712fa63478c8f168a151c00790871b6630340b69168a2ab36d484b505da0ba37bc6da9055149634845918d291bce2fe48aa8db517d2346c6aa4be999c231246cf87451f1234e28aad15517d235528aacb55182636d45358ce1222a367c2b8903b19322d146368a0700ca35347b08fbf16ee151c87990871a9613dc0c79155208145de5358c1d14960ae4842874520563e428bac547182141766da8d1b1a913ca63938d0b21863ca28b7ced91dc217c46cb5043957e31246098a6b0ae2410c62487451f1234e2821cee9203a2a3c608860d1e0937be6da909697d336d468d51558e4e342c8618f53174e3d346ebca9d201538fe533825b1a552ece5a78bb29b7f1c7c8238dfc97672ecc5f18e4b1e362c8c6948dbf1b6a346c6aa8e3719de379c5fc8e3f175e375c64c8c67168a455488a8c6d192624445f48bb317c6392c78d8db51a3635245d98be31c963c6c6da9155222a346c6aa8ce119ce1d4c5918d291c6e33bc6f38d5114d637bc5bb8d4d090a06345b84def9572375c5d98be31c963c6c5918d291b7e36d468d8d551c6e33bc6f38bf922aa44544888c9318da2d146338c9919c2339c4ef8def17662f8c7258f1b1b6a346c6aa8e3719c2339c3a98b231a5233bc6f38d5114d632c40c68b709bdf36640279161107a002c734905b0d7235346f78d4a97d3348417b8b7917d236644249043009e3e147914f3b822e12c47464def890a42d28aacbb317c6392c78d8dbf1b6a346c6aa8e371bae2c8c6948cef1bce2fe471f91551a36339c6f78d48a2ab34843b091731a92392c78d8db5164634a468d8d551c6e33bc6f38d5117f2339c0a9876105ee43f46a68baf1c963c6c5918d291a36355471b8cef1bce354460e8ce7156a313c6708c4313be22e47f8915517523cec8b7517385ee319c5bd900720b543f66338c191b66357c8148d4b030633ee6448cfaa0b7323c7015007968a002c38b8e21202e31fe2f28bfa9b7f2ecc5f18e4b1e3636d468d8dbf1a912f0e7748a951fdd36fe5a78dbea2e3339c4ef8ce92116399a6dfcbb317c6392c78d8b231a5236d468d8d551c6e33bc6f38bf91c7e375c64c8b451b7e34843b082f722e2375c5d98be31c963c6c6da8d1b1aaa38dc6778e3f1b7e348417b8bc318ce338467389df156a31fc5b78b7b1a9a22e46218ff1200e416a63fcab51bae2ecc5f18e4b1e3636d468d8d551c6e33bc71f8dbf1a420bdc5e18c6719c2339c4ef8c7f05ee2ecc5f18e4b1e362c8c6948d1b1aaa38dc6778de717f21d846338d5119ce054c647905f1abe36cc6a590290d72060c7344c7f9a9a22e46218fef1fe22a1c66f8c7f21fa2ad417b8bb317c6392c78d8b231a52346c6aa8e3719de379c5fc8761168a319c6a88ce702a645cc5d98be31c963c6c5918d291a36355471b8cef1bce2fe43b08ce70d5a2c340098bfd1cd23b144f486b90d2e33b46a590ed0f3241728b9d0871b76417c87691651b6545c688a8c6d19262de45fa916717f6430c51e505ba2de2be482d516f83da422c672516d85ee1d846339003202e38840c18f0122d72cbc734500799be2d1457f8407200e04344288d81193a2c8287ecc9721da065c01390fca2d326148a84c7f968a2e9c2038e47200e31fc6c04dbf9bae2ecc5f18e4b1e3636d468d8d551c6e33846738b231a5233bc6f38d5114d61d4c6f791151b7e2ddc6a68485031a2dc26dfcdd717662f8c7258f1b164634a46da8d1b1aaa38dc6778de717f2339c6f791151222324c6368ab9168a33846a88a6b13be1d4c6df9167196206345b85167968a319c64c8e471b32013c7c28f269b33319c80390171b3234760c18d1d166a39a25facb4518ce179448b9003205e2fd2723cb451932101c723902f200537be68d8d5519c21d4c5d98be31c963c6c5918d291c6e)) (q (ReplayFast.packedGroup 6 0x338468d8d54a20f324c5d7868f16ee441c82d503b9c963c6c6da903b1a36355281dcedb1826392c78d8b231a5246746f78de717f236d45358baf17622ecc2f48ce10ae2346c6a4903b1b3e35343a28a0700ca3e247358f611f7e36cc8798c6b130a352c4958c8523122ae482e5189a22a13dc5bb818f23124634820879f04d2002c14f88cd1a7e3fb422c8bbd1ac643da715c16d14d61d4c82f8d471c56364c6e488e5054637940928dec9817328c6f45197a32e302a765cc9b174e44aa70dc20918ea31f470d4b3d96862df409c912b1df5302e5668c0aa2ab304c795519d969e467476dcedb1c963c6c5918d291aa245546f3518594d6461285ac9e31c914686814818302da450c63c8de4a33b46748d04c3f89ba30fa8cecb5517c5464e50d89411ea1375e69a8d54a0f731b426e8b430bbe2df45bd907b1c8a2ccc598904106ee34fc68584591bae3c845d286c11bfa44160cd8ce29d0f2bac55d8e86a343392c78d8db5230646847258f1b220a372c5918d291dbe37bc6f38bf91b6a464c8ce8d4d216a44545bc918b167a421a85ac1531a792c6645c8b18a33b2dec8ce51a19c963c6c6da91831c963c6c6f78a4b1a4236d48828dcb14ae2c8c6948de717f2464c3a98bb3157246846a690b50ea629ac65889df15723b2c88a8fb71dd142d685a90871c7e338468d8d54a16b319c4ef875302da42d4535815321fa45f479550b5a22a324c8bf90b5090a338468d8d54a16b324c0b68cc1157229ac85a913d1a9641e435c8cfb031e20f46d68a551fc232a40158e8d12662ffa8c2c25b1d293ba64ef87531dd23cac8c28c291fdd44f655c811722793b2e6218ee9230a3fba8d0cab90ea646843478c8f198205b482f8c0ca343421c71f8ce11a363552882ce4b1e3636d48c18e4b1e3637bc6da91931496441469089df23423b7c6da91932236421c5918d291bde379c5fc8b551d9644548b48af0a343348c6a64b879b6a030c6918d4ca20b392c78d8db52306392c78d8db50ea6367c6708d1b1aa9464e8c98edb1c963c6c5918d2922aa40de6f38d509e532dec5be8f28a3332aec894519394fa464c78d8e4b16aa2f8a857caeb0efa42ba726caeb158210dc8578e511fe9391e6368b791c8d3ca65a18f28a33723e47cb91590bce0402794cf2920f62cc477d51678476177c6bc8d1f0a8e304c5358ab518923d848b351799bce2fe261fce452323004c6808d0b1a6e066c8c85175982629ac8ba507b991a2df4636871f0026411c6858dfd10923f8a8c9d1931b6a460a605d07b1815464e8c98b231a5245546f38bf9187e1d845aa8db517c6295c5d98b4105ee45e461f8db523262c8c69491551bce2fe45aa8be31766462c8cd9114a2f3421c59e8ab316f22dec88a8d4d188645e47268c4318ce0bdc5a08761061a1b9c2f28ddd202e060c67d8d4b206e4662726cf0105a6377472687cd130a36cc88291989c9b310c63382f7168245b480b8c890a5e1d2c6a58e4d206e337c5c39198a08b342c0098c64a33f2bac3018100a333465c8cc4b3d9b6a0bdc5a0876116aa2f8c8ce8d4d167a319c17b8b410ec2467c17b904518ea2fd28cfc5e521592cf6632906998ce28f480b8cd100262ff464c8985009e36cc834911518da2cf28cecc6705ee1d84647919d191e319c17b8b410ec241142f290aca33b319438f801303ae3dec5fe8d0319f63fa4717504598ce0bdc5a08761165e39a48228182a3170bdc5a08c990ec231b45bc8c9317ea45b4586804f22572cf451e519b85ee2d043b08a571b6a2d548cd8c6705ee2d045bd912aa33735348bc84dd1e022ccc8cd8c791912450c6a5918b1b65466e26e8ab519820bdc5a0876122da3034668800f183245ea8cccc0b159a36146db8dbd15d62f6c45e873d1cce37c4080508198ce39743e69080a2f3310c633871f147a004c80b8bfd19f6352c6af9037029e39ac6d980fb010a465c5da5189991a462259ed0c31679402e3938d0b20163d326e0cced0ff237028cbcb8d17fd3b2e5a080c31d9530fe6e58c3f16aa36d45918d2922aa379c5fc9193232e2d0464c8cb116f645e46098a6b156a45a484385471ec2053c82e5179a22a08ec64691791e51465e6a688a3211e346c6aa4c6596862fea8abc18f190e455a8bcc18f166245e477d5169a2d22ad45bd8cb10bbe31245a08c1317c613745868a3d002640a46ca8db31cd6053c3c38ff51c2e335c667884d18c930fe6098b551b6a2f8c5918d2922aa379c5fc8a6b232632645a08af1210e151c7b084d50f0e348c6a68b7b018630fc6098a6b0a8e3d840a78ab520b930fe88a823b1e52063c5988d4b1df630fc51e8eb320521f746d94f29991a31b45bd90411c22342c48b8dd71e412bc66da8b4118262d545f18a6b149a292c5788b4101863b2c887911495e335346278c45156e348c0a4830509aa20547e48c111cd63efc65e8db31d66333c82e911516f22bc48798f7895e331b46358c1d15e232645268d4b203e321c0c78f6722ae30e43938f2919fa021476c4d2399e2348c6704d1d860a3f2456c510f956a45a40618b7b0bbe2d046098be3189213745868a3d002640a46ca8db31cd6053c3c3910ea2d3338468d8d549d972dec2ef8c8d1d962c340c791798e3e075c7bd8d031fd238ba8c9ca7d2325459e0a78ad89cbb05b44068e5ca32b3d840a75193a326) (ReplayFast.packedGroup 6 0x452c5f88b93159a37346738d8302a644748728ecd1ac63584865514b9cda2d945f8914b1aae2fc45608b851eaa3f646ad8acd1b6e43fc0a9909118862b628a5cd791ac23f647aa9079212141766ab8acd1b6e43fc0a9910d219a310c7c54b8595822e140a9905c970b355c6738acd1b9a36dc88690ff1ab641e26bec6f31bb5432e8bd90caa2772fc485f8f549ac72fc45c98fbd1b063e2c6b18c4922753ef67de8e049ac72d546e68be31c963c6c0fe85d71b8d46267368d5717e22e4c61b8c912312355c5aa8c91186e31e467f8cb116ca2e4c6b18d57190a324461b8c7917262b346db90ff02a63e2c6c18dc717aa175c0fe8f1b1686300c6be8df716aa2ba43798c531e82334463c8c77180a0f8467f8cb1170a2dfc86b84ab1dc244dc6c94d7d96aa355c5668db721fe0de460283e119fe35f46c38bd51b8e33a430585d715ee26fc0fe8ceb1e362d0c6ff8ba71d9a452c0558ea91b25358e6ad8d7922f62b047028d83159a37347c5804120a636dc5f18153029e393c7e4851f011623f47038d630de62ba46298e791dc615cc3e98f632172333c0f4886319a2362c67683c51bb9358e6ab8db71bfe33928c4cf551fb2356c6b08acd1c0a36dc6c190ff02a63e2a68ccaeb0fa538163838bdd02a63fac5ea8af915f62c827c5cdcd181a010468e517b99fe2fc407f8b1ca0f333fc5f888a3163930365b290d31af12fa65618a650ea645545178e949be7254458c51078c9237a2852cca721493e3664a8c9f1f193b9e53283411d2944d65749134a22314646ea4d3982a6444469c4bb397663ae2594d00115be3862595cc131e55461e0d58e7ca0b7182c17a8e26a02b049c80a518193ce3042879c0131a16458a887cc9314e5440e60c800f18ae22bc8814d3d958201043e94dc19a2a3b5a854c60b07b61f4a86ecd791f4b2de46974b279dfe2c9c5fd4d1d95823fd2884c1b9221145a60b890e6a32f1d843108c64a0cb2b9c62a9064982319d458ac6d31a613a1e45e8e86963332443648e7c9a472aec37990629e53327c39c90a5170f1c9475c4d2199e634828baccef21fa355471b50699b42360c2f44de7964634a45fc8de71b6a425a7efcecd1fbe1df48434fdf998e376667f8cb116ee32346368b4f17721af45a08bfb03ae340c7018ecb17a536165bb8c8d202e1c5c7014d57879e17a45658a571aae46746c28b8d1aa5361652b8d57233a36146ec4a53944a37e67368df894a329445268a0914a63f7a81bcb231a5240da5d9cde90a9d2fd66378ba51f65445653c9049a0922c7287ecd1b1ae2382260bca6d182e308263dcc7b1cd142f657790bc94c32bbc5819020a0af147c82b8e07175229828afc2f722bd43165a08c99161a28f480b804f1e99462e7038c5719ca415c2298bac9db7316c5d650c196822de48604bb18efa2f6c72650939876424a776c9f31e9936766ce8eec9787311c7388ff9004e376a744c6531d1145de4ef87531586313c535917722222b0c2428bc2a33b46745d88be31db546465a184dd1e0130fe5bc8c3f161a2cc48c8503ba2c2002a76dcb4f1db53b7e68d8fda9a771a5c69d4dbf97fa33ea83bc45320ed30fe26e8b7918da30fc72288491b7d3b6e7258f1b1b6a460c76d8edf20be36cc0a98e4b1e3637bc525903b1a422c8c6948de717f236d4535918b1b4630848628dcb0ec20bdc87e9029222a28f46368b7917ea319276fce4b1e3636d48c18edb233a392c78d8edf1b6a37bc525903b1a422d045918d291bce2fe45d9918b1b4641a47258f1b1b6a2c8c6948def1bce2fe45d79175060a2e1c794854714d6304c7b0814f156a2cea794d11504763ca46918d4ca0d3372c3b082f722e635348348b19156e0bdc3b0854714ae29ac6218b151f9243f46084b15860a3fc47f78cdf0e5a2c5460c8db3232e0c341069122a0d344546368b7917ea41a46324b158a8e29ac7b0814f15b1462e8ce8e4b1e363b6c6f78a4b207634846da8b231a52379c5fc85df231613745918d29233a37bc6f38bf90bbe3b7c6da8b4119322ebc58a8b231a52467476d8def1bce2fe46da8bb1156a312468d8d5519c245a46a68d1d19e12c5688a8c6d16f241ec6a68b1519622c34009912b208e013c7d2884921b92c566228edb233a2c6455b8c13149a292c5d78bb11a46052440a8fbf162a34fc8ab8f792152352a58ac4f71d662c546678dc0a317372c8c582f722e644548d08d4d1b6639ac0a78d3ca2d345a4887519797b6465a81dce4b1e3636d48c18e4b1e36467481d8dcb1db643cc6d18547164634a46f78de717f236d476f918118ce2d1464c868f20b62ae42a39187191e1a3c5358745140e3e247358f611abe36cc87e8d4b20522cac594892b087a1c5c7738bbd1fc9461e71f8ce11a36355282dd05b222946068c08d4ca0b731b45bb905b00161c5c8b0804f202d40ee76d8e4b21e6368c2a38f1b1b6a29ac60991751ec2281c8c18edb1dbe29345258d9f1e6543ce7258f1b1b6a43cc8ce8e4b1e363b7c81d8dcb230e2ae476d8db518ce2c8c6948def1bce2fe40b68baf220e392c78d903b1b96461c55c8b231a523b6c6f78de717f205b46608db514d637cc6a6868f17d2323c6068c191cd6281c6a38d2b20f2331c0f0917aa20f445464991071a9a460473f800f1f1636cc41e8183124a26146d68cfd1c0a34646538dfca1e7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec65aa8bb115d62b0467381532002221c8a6877d15be12225d8cdcd210e44345d8877d1f792ec65bd914b19fe32c46308bb1231239f40058e2116862fea5d8cdcd17613ef656081532002221c5758adf0911453660283e11ada347c0fe914ca29732ac67f8b65229632bc1908fbd16f62e1477a914b06422d548a3877d1676310c6dd8e4d02a62f6c5668d56a28f30141f08d6d16ca421c68f8dcd03fa339c2eb81531b8e451a77acef51b9e12f46e38f8916aa2cec87d8e3496772d9459d8f16a28f36ec6bc4b55980a0f846b68b6513ce347c0fe85d71b8e01046bc4b8599fe38145c2842916aa310c3968e4c970b30141f08d6d17e2421c68f8dcd03fa339c0a99097170a38225aacb65221a373c6e391411c6938165b28d791ac239448484fbd9f7a452c1908c0507c235b467f8cb116ca2e4c7028d791ac230345668fd91b9a339c6c18dc701ba175c0fe8f1b1a3e392c5aa91471b9a339c06e8661077610a4716514797aa325c72890911c7a1c5c519836b19fa35bc8a38e6f1b2610a44b0905f1d363a848588cd709d63f5402c8e1d1d7222fc6bf4b55980a0f846b6914b06422d947028d79159a30346e68dc70bae07f468f8b931b063ef45aa8e05180a0f846b6914b06422d946bc8dc70bae07f468f89e71e2e30141f08b651af230346e68dc70bae07f478d914b1f7a35847668d631b260be47258d6d0642347c67380dd19fe32c45f88cef12c2417c85883b110463cbc7528d8f03263f5418e85a318023b525aacbd51d9a2d541dd8dcd1b8e175c0fe8f1b1c96339c06e8c0507c2333c106832d1b263f540b089611d492d567668cff1962448a6bfcc9d17693a6e2148e9a9ca333fc7288bf0980335fc6004d6385f233fc6588e6f19fa1d2c07d8ece967730348a58c0507c235b41908b651af237346e385d703fa347c6738887157627fc70c4f2f95122a1c7974e059f7a452c1908c0507c235b47028dcd1676347c0fe8041229b175c6e38ce702a62d9471a90fb956a14d48004b3b96ca2cec2cc8dcd19ce054c6dd90fb1c6938b67538ea31046151c85850fb968633fc6588dc72122175c71e81fd00161c5c78d8fa719fa43ec6e68ce701ba2e4c6c18acd180a0f842148e9b1b2638b4737914ca1f743ec7664b3b9b9a339c0a98ab5167542c68588d63043538168a58321210e3ef45c98e0516aa2f8c7258f1b03fa175c6e38bdd06423aa48434e059b0638145d84ef59dea29d47794bb1959a355c5d8851f19fe32c471e800b0e2e3e9c2cc8b4315d61df45668d5719fe32c45c7906897632ec4886506998ce40a487d8f81202e42e452b8ce519a23a6c1d08c5b1ec60cd25d8cc43176136865aa8da120d2427c7218bdc97ff2d548344a5797fe295a529cba5211942e65aa90b897af2d545eb4bd996aa2f627abca531ead37e66fc8fd69ac339b46b04f2596aa3c92793cb551e4d2ed65aa8bb49ea72d547a94db796aa368278bce6d1e2d35ee7368d7a9aaf36dc6ab4fb196aa2f8a602cb5518093816560859902a640044438adf1c31358e5f88a77163942c65f88a79163930865358c209d532d9471a8ab502a62cea6ddcc43157a3fd27decb551f7a36ec66f914b064230141f08d6d16ca42747548b5517e2425c673888713be337c60283e11ada33fc8578d1f03fa175c7048dc718863fc46ad8a8b16393aa66bc8c0d1b8e175c0fe91391a3d2e166218abd15b1394615a8b1ca2732bac89c4fbd9aae36ec8a58321159a37346db8c0d221a421c6218abd0b323fd40a98bb09b77452c1908dbb16aa452c1908cdf180a0f846b68b651726339c6c1888706f23ef46bc8c0d159a371c88e90e50bae3b345ea81fd1a3e14744d986611a622b6c7134dbb9b9a30348438c6199be318457b8ae91b76221c8574dbb9aae295c5608599159a36dc66f8b8f0a3e36f4209866317fe381c28e8dbb1ca215ca630cd5715822b346db8cdf18c22c045c28d57159a36dc66f85ed1bc2221c8574b85a15e221c045851f1c9e36ec7034c619aae2d546db8b931bb623e46dd8b210cc617b40c44feb98963faa7decb931b062b348728fbca297355c8a58b7b18c22e146068ea91ab62b346db90ff02a642c46b14ea99aae2e14606914b17e22e4c7ec8f55189245ec7548e05159a4392754cd83159a3e2c8298db702a63e1a630cd5716aa33fc6588bf1163e462473e800b1f5231847548acd02a6340c47a800b1f623e7c5608ad916aa312489d8c491ace33fc65884c70f9a3b3a6b3cecd1cda2fc47aa8fd9228235ea89dcbe31c963c6c0fe85d722753e7e73682271a0623d45198d6f1f3e359c0058cff19622d945f88b1f1af235846068fd91eaa371c8bd85d71d9a07f42638f1b1daa39e46f584b7179e2f1c1018ee518e22d2465b4ee596aa392c67f8cb1098e3b5460283e117e233bc6f584b7040632846c78fd51b262a1c4268c151dc939e65aa800b1f4e1c5c5c98b8316fe34347a94fb196aa39b40a98fa7180a0f845f88b6517262e0c5bf8fb11ac635e46b08c0d1fb237347aa8d831b8e45ec5ea85d71d9a07f41ea8f1b1b26343489b8cea9d53147c6738acd1b9a36dc60690ff0082356c7ec8f55189245ec7c5905311f23f2447e8ea9098e0f5470390b91cf2182c6be4ea99aae339c5668db721fe356c8bd905319fe32c473e8d0311ea1f347674b859cda) (ReplayFast.packedGroup 6 0x46046e450eb9fb23c648a78bf11ac231b467f8cb116ca2c945c98d11163e43ac5598ac7157640e471a8b431c9642446468fab1d9a45ec7aa882917f61c7c0eb8ecb1a4e2ed2875cfd91e32453c5c98d831b0e2fc484b8d6118da30141f08d6d19fe32c45b28b251a222c7c8758e351fbe43cc8978bd51c522f146758af719d243640c688bd0efa40e48458b79168637245c188db116a347c0fe8e0916fa2c640058d03179a458286ccb931b06361c7ef8b6521d638d4879912f17aa38a45e28ceb15ee33a48a78aeb17e2425c6738887180a0f8486c8b931b06361c7ef8b6521d638d4879912f17aa38a45e28ceb15ee33a48a78bf1212e339c60283e119b2422c7d68cd712b239ec5c98d831c52361c5f8909719fe32c45c18ce915ee33ac5d38c9d08fe36046ff88f51c2a2ee273dcdc9160a39ec6b08c95180a0f846b68cff19622e045bf85c109ae087c6c48dd11ade297c7618e1d1a3e2f240fe8fe51c1139ee3e68fd9052a1edc60283e119fe32c45f88cef1e163b3c66984b7199e0be439c8d8f1eaa364c5448c151cf61eac6654fad95d6221c4ff8488a1b344e474385732116372466b8b82979b23d40278f0a94bf358464a8c0507c235b467f8cb1098e297c68f8b7903fa380c7044bc5993a37fc52f4e1582663c2a5c1ccff1962236c5c18d61192a30141f08d6d19fe32c42e084d7043e38546e88d6f198a2f145e68e1d1fca131c86c4b838f9a3c2a86cd0d91c11422e5f890971e36368c0fe908b1c1133165c08b831989336667389e715d6221c4ff8488a1e73f7c5b290eb1c6a3f648a78aeb1726360c6c38ce7110e358467f8cb117022e0c8868b77223a447c845800b210e38543be90f319b2358467f8cb1229e44345bb8b931b06447488f8a331ade002c7d68dad0e2e32345c88b1f19ae26cc5c58bd519663bfc673829517e237dc08c8b051d7638746508ccf05f242e486a8f5499b312247318cd90e7a33a473a8cc591b6331277fcf53174e3902879caeb17022e0c74381011cea33641ed8cc511b633a27efcb6521d638d47ec914f15d62e4c6c18d8719ce221c6b08cff19622fc48a0910d16ee32347ef8fa122f6444c3018b431eaa15cc4148cd721e62fea7efd14f16ca43ac71a9141221a2bac67388871ac23f7c77f8dd91ac13bfe84389e713fe12228a0d1411d9943ae7ec914f15d62e4c6c18d8717e2339c4438d61180a0f846b68e4b1b8e42442eb8b77191a07f47d58ecd1f4245ec88986031eaa44e42b9882921d6347a7d5cd6116ee2df45c98d8318da33fc6588b8316fe2c7c88e911f00161c5c6818e211f4e3eac47a8a5f16863bfc68691611ea6013c7858b6920a1422e6ec8d60a29f358460283e11ada33fc6588b65158a453c8458cab1819422e5c98d831b0e422c5628aeb19ce221c14a8c0507c235b474389ff0202467c3e98cc703c228bc3be8cd722e2339c4ef8b931b06358460283e11ada2ea46fb90b31e8230ac61c8c531fe22f541d78c951c1e356c8668dc718063b342eb81191c5207f475d8f1b1a3e3eec6e48d93098e23d4851517199d245c457b8c2b186e30a46228c4719d6383c6ce8bd5193a356c8668dc71d9a175c7148dff03fa433c78d8d1f227e3d5a8a7cd7b1c6a39446069079229e392c6e38b7916862d5476685d715224362851c8db2145383e6b08cff1962303483c8b791686458c4148e0e99f333e46714fb19b8e3ec47864b899fca2e247694d619ac2297a7dec4c31d59414e0c6857294bf2d3c5dc4c0d969e2ee25aacacd172637346c18d87211644e27d0cb4f177135866b08acd172637346c18d871f420c34766911309ba2d543738ce7110e331c60283e116ca2bac2b98ac11af2371c2eb81fd1e3630446e44d619ac23e846638c0d14be30ac6258c4920a6339c0a98887158213745aa900115d62b7c2445053a0a6166426e9086a0a744348298cc71f79414e8298acd1aae2dec67f8cb117e2147c87f8e071ab63f647aa84dd210e318471e871719fa39bc85c8aeb122e179474d84c3229220e402f8ce522b234ca829c30d20a5297e7d08a5f181a3e842cc8d191f1623e45608acd198e393418691591c09297e26e90869a33339c0a98d1c9ac33e846b08e5116ca453c6bc8abd188638147d08d6116ca453c6bc8d19157a310c6638cff01ae421c2cc8e4d1b761b8452f514f9ca2392c1868ecc9ac33e846ad8d611a322af462184dd229d41e65f88fd920f23d528a7d087159a355c2cc914f21fd38168298ce702a62b627d0cfa11c0a41745f88c0d157a310c67f8b1d151601047fa8a5f91f2393c40a8acd22a63fc2725cfb11c963c6c0fe85d71b8d41767d08e05181a32ec82e8d5a9c0b2fc47d08d191ac241e47ec8f55197638147668a5f17c22d5252fcfa1172637345628acd1b06361c8458d1916ca339c4438aeb0fa627fc78b4d199b9a2b345c98d831b0e422c5628ce7110e054c62180411c9234646fb8ae915be1f4a68ccac519ce277c8458ff1110e33a458b8d1894c7298c52f8f369f432d947d08d7921222dec5c98c0d1b9a360c5b28acd229633fc6588f17168644bc8a08bfb17aa3b340eb8d0316313e865608b651f42339c0a98bb116f642448948e34976338345d84fa1976237348868b7b1c1b452c67f8cb117022e445bf8b8f16862c3470680131b2a3e8467184cb1df1)) (q (ReplayFast.packedGroup 6 0x35840a98bdd19862ffc1f08d6d1ae2175c6e38d3d14d62ab269ecd3d176a2cfc67f8eda983f30ac7a24edba33a454c78d815317ba2b3447c8ddb15de393c88a90131aae36f46618d8317fe0f847cb814f189e2b145ed8e551db630c460f8d9319e6354c7e98a1b05863ca269ecbb517dd2ab65048d4099ff325c64a8bf3199335e471b51539ac236d48c14b3fa092054c7278815188a2b348ae8d56a09335840a9911517ba330c5ff83e11ada3f24451898b1e664124528501f94ee407a679caef02a62b346ab8f9721d21a447a24bb582a62ed488acd6117ba330c5ff83e11ada44546794bb582a62b346618c431c9e205447c8bb5167e29c48a98e66967f054c6618bb5159a310c55e8e4f102a3f2447c8b3f14a2332456688f922a62cfc5288153159a33fc6618bb518862af454d8e4f011620540a78c4f19763fe47f88aad21262a0457a8f67160e3ce44658d3c99933ccc45c91531fe12cfe0a98cc3176a35840a98bdd159a330c5ff83e11ada35c42eb8dc71ab6310c55e8e4f102a23e458e88b922a63fc2661cacd1aae2eac5d78de0976b35840a98bdd17fe0f846b68d710bae371c5da8cef1c6a38da5dacbb51412350280fcb1d14a12ed65668bb514962af454d8e4f189e404c5358aeb1e712ed60a98bb514e2147c6ab8ce5149a292c6218abd1536393c0458815029e313c65d8bdb15d23fc45568e55119634f2855cd83215529c65d48dbd1aad2ed657d8c431c9e205447c91531ccd343e6b082f7168a05b48d08d9309ba3c6c6a68b7b22e6343c6478bfb22da1c7c5dd8bb49ce73894690512397822f745ff4b9f973e20228b7c8cd053e45ba57ccbd517fd394e3248fdc955b2ab45538e52a2631e7c53e91309cc332ec730507795f241da66accd51382448a823cc6f208d398e55d8e629c371d845b58e1aa0c32b0c2be9060a2c7324c5bc91629bc739cc6f15019953a4062818ca7120612bd657a901ea04b29c48124bf796962fda5cfcb9f167e330a579caf31991303e5798c0e9b07360c2f44fd59faa36ca59ecb7b1679341e66a8d06995b0e9c65650ad968242b25afc2b516bd430618690c0a10327045a2908096ff27047ca4f1d96f23c7279dca671e7545b65a0916c97db2dec5f64b0d96862c32687c2771a1d456e55d915aa18f15c486350639576418a712cab91c49461e5bd9186a0b71adc82d4b81886e3472773cac71dcd2fa62f18be8a2532aec894503f98922b62849cab721253b6e2298edaa23f2ddc88f515594ca45526fccdf9207d41065bb90409bf337e4528506799e6419a6a0ccf31a8141be633840720dd2fae5668db7211a17a45c68bea99ff147c6728d569b9b147c6d24d2395d2348a5c9c3e11b2546766b0919ca29f311c0cb8e669bf33d5453b8b4f1bf144ce22991329ac32b346b05027953a409a5dcc2cd1d5935866b08b4f17722de48a78b931b9a33fc6588b8116fe2e3c8978a570c0643fc66b89e7210e137435e8cf9161943fe5c98dcd171e44bc52b8b4f1772355c6b090ff172637345c7912f14ae2d3c5dc8d61110e39442038bd321a620a48b98aeb221a2b143f185729ca3221c5c98dcd171e44bc52b8e511b0a319c8658fb11ab539468868ac50fc62bac2b950ffa1fe356c8658e5118ce20a48868d85080e45cc5e950d3a196434c6ad4e47a1ae403a6c2cd61169e2ee48a78cff196236147238bd2a25f2d3c5dc914f172637346b08cff19621f34186912f177e2e4c6e6912f0f9a42e413990791ac22d3c5dc8b79229e33fc658912121ad41e6886907921a6356a85ccb931b9a31ac85c8c1b169e2ee46b08d090d7a421c4f3912f061a453c5f88f810efa25845e98b0121a6356c7ec8f55221620e419a8f6d1bb63d7c83b4bbfa0063e9c7c08bd31b0a443483c8fb11ab534268978b4f17720c343e68d6116f2453c5c98dcd1aae33fc6588bfb0e3e28f400981d71c42341468490171a16340c2e08f8118ee29cc5758bd319ae380c5df910d198a2b1483c8e751ab622f487f88870da61222897c7cd1ac22d3c5dc8b79229e33fc6588c67202e20a451e8d68a197432c5f850cd988e3fc25b2c2f91da9453e5a78b4117712e4e5c98d831ac231b467f8cb1229e2d946ad8d7b219a4244897914116fa2ddc88e911f17aa002c38b836b1a0623d48758d6119fe32c48a78b651ab642445bb8d7b219a45045c98d83223a447c68188f51b8e175c0fe8f1b1ba244bc5ea8abb180a0f846b68917174e013c7858ecf1e4e236c2638dc91a3e22f466c50eba2c22d0c1e581731772452478584b716b52d968a78b931b0635846368cff19622d948758173122e445c7258fd91e3243ac88b830d219e211447d8b25122e05cc663914f17e2425c67387531726360c6b08c6d180a0f846b68cff1962351c8978bd51c52336468f81fd1c122df45bb903a9c9738d48488b7d16ee447481dd03b223d351e5338d471ce9445e59290eb122e05cc663914f15d62e4c6c18d8719ce221c6b08c6d19fe32c45b29117164a43ac5c98d831b0e30141f08d6d1c96371c76685d71f42444c0fe84dd2271445e71a9141221a2df45bb8c8d22c2002c701911f19d2337c88b5139a272347a592d0eb1fb23c645c98d831b0e339c4438c0507c235b45b28b251a222c7c5638abb207238d418684dd0dce392c6e38ecd0bae444c0fe8f1b1a3e) (ReplayFast.packedGroup 6 0x5b464b8b7e95af330c5ee9107215537c65668d5717b6311c35b8ff11be21f4a6accd6122a20f846b68d710bae371c6bc8d5915ad353e7c7805e9fab35848a883e11ada35c42eb8c451876375e6eb8bf298172e9c3248c0a94d3307452691150cb626347bc8a691ca935666b0915107c235b46b885d71b8e35546bc8d1b0b32347c6da4ad79eda310c7fa4ffd98922ad47fa4b4b9c9e022c3e94b3998de2ce27a7cacd1aae198c2f68de0a20f2e9464f9106968f330c5ee8a1b21552ce638b8b39168e2d2c7a74f6b9ed63104566803908923b046118c531bbe376a583cae718aa1f4c7608fc501152c4e6b08b129ecf38dc6778d40a04b35848a883e11ada35c42eb8dc71ab612145ab4f839ac22d445a98f829a27330c5ee802b21552f0e81c8bf8967f0ad475b4b0b9ac22c8c6948def22f12a8e4ff8d3096272d4c5a88f82a2572d0c8958b269b773db46dd50c79ac23c6c50490c722a21d4c8aa8ac72109431e1f08d6d1ae2175c6e390431b12446c68f90c709ee2fba863c57114121d4c8aa8cbd145e431c7428ccf0962372409285191d9145466618bdd17fd3f260058e21164d2ed65be879f1f692fd647c814f205f408c72a4fb59ac22ebc3e68b4520063ed48178bf4a09335e471b8cef1a81320606b880d0c4232026fccfd91bf134f67aa8d40a2bb29dc5ab4c819ac20ac46838ecf0bbe317c2e04d0796820ac46838ecf190217043a5901b1c422dbc5fd4a6399be2ea45d586110dea42ac5668d8719d2149482c8d61193a2eac5d3847f1f6a403282cd05923392ac66b08d709b9b327476784d70e96374480d8b6f16312c066b08aeb21fa3f6c5608489031a45d469050379ac236d484b9036a15742ac8ce4afb95f62c0481acde11aad2bde7fb8d61162e126c57b8c4f206a277c18291151b9a3f3c1f08aeb020235b44538d711562175c60e8dc71ab63ce281acb170936313c7388c27206a29f44438a63155e229c0804a6395d63cdc531902b1e6229346bd8f38a06b35846138af7222a37341f08aeb1ada35c42eb8dc71ab629f480f8a7b1e663cc42f390350202229c7c84b57963a35025accb5916ae45e27a4c7d5145e3a5a8a9cafb15ee2eac6754f3994122c746a05013a0263ce27b6cc4f02a6053c7278815159a355c88a8f6d22a6404c7a48ac517b62bac8ae8ff7184e126c72a8a6d1a793d267a48cd71c9e054c7b68acd1aae022c5628bdb15d60ccc3e94f499ac246740a98cc317ba360c7a48fd32092393c88a915320262b346ab8f6d160237845ff83e11ada35c42eb8dc7176a3f2447e88150a3e053c6278cff20ae381c623915114da2b145758ff11caa2c4c61886b71d81449e7608e271872333c8935151a33a35840a9851f17ba2b346ab8bb519862ffc1f08d6d1ae2175c6e38f6d160237848a990491b063d247e98cff1c0e311c82b8e4f102a34f45458ac51fe13d2615a823f1a7933fe67f8c9d174e091423f91490a9e3ae417c8bf31c6a38da8a9c153159a355c5ed9152a08b41146975153a2a635848ce8ab71eda044c72788151fee32c47338c45186e054c5ee8acd1aae2c046f0851f229e381c64e8cc317fe0f846b68d710bae371c5da8d83011623e47b48f97056a2a3454484851fa609141ed8f4919b6454466b87d315462b8c0f5515394fa34f28a8cebb0e4a001c6d68d6521ba0be4896cd6118ce317c896904aa1bb356c7ec8f5517e6348471b90dd1a813db656688f91bb63db48a88d61233a454c727881502a62f7456688f91bb63db4582909316162ed459f8cc317fe0f846b68d710bae371c5e18cff156e355c6de8d5b1fb2360c04588b91d6e344c65884851fa640946b082c319a235c42eb82f91c3a335c4ff87d2a04b3d545f98d211c6e35046aa8d791a6a08ec0c790c0a2a3188c69e4e1d9c3a34846a08b410ec2454270ecd611b8e33bc71b8d551af234d408c8e1d0e4a001c62f8d651222412a7b6d153156e054c56688f91bb6355c72788151f923db469e88b916062f6c5748f429eef38dc541ccef1a413db656688f91bb63db40a98acd1aae2a0c5ed8f769edb054c5668d571c9e20547cb8bdb15d2307c8ae4dd79bae38da7bbce4f102a2b3447c8ddb22a62adc5818f9717592c0e6158b031fe12a0e8ce8d6102a62f745668d571b7a2f0c6618d83047e3f4c1618a83150229d45da8b3f17fe0f846b68d710bae371c67f8cdd22a62adc47c8ddb1f920154727808b1eee3dd47b6814f189e1b8419e83af204a3d9c6188c3918b22c1c62d8d531caa303c4658e870fa638647fe8cd715aa2b5c6ac8f291e26364c7ea8f1b1b4620d46d48d4e9ecf3e5c7b3814e9787454c55b8153159a23e46ed8d571c9e205428f8f97029e313c82b8e072126311c6298bc3204a3fc45458d3d15022a147b3cf6715563d1269ecd6102a62f746618bff07c235b46b885d71b8e356c88a88f9203e3de28a9cb3f02a62b3447c8ddb1aae29c47e488fd1c9e022c28f8f9722a634f482b8e072316311c6298cf3175a33440f08db31db614247608adb1a613b6e8ce815317ba330c5ff83e11e36364c6c18db31db635b47e488fd00aa347c77582a3199a19e47608cd711a2354c5d28ca71cee190c08f8da69b673f2447e8d249db73f2447e8ccf1a4934f66b0815317ba330c5ff83e11ada35c42eb8dc71a7a33bc71a8e369a7b))) (q (q (ReplayFast.packedGroup 6 0x2d0c32b8ca518de2dec7c2900e94b72bac5668a7107b6182c3e985e70cb645441f08d6d1ae22ee452d8aeb159a29c41ed860b0fa6179c7c9898d22a20f846b68e0b1a3e36d46f78b0b1a963e1c0c78b1b141229ac7c3915107c208ec7358d211b26063474a8ca5113a32c488f8cf30e2d2c6e8208dad00161e7c88f4a5b9a9a373470491751a3e35546a58a51082212446438d2120aa364c310882914b620f40c18dad1636063c70f4e0b9f0e2f748a883e11986360c2488d93194a227462a8b011746406c38b879f223d315662a81b9204129463be8a511f26299c70590670a8e2a025dccf1b1b4636d481b8def161635346a58a4d0a8e2a040c78f87191a34848c3823b001636b48204e7795d60f6c30587d301163f147b5865a9db733045668a710c162bac3e9808b1f8a3f0c7df8fcf1c4e3b0472f8f4718ae10045498a8d1e0a3baa5b1caeb159a29c41ed851f1aae2eec703860b0fa6196c8a883e11ada35c42eb8dc71ab6445453e901f1ef2268c32982f516c5425661882f51d812eee5ee8acd14e22bac7308db307b645441f08d6d1ae2330c6c18c9d177640cc84a8cdf1e9e09143e98d4d1b9a38248ba8fd30cb6022c78d8d551fb641543018fc1155a3b6c68f8bb91ced42566d98acd14e22bac7309033177632748a883e11ada35c42eb8dc71ab63f6478c9115212a36cc5668a7115d639848198bbb193a2aac6a78da707b62bac6618bdd1b062b3488a8ccf098e2ee47e98f1b0c06456c86f8db5206e196c82a8a4d14b2385c7de8eb29b4f317475c4d4f955632745758bdd159a29c46618d831a9e325462e8eb9098e2ee47e98f1b0c06456c6da9037131a41545358c131ec1353e5558c9d159a29c48a883e11ada3f6c68d8dcd1b6a324478d8d4f17462ee43248bb29a9f2f7466190aaa12b3cb45a390951d723aec66787e11902282481b915d1e36347c6f18e3b0efa13ac7318d4f1d4d39de5a38d431346194c8ce8b6319b63b72666d11501fe3ef276dc54713223a8a640cc9d168e425475c8ccf159a29c46408edb159a29c4575915107c235b468f877d0a8e398c0458fc11d453b6e6a68b771a5e1c9c6d6800b223e2d846794c8195d645441f08d6d1616347c3be85471cc6022c7e08ea2a12b1c9462f87251b5a153c5a38c9d1a5e2dbc203901a9e5b2bac8a883e11ada35c42eb8dc7209235e47ed8a091c6e346c5358bf31b6a304c68f877d0a8e398c7c78f2ca06745441f08d6d192232546e68fda9f7b02247bc4c5d95562f74661854f220e42aa8cec54f1556330c5ee910721552ee6575915107c2330c5ee8d83199e131c2d786cd1fa6364c71d85250c06456c26180f71f9e2ee2555ccc317ba2aaa5ddcbdd159a29c45758e611b6645441f08d6d19862eec887919d168e3f6c6e68aab1c7946766d98bbb221e325c64e8acd14e22bac730915107c235b48ce8c97193a1a5c75c854f18162f7466190aaa33b46745758bdd159a29c48a883e11ada330c6c18d1b1b6a3c6c68f877d1cc626347e782cd18ba333c17c805902823f4c71d8d930a4a03dc7de519d9aaa3f6c71b8cef14a22ab46a98d4d1a3e1df4731865b0116179c7e08a811a42458c6d68725233a3ae271ed15107c235b46b885d71b8e35e47328fdb1a3636d471b8cef209228245268c9715d6347c3be8e630cb6022c2f38fc1150234845bd8e3d001628cc5fe912d22a20f846b68d1f0efa4676667919c95033e4c53591151c7e3b9c7bc8a811f35354e5bb8e651c7a002c38b8dad1a5e2c6a732ccaf1cc946768a883e11ada3a8c68f4c5da21e325c64e915107c2330c5ee8d831d72153c5d38cf3064e195c5d98d93160231748104e6182263982887cc97193a2f748a883e11ada35c42eb8dc7198632f4887919d1ac232f464b8c9d22a20f846b68bdd1986360c1c385471aa62e8c8198bb3168e1bd47ed8d1f2129443e504903720923c6c5a3910f197a325c64e915107c2330c5ee8d83037225845808d9317463202887cd1f0d2e27bc75c87251b5a443c5b78bb3215532060a08bb29bcf35846f34c3f9ac230fa8bacd6122e937366b090fca32735848c94def9ac237ba83dcd6120f546366b0918c9b9735846e550a19ac2428262fcd6118bd388e711919c9f4735847d14fd39fa646726b8cd611ae13c8e6b08f229bfb35846fe4f519ac23d425cacd6117293c7e6b08f1e9603354c8ce4d459ac235127a5cd611e9536d66b08db49a9b35846a65033a2a20f8434b814117a12eee6b08db3159a29c41ed8aeb22a20f846b68cdf1e9e2eec3e9898d0116179c7cc8e671a9a43f48ba8f1b1fb62ab48ce8a6b168e32748a883e119862f746c18e6b1b2605048ca8d53070e40cc6198f9aa32b31a48528077119a3b626d9cacd14e2355c28f8db31c0e46540458e4f1fe946568ce8d61174e327465a8bdd159a29c41ed8aeb22a20f846b68cc31b06355c24487d3198e180c0c68a2f114e1df466f8bdb1fa611fc679900f0e2e1d2c8ca8b0105f225446e65195a32a113476784c71a3e35346489186a32b35848a883e11ada35c42eb8dc71ab63f647c18d2114123d5460991951ff92c066b0915107c235b46a68b011902347a7b3cd551ecd36ce1ed8aeb0c161f4c0458e4f1fe933ce5d3901aa317346c6aa8d429f0f2b347c38d56a15b31ac07d90ac95571bd48554a85898e) (ReplayFast.packedGroup 6 0x3d0c311901f1ec93e0e70585e71f32415c88a8f83141229347468e0b0bce3e0c5048d07149a3e6482b9115196230e45a38c95175a2adc45c8cf11fe2422417c90310e4a001c6b2912ca11345441f08d6d1ae2175c6e38d5b1fb2282452690891eaa3f54690818f218130e653e8f649d1b3adc53e8f649a0f2adc82b8c1d15d6313c5358e55149a44540c68d07081612147b24d079f323e4c55b8d071d193e0e70585e715d6415c7c18a6b16163c6c5a3915107c235b461c8d1f0a8e45a46f88c131f353e0e5858f1b168e32545d68aeb20ae2adc566915107c235b46b885d71b8e356c6ab851f1872347c4f38f8322a20f846b6905715d6409470585e71f322adc6b885d71b8e356c5818acd1aae2bfc6f08b0b1e3645441f08d6d1ae2175c6e38d5b22ba2d1c64a8cb5175a424c82b8fd9222a334431184531eca364c75b8cf10e7232c470e8d3c96073d8c58188b91e713e0e6728bbb188a3e0c6fc4d078b263fda6f8d15107c235b46b885d71b8e356c7ec8d3ca2d32d1c64a8bad1f0740c47c180069c17382c7438aeb156e2b348a883e11ada35c42eb8dc71aae147c8b48afb02260f6c6f887d30202381c66b8041198e06345d68c9d20fa35e47ed90491c6e346c6778db51a42347c2ef844d098e341a8b4cbdd159a355c6de8e0b1d0e2bac55b915107c235b46618d830a3e45a466b80410d6e381c56589ff1602040464f8cc7031a3b1c64a8ed51a3e2c2c6f78d21047611345bc9044987330e476a50999eda36e662180411ffd409688a8acd22a20f846b68d710bae371c6ad8fd91e3228248ae8de3156e355c533818d204a16746dc8aeb213136e63a28e8c987345441f08acd1aae147c61c8ca1193a364c67284531ec541f68a883e11ada325476a8d1f1b462c2c6f78dc91a420b4c11d844d16f241f477e4ed5992a2eb4263919d1d713b1e5d6915107c235b46b885d71b8e35e47ed90491c6e346c6778db51a423c6c68f85df089a3724263812511b63b1c6dc8ed4a15b0b4c856516995d62adc4ff87d2a0af2adc5ee8acd1986360c6ab898d20ae2bac5ed9169131a2b346ab8bdb156e27fc8cf51699fa62eb48b48cd713fe1f4a8b4c4d517ba2b346ab8bdb212626347058e8720ae2adc6618d8322d233c445c8b3f1d6e12146eb8ff11fa6310c86e82f91b5e45441f08da31b92211466a50dda2a20f846b68d710bae371c6e590dd1a3e2b5c393516989aa2f745668d5717b626347058e8720ae45441f08d6d1ae2175c6e38d5b1986360c58e8d4316ae355468d8db51e36347c6e49169131a382c8a883e11ada2b346a18d551a3636d468f8d710bae371c6ad8b571aae2f6c7438f1b1b92415c0b686971e6145a6826916921ce3f4c2f184c71a423cc48b38a08975b2b346ab82c3048a3782818c2f919862f7475c8c9f21553cc66618bdd222242aa82bcacd22a20f846b68d710bae371c6ad8a7d203e16a450384d5156e313c6ab91150a3e381c82b8aed188e453c8498ff9117229c479c8a7b1e6a3cc46728c1d14d640c45778c53175a3e4461a86910b26304c0f08e831cb5375e8a883e11ada35c42eb8c971916375a6acd15107c235b417c84c71ab2347c6e54aed959a355c28f8e0720ae433284acd791eed382e5668d570efa279c5ed8aa29beb0bdc77d4ea793ce05847534fcb93ce3f2c7534fcd93ce2bac0b08acd1aae147c52d8025017e29c46728c530de6389c47e87511f963d8c3ea8e929fa30eec28f8acd1aae296c5388ce515de151c7e88fcd1f9629ac6fa854707763f3c7e58e910a3e2b346ab8a5b14e2339458283bb15ba34c26fac4ff1bea174c7484b158de62c5252dca5b20b61df447e8fcf1b85296e3be860b07760bd46e1808b0bce3f1472f8a5b141229ac2a38f9a94b71df46e1808b1f8a393c88a8c550cb6408c2f3898d0666330c5ee8d830cc23f4c3058aeb15f60eec8a883e11ada35c42eb8dc71ab645745858f1b14b641247058f67189e311c56290951be23e7424d8a6d1ef139de8a883e11ada35c4704918294b70eec5608c4b1ffd315657d83bb19862f746c18aeb215226340458c551f8a2c0482d8ba314b542a655d90a894b7330c5ee8d830cc23f4c0128491199e2bec1dd8cc122a20f846b68d710bae2aec6d98c4b188e310452d8fdb1e5a346c69a8dcd1b6a3e1c73b8f1a98ab2bb462a4f67a2a20f846b68dcd1ecd39de64483e11b2638ec7308c69008a060c4e08ed29ab333048a883e11ada35c45f990551c6e35647044e61994a227480d4db397ba2b345388c9b22a20f846b68d710bae371c6618d831aae147c57583db1b6639845dd8e070c161f4c32d898d0116179c7e28b631fa639dc7c28bdd159a29c428f8d571776381c73b8cc31b062d8c7e98aeb1cc236cc58d8bdd159a29c428f8d571776381c6618d8316c63f4c57583db0c161f4c0458fc51cc236cc8a883e11ada3b6c53a82f5160e389c7608b01199e30e462b8ba31b2622745ac8dcd0f3e3e1c47d912696b335547ed8e3719c2344c6778da916b13b6e5668a710a3e355c5dd8e0716c62bac1ed860b0fa6196c8a883e11ada35c42eb8dc71ab6445480f8f7913460bd476d4b1b9e3636d45858d4d1a963b7c7c38c8516ee4634005879f223d3e1682d8a5b1af23f6c71b8d1b1b9a33bc6da8f871e36347c2488c5514a2364c5808d21174e)) (q (ReplayFast.packedGroup 6 0x320439c90371bf23c6c8858d9296df2bec55d8db3186e2dba7aeccc1157636cc61b8e0b22a20f846b68f671b9a28248cc8c811fb531268ce8d1e9c833bc457d8abb1b6630dc64e8e0b22a20f846b690311d72131c68f8f2d190240da6e8c0070a9e3744720879f163130f661b8cdf22a20f846b68bdd198630f46248f5d1a3e36d481b8b0b1a9a352c82a879f0d720be48558ba317a2060c23f914897a329ac6148c3722a20f847698c6917a23d827aecc9d19be45441f08d6d1ae2298c2638eb90e4a001c6b28b6f1c123e0c82a4b6f800e37442a7879f1cfa39065b78e409c3338645ee8acd15fa330c6c18db91fa6382c5658b011eba01047058cc317ba360c6dc8fd3159a355c57e8e1915962c047ae851f0de6381c64f8cdf22a20f846b68ba52256347c2638aab0c922ecc6d48dcaa257330c5ee8d8315962c045d28c6f13fe36e47e98abb15d6382c5858d4d1bde2df487d8e4f01161224663818d1a422dec0d5912a9b9732447b34f5d8a3e2b346ab86f31c0e337c8198ef11eba32f464f915107c235b45d28b871766003c2638dca9ebb147c5668d570de6381c7788cdf1eba3d7c8a883e11ada35c42eb8dc71ab62e1c83b8c19182a282481b8df92092347c17c89ef14c1372e68f903694c323ec6ea4ed59de245441f08d6d1ae2175c6e38a6b141240dc8248ed51a3d2e1e83a8da29de345441f08d6d1de141d6263873920e9368e64f8da3170d386628f8bdd159a355c57e86f31c0e2c1466f8cc31b0636e47e98f5b1eb23d7c55d8aeb1c1644543be89e71c3206e45304e19960227fc70c808b1c9e3f046e58abb13fe38640458e4f13ce1df46dc8aeb226614d468751339f8230dc28f8bdd159a355c7038cc31b063f4c7ad8f591ebe45441f08d6d1ae2175c6e38acb1602327c5d291692266445427f8d910ba63a426e5cead206645a45d28e8b09fe36442e98e90a33702cc74f4e8b993e45441f08d6d1ae2175c6e39133997a151c504913320922d1c5d9516995da45441f08d6d1ae2175c6e38d5b1fb23c6488a8a6d14d63d945048de322d206cc175882307623a2a6dccacd1b7214941d08afc9b73180c55d8aeb15da2b346ab91150a3e36e434889c519ca2bf47b2915b07b6268c32985e71f9e466c7a382cd1b96279c6d9914314b6382c30d91991ded372e55d86031b722b343488afd222a2bb44e28f6507b62bac8ad86531f9e268c7a382cd0a3e355c6728dcb01fe3ad456a911515da27147b280ff0c062b343488afd15d6456c32d808d0bce45441f08d6d1ae2175c6e38d5b1fb23c6461486b51d120bac6f187d51f352b5656a8b629b972aec301911515da36e44e28f6515d62b343488afd22b6179c7c983db011a372c5769115224a40426e5c6531f9e268c7a38cdb059a147c6ab8ce509863344705915107c235b46b885d71b8e356c7ec8dcb1e36347c6c98ca515c63d9c69e8c8f11ca3b746d98a990a3e2b346ab8db90d22339457e860315d6456c261915107c2364c7058f6701163f143c88e251e9e36c2712d05b1c0d2a6675a89a71c0e3d3c6d84dcb9b961f5488a8aed138a3d943018aeb159a1a4457e915b0bce3e4c55d808d161640dc6f78a991c163534647868f0a3e355c6728cd11c4a3d846908c2916822dec5b180411b31343e4f38abb2001450e07f89911d693b765668d570a3e335c35b8e0718ba3b72571d15107c235b46b885d71b8e356c7ec8ae31a423d548ba868f22852b8e8a883e11ada35c46618ae31c12343c82a4ae396f6177c6358b410186405c51e8b0c95331d847394db995da44546dc8a7d1ec936e63018aeb159a36e457e915b1f9e0b3432d8f6907b62aec4d186531e8e2b8c54c4db99b72180c5758abb1ec627fc0808fcf059a196c7b485e718662bb48a883e11ada35c42eb8dc71ab63f6478c91151eea437c53585471f35437e6f183b115313dd63018aeb15763d8c4ff81011f9e0b3474c808b1f86196c7ba8f69159a437c7ae8c5b181e314c6198c2b15da2a645718ae51e0a33345438a8d1ae936e6576911514fa3d92778caab168e347c7ed8db51a3535d66ba8ef09e0b3a6474b847d15263c147784a99a0ae3a5c54c8a970691415e5448a8b06913ab629a8e489b472e948528fdd1b2619246d14e999d322a3475650e996f639f25deceb9177a3b72705cacd1aae2adc70590e920ae0c147e789ff233d415e5668d571c1643a482b8aed222a2cfc53e8f649c17330c5ee8d831fa62b346ab8bdb1c1532867ae8f5f22a20f845668d570a3e328464e8d9319ca003c60c90769eef45441f08d6d1ae2175c6e38d79089a3dda7c1c9c1225945a68a883e11ada35c42eb8dc7209245a46f85133a06e3c6c8a883e11ada35c42eb8dc71ab6333c17c87391bf2364c60a913295db45441f08d6d1ae2175c6e38d5b203d2bce2268b4117f53c3e7ae8f5f1ba614845798f0e9c17415c55b8acd22a20f846b68d710bae371c6ad8d57222a147c5758e0b0bce3f3c7cc8aed156e3db48a883e11ada35c42eb8dc71f0636e47c18e0b0bce3e648498aeb20ae2adc6278cbb22a20f846b68d710bae371c60e8a6b1a0e39547468ab71eda310c02090b51fe13a368248d791fb63a3471b8d3519e233bc5f98c8b1ab234843b08b7e9d1b293488a905714fa3d926dcca091b724122576ce0715da453c45c8afd18a6) (ReplayFast.packedGroup 6 0x324455d8cc901163f045728e909993332438b9057174a2dc45518f77228933267c3915107c235b46b885d71b8e461c82b8b711a421e7c677911f19912e1e28f8bdd159a355c6b08e071986360c5808aeb1c323d8c2298ca1192236e47e98f8722a20f846b68b8715563bc468f912aa0eb32447c3915107c241d47788da29547002c6d68c9f19222df45a38b771a5e2ce28a2d15107c23b7c6da90292289343e29a8d0e9b67386455d8aeb13fe1f4a6b0ce1915d6418c6618bdd1b0636e47e98ca11f0e2df470c8abb15d6382c8a883e1159a355c28f85e71f3235846618bdd1b0636e47e98ca11f0e2aec7058acd22a20f846b68d710bae371c6ab851f19a236cc668865b1ed22aec5768acd22a20f846b68d710bae371c6ad8fd91e32355c88a8aff08a6188c6f08f6515463dac0458fc519862f746c18db91fa632847c38e191576382c8a883e1186e3134620879f1ee6333c71390b716ee447c0058bb91b26092405f8e3aa16f45441f08d6d1ae2175c6e38d791dbe38dc6da90b717e53dae7b58c1d1542378c1d882eb13fe285a7b5ce1915462b346ab8aff1bc2314c6288cd101163f1432d8ca11b723b0477186791ed6333c576808b19862f746c18fd31f0e45441f08d6d1ae2175c57a8c3515a2306c68d8d351b6a24ac6428f1b1c76080c3cf8dc11fc9306e60d8cc317ba360c7e98fdb16ee2ed26d9cce515fa36cc62a8c2b186e31346258c410f3e39746688f8715d645441f08cc317ba360c5bb911f00161c5c5dc8b89203639846518d9316020aa48104e5da09235e47ed8e371a3634d45f98db50d72347c72e880d1aca135c47d8ece9ac33b5c6728db3185630dc6148c411ac21e7c5bb911f00161c5c5dc8b891cc2364c7878a39001e2c045048cd29ac32b348a883e11ada35c42eb8dc7185631346258f630f3e41246bc8fdb15fa38dc68d8c5517e636d468f816d101a35847ed914f21fa323c7ca4cd399462ce276bcc531ec52e266618bdd174642aa7b9cca119862f746c18db91fa61e7c7c3915107c235b46b885d71b8e3dcc8248d791fb638dc69a8bf312561ae46338b889ee7196c7b98cc317ba360c6dc8fd319423e1c55d8e0b22a20f845bb911f0016340c47a8ed71d9e334c46d8203198e27fc5dc8e3b1b920c6c8cd4bb98bce196c6618f1b177246345854aa38116393c7194ca19c3236e455d8aeb1c1645441f08d6d159a355c28f8dcd1942381c35b8aa31dd6147c5668d571942381c35b8e0b22a20f846b68d711c12386455d8aeb1b7a30dc6438db31a9633946298f631f6a196c0458fc51ed536f67058d4d22a20f846b68aa31a3e147c5ee8acd1aae328470386b71ece3c6c6b88e091c32330c6c18db91fa62aec5758dbd1a2613dc6268c4120aa352c35c880d031e3f846d6883d14a136f66d98ce518a63d8c7da865b01163f148a883e118a63d8c66884531b2631ac68984f717ba330c8558979194e3dac8b78d4b1b5a36f2775cfdb189636cc6728c531ec6114c7da808b1c9e3f0c7e28ffd1d823b8c33c8eea9f6b2aec57581e10ae529466338ed09b7b063c7f04aa38a3e2f745668d571942381c35b8e0b22a20f846b68dcd1a9a3c6c8ba8e191986360c6dc8fd315762bac3be8a5b154636f457e865b0116179c6298ad114a2393c7b18d2121f6114c2268fdb1b262de464c8c6b1f6932867058d4d1e363d9c504915107c235b46b88e0917ba2b346e68e191986360c6dc8fd31aae2eb46508fcd1c1635348a883e11ada38f46248e3d17ba2b3453883db1986360c6dc8fd3175a382c8a883e11ada353470c8abb15d61f4c0458e4f1eba467468f4fcd9bc23f34705915107c235b46a68e19177a382c62e87251b5a3d9c8a883e11ada45d46e68abb0efa2a8c32d808b0bce29447278d2121f640cc7ed8b471f492ef68ce8d1e9f9b3f346618bdd1b0636e47e98e1915762bac70584c715562ef464b903320aa01047fe89ff16953f3668f877d13ce2a8c0458e4f21f640cc7ed8b471d763ae445f8ccf1c76058428f8acd1aae3f347038fcb0f0625a44f38aeb22a20f846b68d710bae371c6ad91151d4e20e402f83351ee23e3c7ad8573215e34c45538ac515760ccc56d86d31e7a364480f903322a20f846b68d710bae371c6ad8fd91e3244542a389611412303c8ae90491ece3c546f18b471e9e1c5471a8d531bf1407e27f862308a6407c7998c0f1e262a4c78a4c5d9a9a45441f08d6d1893279c6244e3d97762f745668a7107b6382c7b38a091a9a3c6c6508cc31b0636e47e98bad1c322aec575915107c235b46b587d30116393c7ae8d1f098e2aac75c4d6b975a45441f08d6d19ae279c6b58eb897772aec7058c37206601045dd4e1999862f746c18db91fa6382c8a883e11ada2b346ab851f19be386457d860b1c0e327471e8cd70082279c819910f1a9a347c2638c5d1d7138f628f8bdd159a355c70c860b1c0e2c3c57d8cdf1986360c6dc8fd315762bac71e8cc10efa12240458e4f1f823d745b7903123323cb271ece1915f62aec6d9851f17ba2b346ab860b1c0e337c6618d831b723f4c705915107c235b461e8e411ba231246a6510f9c1640cc64e915107c235b46e88eb9098e41d468f8e6b206d3cb657d8abb1e5a443c71e50318efa330455d8db3186e3274705915107c235b46b885d71b8e356c5a390311d72)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc5358c1d222a053c8538bf49c732b1c57589330fa229ac60e8db9222a34ac36e8745140e019471c90231cd62b348ac4e6b9f1e39ac7df8fc3059a39542b98c2d184a1adc4f38f610faa3c12723cba7168a101c7234aab992217b473e4dfb9b0634c44438bdc99eb2b2c5ec4c4d989a024407f8eb09bc3460c6ef8ede9c332ccc7644bc396a22d4c5e14cad8ae2350a7dccac31f7143be60c8a6521dd43c68788d20a1a305b45a28c6722fe42043e690d11959317678d8d4ca0a72b1c57590529aa327045a29004a07328245a8903916a635426b5cbab175e33a46724d579fa6388c5c68d829e7f0c9c6794ceb975233aa87acdb9110e43d279bcd1f1b693fe656689df189e2bac5628e711ff23cdc0f6902d1e7d29c65668a70a1672b3485950eda1da355a5edcbdb1aad38a65668e28a20344046ab50e5959a439288ecacd223933ae5668cea9b8b37146ab4ce599ca355a6c3cacd1b0d3cf65668f3c9ba32b3479f4ddb959a376a590cb211aad381e7038d5697ab2b345ea4e41993a2e9c23f900c9d6b311c5618ff89d57194c75588311d693b8e2088ee29d7f208c1d88ebea2f32b6c6984b2b841a2dfa781cdb90ea6282471b8ce119de3c0c5f94f2198da2ddc7904b938bbe2dec5864d9d97ae36745c94d57959a355a81aca6b206a417c5958d93070e43841f05035959a40d27b6cf6d157a40fa5fdc30d17f534a64c2900296472c8c6948def22f13a164998e849dc301dc7704ffd8d1e39f27f8cff11ff1465e64b81411d713fc65458ff0a33b395c5fc4a639da204d47694b679fda2d9c73e509b941234bc6a48b791e07367c69050d7880e33ca874c0c321d143c655f893321e1350671b8cef1a81463e53387d1231d398e6368b7b16fa410470887271a16245c80c8f20a2d71d846338b4116f639f40058a331c422ff48b58df499e336e44ef8cf0984736dc6d2909f1b8633a26efcdb902a62ad481f4c4185ea0de435680391882377c6118ec095f32b2c5ec8b8d159a2be2898cd6d07c22b2c5ec913119462e8c28182b1201e398c3cf8b4521ad44c68988d6d17d60f82731c5031ada0f845658bd91746406c3b9874b194611fc8068cdd15a2398c8a8888715662ddc78186b715d63f7484d83c517be1b4c45e8488a26335b41f08acb17b22e345668e6322a2221c5ff911d15d21bcc89a86b703c215cc58a8ab317be21143e68b452261398e6b683e122a220d41248d8d15962f645668b8d17fe2f5489b8d6d07c2333c5c68db7213e398a692cc47004e3492705cacb17b1398e565915106f243845668aff17fe36945ea905b19d1406e651847f203529265248e3719de2ab2594cac10b32221c0a98b28a0fb38dc2268a829777091416190e197b22e345668bff17d643846c34ed58dea2b2c5ec4fb9987607d47dc4f5b9b5a34bc62f4aef982629ac2a38f6096232bbc5884db9959a355c28f8aeb1b7226347ad8a711daa2f745668f5b14e20f6c6dc898d15762bac8a883e11ada330c6c18c9d177641f473187d30c061df466f8fd31c16347c53184c7233a3ae2705ccc317ba360c5668f5b14e22bac6dc898d20fa398c3018fd307b62aec3e98cdf0efa06346638bbb029e382c6a691971ffa390276ace070d6e42a283ecf5b177632745ee8acd14e236e45038abb1c16330c6c18cd70082279c83e8cdf0a4a0e5c7e98ed51ba235ac6da8b0b1a9a37bc76f8b771a5e36b40059187223e34846588e94a0fb279c0208cd71eb62eec64e8bdd159a29c41ed8db9131a2aec5758cc31b063a1c080919f198e06347e98dd11ad636d483e8ede9ba32eb47ad8e0b1ba231727adcdb9131a2aec5ee8acd1986360c6ab851f19ca3d6c37986b71c313d6e7038f5b159a355c6f08db9140e053c55d8e0b175a33d46fd915107c235b467a8d1f1556131c5d68bdd1b72053c55d8e0b198640c45558cc317ba010481990ab193e35ac883854ea06340c45ee8aab1986153c88390aaa06342ac64f8eb9186e3ab48194dfb9b6a35346488dfb001628cc5fe903100823ff43cf905505f244b2818cc91175a3bc48184dfb9b6a346c6aa903714d637bc6fd918719c234840c68d2a9eb73f4c30189ff1c6133d66dc898d15762bac3be89e713fe12228cbcdb5161635346f790551a422dec8c38cf5232d328664f90aa9c3336e44c68abb15d627fc3e950319b6a40c26dccaeb17ba2b346618d831aae147c6dc8fd31c3232847ad8cd70082279c35b8e0720ea3e1c887507599ca384c5ee8cc320ea42aa7adce1915762bac5668f5b15fa0f6c3e9808b1c9e43ec5b7851f17ba2b346ab8f5b19ca2bf46b08e071986360c6dc8fd319423e1c720503196163b7c5bb8d2f1b5a002c3cf911e9c27114c7094e419ba239025b7ce1915d62aec5ee8acd1eb62bf41ed87d301163f04727851f1aae33946b08e071986360c6dc8fd319423e1c6608b6f206243ec7964f5b9942147c5ee8acd1aae35847038c911986360c6dc8fd31f0e38647ad8f591ebe2aec57591151b6630ac62d8b0918b22c044ff87d30116393c7e08ead20ea1df48b48ba51d1613fc6c885d31d2136ce70c8aeb1ec636cc3ea90209b672bac70c8f631b66445457686231eca114c5ee8cc31b062c040f08b870faa330c5ee8d831b723f4c28f8acd1aae3584703808b1c9e343c8b489ff0bce3e4c32d8f691942) (ReplayFast.packedGroup 6 0x29c46728c5322f21adc57585e71e8a07842b9502d94d630745758db9222a40b47ce5071a0e23fac8a883e11ada35c42eb8dc71b7238d479b5071a2a20f846b68d710bae371c6dc8e351a812f0e8a883e11ada35c42eb8dc71ab63f6478c8bc29e6f2b14563915107c235b46b88db920f638248c1507b9c6e33bc690902322a20f846b68db91986460c83d8f369fd7147c5388ce51fd645441f08d6d1ae2175c6e38db917dd3fae62991791fd62b0454d8c5115d636e488a88f920e2053a8bcc51f22f1408e28f902317b6381c8bcc60b0de645e25edd15107c235b46b885d71b8e36e471a8bdb192233748118a5b0efa279c575915107c235b46b885d71b8e356c7ec8f191b722bb488a8a491bc63074535854716222b1c7e04b119c6e33bc6a08bdb19862f746c1902314b63f4c5888d2120fa2d0c5bd830d1f92461a7e0cfc100ca404c6968ac91e693f067e08fc31f8e3a8c7488c1918261fec7774bdba0462f6c8a883e11ada36e46e68d4894b7147c29283a122f329c46725023a0462b0428f917914b6381c57d8db915662c448a883e11ada35c42eb8dc719fe435c71a8d40a1af2d1c64e906b21ae1c9a67fcdb922a20f846b68d710bae371c5f75179a0462b048bc877d13ce45441f08d6d1ae2175c6e3851f14e2339467f8c372066381c6298e77191e32348248d79141238dc7e88bf311fa3b8a73bd1791b7239da67fd17922a20f846b68db919fe408c560915107c235b46b885d71b8e36e45f78b112046376c0058e210a3e29c46728bdd158e2acc4f38aeb22a20f846b68d710bae371c6dc8cc31b062a0c5b98ba5122e2c040dc8c591d1e3d0c3488fd31c6a3e6a541cc6d16fa408c0058ac7156645441f08d6d1ae2175c6e38db91c6a458471b8b43150533fe6e68d489f3738dc6a0907d19de2c9c6904ddb958e45441f08d6d1ae2175c6e38db91c6a38dc8748a82a0471df44f38aeb22a20f846b68d710bae371c6dc91150ae6196c4c690231bb62f7457589e70efa15cc7cd898d22f22c448a883e11ada35c42eb8dc71986360c28f8afb14b6381c8198cff15de33345048fd320923d9c7208b77168e3d6a67fc51f14b6381c5ee8aeb13ce1df42b98f9b1b722bec8a883e11ada35c42eb8dc71986360c67f851f14b6381c57589e70efa15cc7358c910cb6179c588915107c235b46b885d71b8e2bb45d38b47209235e45048e370a8e2a046778bf31a4239948b54ba78a3e296c7038aeb13ce1df42b98e6b19222bec5d38fcf059a445432d8b1115da438c28f8a5b1c0e2f7457589e70efa15cc7358c9115f632746dc8ba7222a196c8118fcf131a2c446618d8315da32c4892903d0a8e3e646178ac920423ccc580865315160ccc7a38cdb1d761c942a78f3f1fb940f664e915107c235b46b885d71b8e356c7ec8f1915da40f472350e3a1c629f47bc4cff9fa633fc5a38bee9bb7376c6288f99141238d46a04f9b81163f0472791151b72196c811898d0efa279c575915107c235b46b885d71b8e356c7ec8f1915da2a6c7cd8de31ffe30948008e5514ba19747484ccd9f9e0b3432d8aed222a264453e8ccd1d563cca871cc9d0ca63aac74b8ccf19a2438a7cccaeb183a29ac72a517997ba1df44f38aeb22a20f846b68d710bae371c6618d831b72147c65d8c4f158a15cc32d898d0bce3f3c8bc8f99205e3cf457589e70efa2b142b985e71f32022c7e2865b1ede36e452d8c47219a376c7f88cb918a611247604f3d9c0e2d1c79e8f99222a36e48118ac5189e2bac5768c2715d629b43118f9d18623d8a613cf331fe230ac61390709e7b339479e8af71f0e45441f08d6d1ae2175c6e38d5b15de228c79c4f879cd633fc7e95071a0e23d8a588cbdd0efa279c5758cc31b062bb488a851f19be2c447e98bad1c0e296c5388ce51f0e2b146238573131a179c7e78ed71f32188c7f88f329f0f45441f08cc317ba360c5888fd31f0e35b46e68db91a912c4666f877d13ce2bac8a883e11ada147c5888afb14b6326c5d38e071e9e39ac857857320a62a7c5528ab3158a40bc8ba8f6718da2d1c690906b1686402a588ccdf0efa279c575915107c235b46b885d71b8e356c7ec8f191b722bb488a851f14e23394628869116223d3c56689e715d62b04857898d01163d8c7278c2b1fe92b365668ab30ae638d46a4865b0bce3f3c5248dcd20463e641668de316be29a2566cb110d2231445ee877d15d645441f08d6d1ae236e46618d83222a2b3432d898d0bce3f3c8118e131ec63e641668c2b186231645808aad15da44545f38b5f1ef12ab65d28e0915d645441f090971a363b7c6aa8d41155a3e3453580771caa364c5628c5c959b1df44f38aeb22a20f846b68d711b7215cc5628e09230539ae8a883e11ada36e457691150cb6179c7cc8e6b138a3de45668db9158a0ad457b4acd9b9a3522735d15107c235b46dc8e6b158a37346a44e6b9f9e0b342f38f990efa45441f08d6d1ae2175c6e38d5b1cd644546dc865b20462634575915107c235b460e8a6b1caa313c6e68d489cd728247b38b5f16ad45e65608f9b141242647b34f9b8116393c2f38a6b0a8e2e046148f9aa05f1df44f38aeb22a20f846b68d710bae371c6dc911520923f6c5048dcd183a29ac56285730cb640bc4c64b118efa279c28f8e070cc22c443a8898d22f2389a853cdb90aea)) (q (ReplayFast.packedGroup 6 0x2ad66508ab500823ab2639cc7320b13bee5918def19363484820876116862c9c77d85e5122e2cbc64c8c67202e400c0c1916118ea39a270dcb231bde326c69090410ec22d0c5bd8c8f1c36319c8b990069c372dec3b08b43093a386c5f68efb167a210438f8ecb17362d6a820cdb520aa36d48368b4f208236d45918def1936348464c8e631bc141066a68cf119c2346c6aa4e6396f62d0c636823b191a398c4248b311df61c7c51e9047218637f264dcd831b6a326c76f8c6d168a32645918c67031a379c6a68b772082406480b804f1e99410664989112081379e6dc8b4f20da379c6da8a6b169a338468d8d54a083060c3938e69166a410264dcdb922a2379c8368ab91b6a29ac68d8d551a86421469c4d83a2a241b46f38db520aa42ec68d8d5497f71d841868c6d16f2324c5fd8e110e3e28f44248f4d174a37f2836cdb52305313e8a88c4f158a41b2639cab72316380263dcc7318f540566b590151b0538066618e0097db1d845f6518b9172462a71cccc31fde3fdc6238df51fa60d2c2be8b209bcf28246f34aff9fa637d65ea8df517aa2bfc71c90ec9beb37145d58d829a4b2d1c6298d2499eb2e3467a5009958a180c80490911bea326c3018ba915f6337c74e86531d2e32c471a8f7a9d3b38d46a14df597522eac6748d8717fd326e5d48bab1936180c57f8df515f62b143018cdf0bda424474e86531d2e03fc5f98e351c6d37d65db8af8993733a46c38bfe9d3b424471a8d42a00b337c4999004976f394c61150099ca62bfc2f68c2315f140167298aeb158e414c56981009b4b3dec6a18e3719de0bdc6908d41141229ac6284f7b9ca6337c7bd8c671a8643842038b4515fe36946748e3719de35048019017200a40247108183098a2edc61b8c9719262be474e8c9b198632845a287611ad20c348c18ab31e023fc459790911c1242045f78b811a89326e690818d1b852ede6a18d41141229ac71b8cef176e1d846288d20976f43845db8c6719362eac6a08cfb17ee320c6378ad11bf93dee6a18d41141229ac71b8cef1c5e314469050e195964382717cd410d1e323c6338b45169e1d848b98b7b200f401c7178f7b18ca37d42f28b2f21053dee38f80131ef62ff467d8fe8a03b36e48a88a6b1a42407469c4ee1994e3b8271ccbaf1b0531466dc8ac7031a34aa694cb4518d634a281bc8771ae529be60c8a6e982f305c8a84ebd993e1bd475e501599d6361a827ce53209d33ae6758ce8a12b2b1c56090949e972d4c5a88f4a95cf4544573871b20293d9e5048d411b8e35e25a3c37922a1394e443915095f725bc8a84bad8c724542703c29522a145e63db915094b711a48a84bdd81ba4542661c9df22a132860a99150a047089c8a84db98ea645468a88db907c235b48118ca119862f748558a5b0a3e45e470384c7175a2bec5a38e529943347c6da9182975b147c8bc8e0714b62eb457d8b47192a330c5ee872519423ae2729cba5193e394a52dcafb20462f74575915107c235b46b885d71b8e356c7ec8f191986360c7e9860314b63d9c81b8f6719862f746c18fd318a238e46894c5195f6408c8a883e11ada31445858bc30d7a347a81bca09206e347c35e89ef207237c45338ac7122a3a543a28f931f1e41c46e883330201314657d902322a20f846b684f70476347c6f78d209ecf330c5ee8d831fa6296c3018aeb0a3e3d9c6288ce514e2376c6618bdd1b063f4c6dc907b14d63d9c301915107c235b47c9902d189e344c6958f4f1b9a35226edc5e706660402628d07b1ece296c628902d20e141ee8a883e11ada35c42eb8dc71b72282471a8d409e9f2bec8a883e11ada35c42eb8dc71b723d3c71a907a9e9f45441f08d6d1ae2175c6e38db91c6a35027b3c51f22f2381c57d8b47192a2acc7b38a731e9e36b40058dda9ecf2b1457d915107c235b46e68f671aaa3cda689d15107c235b46b885d71b8e36e471a8d4295f72f745758cc31b062bec56080411a26302c57d804115822a6c5758db9222a147c5358c1f17ea29c45878041158234745388b0f14d642640208ac11536147c8bc8e0720462bac6dc9115184a30a461e9013131a3f1a68ecd1d1c9e429c04590da97eb33946288bf5205a404c2f38ff5200230a456f8fc6983f147c57d8041183e31446128ce514e23e747cb8d1c9f3b01045608aeb0bce0ccc3e94c1f94d62bec0208ac115362bac6dc911517ea40b42f385730fa607841998adf1ba2307c7244c0b941245441f08d6d1a8235c42eb8dc71b7238d2689cfd30c06296c2b9808b0bce393c6898c251a39344e8a883e11ada35c42eb8dc71b722b048168a091c6a35027e3cfc7145e436a84ccac121312bee8a883e11ada35c42eb8dc71b722fba838c5e715d6180c7188ad30ae545e68a883e11ada35c42eb8dc71b7245e45608bef22f245441f08d6d1ae2175c6e38db920e238d479b507197ba45e45628ac7156641c457d902322a20f846b68cc31b062c2c7b38bc31a3e323435e8d1314e61c9c6058b0117ba330c56790aaa2f341c48bc86b71f3a3d146178c251fd6022c7e282f51d813fae83891790d6e2bac19987d29f3b41c48bc86b715d6179c19987d29e8b36e48a883e11ada35c42eb8dc7205a282471a8d40a0e3147c5388ce520e23d148a883e11ada35c42eb8dc71b7231448168a091c6a35027a2d0710a3e) (ReplayFast.packedGroup 6 0x45b48278c84a2db347c26e869722da3b141938e18998333048278d1e99830bdc6a08c67141213748d0916d19a2101c1938cc1199e296c1f08d931832003c6658dd318ae371252dcaf9226a2faa815ccf517fd44c645e90f4998313743b08ec51c3320f47108d891c324642642cd710bae371c8c18bef1c12310c55e8ad8970337347ed4f3f8fc645de6618fd29edb338471b8d710bae371c5f98f6d1fb637346788bee9edb35c471b8bf31eda38246ef9182a08738dc5f98ce119de35045048d211e06410c8bb9096988f312c62390969bd33cfc6f4515d9cca457461b8c8d170245746488af9190a36dc4f38cc11b8e300c2eb84491ae235b4898905a97032e046bc5131804a19846b9913117ad416e713905b0de64052582ca6b15d630745258cf521b641b46d086d3160a40ac52d82ff1b2145768ae8a4d149636dc4f38aeb0efa3c442a38c53158e34b460b905321de3b9c5878a7b1d222f7480a873310b21fec3798eee98a733d46db8c531fb24574788911d0efa2bac5ff8d87176e279c5be8d2119de3d545a78d8f18ce1a3c8968ffd1fca2acc5b5906d161e40546748c5907421bcc4958bd917ae2be43e68d51193e2fdc641512d98ce2d140058717146641bc80b8bfd17d633443e6912d17ae333c1d08e98a2bb2edc5048c531fb2457478c90671412317c0055067a33a44743be8e65158e413c8338b291962447c78b519d96a62d448ce4c53a09e35ea833ca671d292ede6db8cf513ce1df45db9067186e324457c8c2318a61bcc6fd8ec0a0cf419c005911d21d137ee56d8dfaa0cf282462f4ebf87424052557cdb713ce348c4ff9015184642a482d860b05ea2abc1d28ebf1cbe3cac833511d99ea2ffc3be911d21ca2f5c57c8bc118452ede67a8bff176e43947d98af8976f33d44f3877d176e030c6488b4314a62dec5be8e7d00161c5c710914919222dec73e800b13ce2d0c5298b7d18b22f646379160a2932fac8a485e5164e446459c8c3315ce2f625dbcaf9176e448c62986f3226a2f5c6988cd103560c3456d8e271d82333c61b8ecf1a2a461a62ccc59221131fe5a18c7e9673327c59c4ae184ee323c57c90e522d5399667a8d411c6e2ffc5048cef1e222fcc6478e6515c22be4872918b22d634828c5cd41141234b46a14ae18efa350450483bb1c6e3c445f98cef18461bcc8298e2f1a413a4e1dd866117823a4c80a8ae11276389a7d9ccf517fe44745eb860317822eda54ecb7b153a32445be8e0300162d0c7d94e9f995a063474a4f9b9c6e33bc6908b431f3540fe560903e999730646654ca18bae371c6ad4ccb88a6332a55ccbd7157214941d090151b6d2ae655c8bd713fe467a6ceca65122a3a5257dc7d116e1382e0158e0a9ca72f647c68af8a1e334846788b1c998707b44289014989b42448498c02a047408c6264fb999863ee2877d0ef22a136e66dc90f0a0a7394c82950db9ca6436a755cafb1d553a6657d8e989d6b330c75a4e079e36381c6ce4ff99ff245427f8ccc31fe12d366dc8b4ca19b330c8664ebf9d7e454258ace5316292ca65949150a13736e484d4ead99423ab2620cc4122a13a166dc8e84a153394c8544c239ca6308a849ccc3212538ee71d8f1a9ce736e47395135a26a454259fccc3167d3d2657d8f48968f36d48639150a17b42f48a85137a26e4542881ce07220541968329150a33f394c8cf505b968e416a608ce531821348e7298d229a7334e48a84b8199422e02884d10922a13b9e6dc8ee697d32fa48a85177a2ee4542743ce531d0d308661091509fcf330c7f34f3b9b723cea73fcdb91cfd367e6dc8d9e9c7f36e471f50bba1764542751d15522a138ae78d8e2b22a13fee6dc8ffaa30b36e48c25129994244a2839cca120e5446688c91509e23446c8a8515b9ca6456a842cdb921092aa66dc8aa89d6f330c75b4b719b722dc25e0cbc122a1293e89b9150a07f328481f50c9a19245425d0ca9d1742052c14c8a4e9abf32846af4f2b9e56454282fd05f22a1418683091509b5736ac78d4d939b263c6a733ccc31ccd39c66618e709c6732847194dc99b923c6a68fcd1f1b69418e72990629c2f408c70b4d2b9b7234aa56ccca115b1397e5a38e5e9c63394c7184e49994239226e1ce531b85332e7038cca975b2eb47885001994240027fbccc31fed3fd66508ff49fe732847f94a5b94b613fa713cb471c4d3b065a38ec09ba7381c6e94eb1a0463ac2757cafb1d5d2f765ee8ea2a2f345e474f4fef9ca60402836ce530ae53a566dc8e949d272f747494e9197ba3a42698ce531a61360e72987d29a9b394c2444e81a2f23a0272cd1791cb130268bc8c089a5b36e46964b239986175c7ed8edf164634d25d1cba31dc1379e7298cc307b62aec089885102023fdc6638cb11d9d3b865658bd89ddb40647764d979b2e3b82591d0931c112c3e7298573161e122282ace07185630a46e950979c123b7a8c7cdb9231d3c6e78d8db59b6a425c82a8d211646379c6a6868f1b05379e6da909720aa34840c68de6a0ab2c8c82a8db520d941560618d4ca0db2c8c8368c4505ee4152836ccc320da2adc5918cb123163fba591d06d164637bc6da8c9b1a422d0c82087611c36353477d8e1b1a9a41b46218ab49df73b7c6368b791df61c7c51e8013204e2ff46858e1f031e2cd46a58c7b1876430c8238bfb18e5))) (q (q (ReplayFast.packedGroup 6 0x32fc09287f917be35cc0408c0915b62eb443b8a8f17e639648d0869712b61eac5378d8c98130204667917918122a3c544895b175a3abc05f8bd7098e37d2596c6491ada0f846db8d411baa2cb275ec6490dea3af467181d716663c028a8cdf5058229ba6dacd4114120bf481490c91b19410e5a7915f1c6e33bc6a08a0909ee177c0b6905f1a422fcc8218d8d194e36d48a8898518d6350c6a08a09223645548638d45197a45ba82dcdb719ea335c37a8df51846416c3798dfa96db44d46114b2d965a3b246fa8cd7024a2f7c58a8c229e033c045b68efc96e3329c4bc916ea2bf35045048e3722be2fcc7888d1f16e233847e988fb170235c46778b4f168a43bc64c8d4109ee11345bc8af3187e28f2877cd211e0643ba670cb811a82282471b915f17e63c4468f84f718262dc46db8d710bae33bc5a78ce101fe32645a28e451a82282457d90ee9c8b348426e8e4518ee31e461b8c871a960f846678a15021238ec6c987f9054626147648d8922dd352e75885431a9634d47048cf11a9143be5f48e092305457e5b88b811c6e33bc6a0915f170235044888c9316e236dc1f08e3719de28246b48d2121de2e046a08911192645fa877cd1f21de2cac6c9515f9fa62d3c670915f1a422bec3e88d491b9a2b0c8c78a950fc63fda5b8cb811c6e35045b88e111a82282459a8d41141235c471b8cef21762e046a08b7111f632ac2268b7916863e6c51e8c99187d42ee69090bb17d238248c14b359e22347a708cbf3192624448bf8d1f1c6e33bc6b4918b1a4135a66a08911192631b4226830d16f22d0c6b48e110e3e28f40098b35204e2ff463d90c317f530fe5bc84f718da430c61f4e3f957627fc86d4afb9a822824535893315f6350a5b8cb711c7d41863e88ac320c2463c80a8a9506963fda5b8cb81169e33846a08a0914d635c42eb8e3719de2dc45c08b4f168a32646708d710bae38dc6a08a0922be2fcc6098f111a3e39146438c951bea408c2a18d351a9635246428e0896e334843e8893316e235246e68be920c22fcc6338fb9202a333c1a58eaa9c8b13745bc823b18da39145998b311fc61c9c1bb8d3f2032430c22c8f4d174a1b048828dfc9c8b13745bc823b18da391478e8a3d03ae411c42490c31729457e5bc823b168a324c633915f05ee2cd45988c069c7f2e0471f8dcd157e31946a08a091c6e33bc6908a6518a23382632cce11a8238dc6328bf316822de46a0823b17ae0f845048f111a3e137468b8b3316620b4c6e48d371a9232646368e3719de350480c8f4d157644c43608aff19ae32546cd909a9a6f1c9c6928d369a2f13745a08b791932345c7228df5208e385c7114d258056416270bc38720c92afe53f8d429c7f2e0471f8b811ae2175c71b8cef1a822afc5c08e3719de350470b8d25199631946904e17999e385a55fcabf169e33846338fb918ca348271fcb4f1c6e33bc6a08e3f199e38e46678e171996349271ccd2118ca385a71fcce11c6e33bc6a08abf122231946908ccb15862f5c1f08d491c7e3cec45c8d1f1b9238e488890589f7335044888c931f7234d435c818f1da220f46d68fe119ae330c8294abf9c6e35045048c1d14962fcc8478c45190a29ac7fc4c859c6e2fcc5a78cf119c1332e2428d429a4b333c6a08a0917ae0f846928d93001e332c71b8cef1a8631946908ac321de347c80a8697093638e2632cc67193224446368b7916820bdc632904720b1423e71b8bf31146423a70bce3717e631146a08a091826385c8474b81969e2e02692cfd317ae333c472814102fa347c6fa8e3b1a4a0eec05f9015032e389a5c0cb811c6e33bc6428d21157e35045048a651eda33846b88e3f1a3e34e46af8ce11c6e33bc6428d21157e34e4095918f1eda35045048e3f1a3e05b48428b8114ca32bc6b88fe7169a30ac61b8c29188e331c0f0917f2096381c41e8d8917c9357e7048edf1abe3fec6958d4b1962331c6448e2b21a22ae41f04d399a82338471b8cef190a34845048abf210a299469c8d710bae371c5f74b819c6e33bc6428d21157e33845c08f6d1c6e33bc6708c851a422afc66b8d41203a3f6c6b885d71b9a3ee469a8c8902da39cc71b8cef190a34847b68ce11a821bd454290591b721f447ed8dcd15861f8c554918e9ce745fc7398fd31fea37d25c0ce3f1a3d40766a08a091c6e33bc80e4abf95862afc5c04ff5988e38dc6778d211fea121475a8e71004e4052739ce3719de32146908ce11b721f447ed8dcd158638e454a918e95532a547fb504ba09638dc6778c851a4235045048a6519c232c4554504b99c238dc6778c851a4235045048a651eda05b48bf904b0d2e37d47398fd29feb38247fa8ede96eb31bc5d28b74990b32147b682f71a821d845a08c67198231d464b9191209e32128c8cd1f09ba46848c883e11b6e2be45278abb15fe22f487a8cd721a1293e5278dab22da28f4837901717d6334489a519185ee1d845a0919109ba0bdc3b08b4118ce406480b90c50f9a121c1938ab315fe372409282d322da1c7c0098d051efe36547848f0719c62e645e58b9ca32328f48c88b0d22da2cbc5598dc921022bfa527caeb149e4054305906295ff22f487a8e87069a440457f516d8dce0b4c7804aaf9c6e33bc5578af898cb2d0464c8c6518fe245c8b09002998332147b68cc11eda0bdc6a0876118ce) (ReplayFast.packedGroup 6 0x440c74c8c911d8a2aac7018bf3206a3c6a74cc4c30c06440485e8e991b8a04248378bf29e23347c7888e2f17e53f4e58c8fd2a02f075c6818a3d16862dec5be87cd202e31dc63e90e921863d4a7e9cfd31c4641946fa4b19963241627a9c50308263d4a751cb2d1c6e3a8c5f98e2f1c6e33bc6908ac71a8228245328cad031a3a52751ccad1c6e33bc6a08a091d4636745eb844d18253a8e6908a651d462b1c5178e949b3b38dc6778d41141236746908b2d0186304a6cecac70dd63672656ce3719de32b46908d41141229ac6288d42995b38dc6568bf31a822cb467a8bff15c2323c6588fb322d532b66588e3719de32b46908c139a8228246098a6b1e5635045048387207e2f6465e8b2d16f639946db8cf517fe2d0c51787d5174a2db47298df51922439464f8e7d00161c5c7108fdd164e43842f28cf2a1c332445f590e11daa335c68f8d450bae371c7b390491af22ba455990951c062d0c0058e21164e1b9c1868bdf17ae0e846084ae9983a33d45f58ae921c242346378b9714d636845358e3719de3a7c54e8d209d7f149475f4b2d965a38dc7808bf31a8228246428f111a8a460c6a08a09190a29ac71b8f0117e63074525908f188a3fe28c1ce092305321671b8f0117e62cb4642918b1a8a382476f9123197a457c6b683e11b6e308c6fa8e371e022fcc6778d4114123b846cf915b1a813b7e6ef8edea2b72de45d28f8c9847457c6b683e12246348c5178c229b3f34846cf8d42a2473c046a08a091c6e2fcc6098a6b1e55462e7808d41141238dc7888bf29e03457c6b683e11e022f5c71b8cef165a462c6a285d71b8e36dc8918df522b641848af8d6d07c23c045eb8db70c06448c6fa908d165a462c6a28cd714363ae2830d0610c062bac6b683e1211a2e9464f8db719ea2ffc6a082f71a02465c6bb8cdf00ee36342618c692166402480a8333233d465e17b86031ada0f848468ba5193e350468080071aee465c1938d8d201e31a45f550619a42350c8308e09230534065a187611a7e34048b1916d17be1b4c5f780411582436a8add15f1ada0f846db8f0117ae38c63018abb13fe38c4575860322b531a61d090bca247457c6b683e1211a3c045eb8cf51a822824891910317d636346348cd7214931a68af8d41141235b41f08f0117ae440c6c68c691b6e33d4891901505ea24ec5358e3719de397c7138ccf0dde35cc4f48ed322be35b41f08f0117ae1bbc6b98d411412440c6c68c69211a33d48918beb19462e8c6db909f1912324c5918e330cae01dc6ae811f1b4a3602591d15f1ada0f847808bd71b6e33d4891901512762cb48c58d450bae371c5918bee9da73b4c8af8d41141235b41f08f0117ae440c6c68c6919ea448c5f5908d030633f476c4ed39da6298c6588d211e563a146a18a971e9142966348ca30cae42948ca829f119a05f46cb4ed99946195c03b8ed89e032cb48c58d451c6e33bc7808d2122be35b41f08db7158e35a4575818d20a638fc587901503da38248c14d69a2be35b41f08cf517fe36dc71b8cef1e0234846b48c971dc135a666f8e291bea1adc8294f01a2be35b41f08db719ea2ffc6a08761089a3c047148df50d6e35a445e8b4303c22f7c89a916d17d641bc51e4f01a2be35b41f08db715962f642268d410ec2325c1868d69117a2f7c1698f01147a38842e08db7174a078480d8beb21c244d446d8b651be935a6596918b1a8a35a475cceb9158a2b0484b4eb995d62cb48c58d4522be35b41f08db721b641b45878adf202a07b470490011dbd325e66b86b71bea325c64f82f91d721c940038d651f05462e8af8d6d07c236dc71b8cef1a8228242a3918b1a421d84749915f1c6e33bc8c58d211a82282460c8d410ec22d0c64b91649833363460c8c209d2737d47498bd720fa35b41f08db71a8228242a38df51d262f5c1dd8cf517fe361c557877d1b86308c6749137162a2c146c68bdf156642b2749c4291d25459617b9164965b457c6b683e1165a3b826a8c7cd1aa138c67189014965b457c5968ab91ada0f842268bd71a82177c6588db7141238dc26e8d4316c22d7417b8bf318262dc46c6800f2206130c0848df520aa375475886cd206d2dc66db8b71214a1bd46fa86030122416a55ccd4322be35b41f08b2d157219245d28cb11c6e33bc6908f3b1b6e33d46a08a0916c22d748218d3b1a8228248648b4716e2363269dcbf31a7627046fa8bd7200a448c8818beb1b62363255cce3719de34846a08ab91a8629fc4e08f029e7714645ef8ac71e76350a596d15f1ada0f8471b8cef1a862cb426e8d210a3223ec5ef8bd709622b1c8c74ec598ce325c34b8ec4965b2cb48af8d6d07c236dc6358d4120be2822635cd8d18d6335c37a8df51a463a02635c97918d635046b683e11a8632fc5a78e3719de36244bc8d410bbe36d46714d899a423c0c55c816d01f6338c6c48b709d032bac8549014997f35b465f81250ff22f7c6b980b311d2020474085b322f12cb68af8d6d07c236dc67a8bff1a82282471b8ba50c92410c6da8b2d145e07848d08b450c922e946b683e11b6e33d45ff8e3719de35045048ea31a423af48a88d8d18d626146538d291efa3e9c7d7916d173d46865f991a11a7636346fa8a6f2206333c5eb8ec9166e4202596c6491a8635b41f08db719ea2ffc6a08a091c6e2cb4667905b19c6)) (q (ReplayFast.packedGroup 6 0x3482878cad117d243c2568cad1225234ba568cb5316a22b446b88a791576347c6b885d7209e371c71a4a7994f22ebc5898f1f1f4638245d08c99168a2ddc5ba8f2117363c8a55dcabb1ae2175c6e38e3495772aec6b885d715a22b2c6e38d551a822ddc6369153174a2c047a8872722ae348c69a4c6d99322d146368b771ae2175c5658cdf171a430c580872722ae348c69a4cdf99be418a5d2cc99168a31b45bb8ba5005643e439390191e992aee55d8d710bae371c71a4abb957635c42eb8dc71aaa350464c8c8d16ee2b445a28aeb1756337c5ea88b51f1a37348354aeb993231b45bb8aeb1d0e27fc6c18d4d19ae43e43938d3f1dda11646714bab993231b45d590c3116a1c9c8354cdf9932337c6468b77231a42ac0058f8d223e44043cf8d5699d7009c0cb8ceb1b0d31067a88a3c9a471adc6918c412029418e575906297772b145dd4d579aae2b3c82c4d6b90a235aa6e6cd3f1e4535ae0f68d6a9adb35c42eb8dc71c692ac66b68ab09aab35b46e68d549e733ce472b4d719ada35c26a0cd791a8135366a68dc89a3f35b468f4d359a6a355271ace351a812ebe6b68d411ae2175c6e38d7897572eac5d790ec9a7b35b46b885d71a7a371c6ad4d2f9ada35046b885d71a5d454e6c38baf22a633a2671c4f7024a14646714eed8d823bb2697cdc71c693e366368ba514363e346978eed0e4d3ce679c8d6d9ada35361f08d411a9a2be467a8db721523ecc78b8aeb1a9a2be435b8c4b1582392456f8d829f67353457c86f30c1640526a6cd4d1f662f5c7188db69a9b35047d98bd719ea3c5c0208ac11a9a3afc6db4fb39a823ecc67a8cef1a3635e46e390910bae43946488d451daa2ecc7704d1b9a3601045608ad9200230a456f8a6b15d638dc7954d1b9aaa3ecc68d8cef1b9e33bc5258c9121ca3b545d98ee0949735142eb8a09149629346e38d5b1fb23c646f18b7d1a8229345258dc71ab63f6478c8de320e638d25becd3d15962df26e7ce092122373c6a28d5b149629347ec8f192056378c7148acb1daa2f645d98705186e2b047f94b7d97b22e943828b7d156601048004b7d99222df459c8df296872d0c1868b269f67350467a8cef1f66335c76a8d450bae371c6dd8d789f6735047d98cbb19ea4274677906d17b2467c5eb9135008235e478b8dc70bae35145d98c8b189a330c6db51359a8241b465d8cf5213a467c5eb8bd915d63ecc89a8d4119de310c72483591d5a38d46e38c030bae322c5d98d44a26b3c5c4ff8d83198636da836cacf1dc133d66aa8d1b19de33d48368d451c1244d46aa8cf51a3633bc8368d451c1236dc6618cd7201a2c5c57c5135959644d2836d06d16c22be47058cf50d6e44d456e8a2f20c941b66a0906d19ea424471a4b619f662d847058c9517663b82836cb611c163ecc8368c9517663b82836caf91b6e42a657586b72152348c80a4c418c1631025b0ccf516c242445eb8cf520da44d45678ee096c335045eb8e351c6236da836ccf5201a35043018aeb15f2440435b906d15ba2aec8488e3499eb33d43938b61201a39f48838ee09cfb35045bb8c8d19ea39f45eb8cef1a8a175c6e38e351c6236da73ed0e51b5a002c3cf8e7c99eb2d848068c8d16ee43945be8c6d19ea41ac5c58a7314ee42846bd91871fda2ce47704fed9fda37cc5d48f251f52318c5d98ee09e4b1c947928bc91d76327c7704d7b9b6e2f5c7188d7aa30f2df45a1918722c2002a850d0a10e2e2d9a53bcba51dc135ee6a08b61201a32345bb8a7320d633bc71a8d7b1b8e29dc7ec85d71e32351435e919d14ce31445ab4ba9975232747a588130a9e3fa44f58ebaa01b286c7704b6196c22b3c7704b6195f232345bb8c6d17b22e948728b7d168a45840058e7d0f3e2d845eb900d17822faa806cca3201944d66a09135233e2f5c5758bd91f6633bc5d28ad315f2327c64a8f29176636dc68f8d451b1a175c85e8dc717d6405471a8de91c8211fc19988511cce1d2c7ee8de71fde30ac6148cbd199e07846e94bb3993e2e9432484c717652b4e35b810d162e36da794cc9517b244d48cf8bd71f663ca28cfcaeb0c061f8c8cf8ad320d92eee3f1919ea17b07b485e51359a822aec56290911c693ece6aa8d411a3633bc7d990e5226a2eec5ec8ab3158a2b1c84e8e091b9e424450d8c95174a35145268d5b220e19247ec87271f1a3c645874bbb9f66337c5dd915c961f29cc35e919ca1cb3ecc872902aa26b2b3c7704a799a36355279cca4d1ae2175a526ca771b8e356a53bca77149a3ce2525ca4b1b8e356a525ca4b14f145765eb8d4d15a6467a7d9cd4115f21adc66f8db71f66457457c4fb3962e3ecc8488e34962f2bac56290cd15ba360c0f08b17226a40528aeccdf15d6418a6a6caeb0c0641b2677cd4119de35348ae909113ce2bac3be909d161e41b40f690151b6d3536770877d1a9a2be41dd8cef22ba424456ecaeb158a04348364d4d99de371c2eb8d7122ba325450d909113ce2bac3be8ac51a9a41b456e8cdf0fc62f5c7948d8d12c23a42677cd41209e38d269ecfd91a7929e653c8f389c6f28bc6a64d559aaa35066a08a091c6e33bc5968d211a8629946284b2d965a030c5968ea307c235b46a08a091c6e3c446a18b431a822cb45be8b7b1c6e3a8c1f08a090bbe2e4c51e801303ae411c8148bfd1a06364c00790171fa6) (ReplayFast.packedGroup 4 0x6218d7115b235c455e8ad0988735c46218ad09ae32b446b88f4b147a35b45d78c5f168a32846788d3d18ce2d4c5bc82f7105231fc8014b5396a62b446b88d6d19422fe45a88a67031a2d326b8cd710bae38d46e38d409c6b2b446b885d71b8e38d46ad823b16f22d148498ad104762de45a2810d1ad63cfc0f68851061a11348608b43164241fc6205093a1263a1c69a8d4d190e063c16986e719ed31064248c409ab728246b885d71b8e356c71a90f115a229ac6b885d71b8e38d455b8d5b192624446df8ad119d63cfc5ea82f916fd36fe8498d35031e36fc58e8ad11ae2175c8498d35031e24446499153156e22e47f890cd107a060c5ea8dad23263f8258ecb1d1a4233ec41e8dad1fc2335c8294cfb95a21ae46338a0919f63b4465891851d6a347c34b8bd494d728246b885d71b8e356c71a90f115a228245358c1d1ae2175c6e38e35156e356c6498911189e355c5688f3f021a07b44288b7f05f22c826abd0931a6a36fc6ab8b3f17762c744658d2109f63fda6dfcc67138236fc6a84ca19ae232845ab4b5196a22ac479c85d7217e3c626a8cc671aa13cfe79f8ad09fe32b4445c8ab718ce35c42eb8ff1187634d467d8cb11e7e3ada7f8cad11fe238048bb4b3f95a2355c3f18b3ea1e32b446b885d7217e43c47aa904d1cfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040042000000000020480040020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040042000000000020480040020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact eq.mpr (j5.mpr trivial)
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [8,34,58,66,77,90,103,106,113,157,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b45,b51,b53,b56,b78,b81,b87,b93,b102,b120,b121]) rfl
