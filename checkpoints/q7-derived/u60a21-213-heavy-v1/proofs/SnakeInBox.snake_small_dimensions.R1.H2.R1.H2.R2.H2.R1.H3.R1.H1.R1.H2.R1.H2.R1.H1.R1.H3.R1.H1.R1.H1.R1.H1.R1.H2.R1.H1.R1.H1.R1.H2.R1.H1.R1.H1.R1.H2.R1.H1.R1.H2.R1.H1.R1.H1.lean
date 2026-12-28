import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 127004935774343)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 31339772813353) (leaf 95115071037483)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4506095) (leaf 827006209981051255601953849414)) (leaf 653)) (.fork (leaf 4325697) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 140204444672215)) (leaf 69823350956063)) (.fork (leaf 48051224604) (leaf 42414448713))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 47055545)) (leaf 31339772813337)) (.fork (leaf 4342047) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 26)) (leaf 464718308107)) (.fork (leaf 53205321) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4292893) (leaf 35736342732825)) (leaf 452368769771)) (.fork (leaf 655) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4292989)) (leaf 58384685)) (.fork (leaf 4407767) (leaf 57826173))) (.fork (.fork (.fork (leaf 4292987) (leaf 87421711769627)) (leaf 4268551)) (.fork (leaf 1129071441495703231432567619656) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 762606125262424593148619816980)) (leaf 4505993)) (.fork (leaf 4489697) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4424189) (leaf 1049843277800703140339202981928)) (leaf 42336097181701)) (.fork (leaf 1228113899115946189564484649072) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4374835)) (leaf 4530727)) (.fork (leaf 117111747322053) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4538779) (leaf 34637770743847)) (leaf 463241732871)) (.fork (leaf 66527500755017) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 52642485)) (leaf 57731273482279)) (.fork (leaf 1124119076801860423673539772486) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4588005) (leaf 4555261)) (leaf 871577492225609516479488393296)) (.fork (leaf 4497955) (leaf 387130991293)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 461630923525)) (leaf 138004616012003)) (.fork (leaf 25840603750407) (leaf 58384765))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 33538661785629)) (leaf 4243739)) (.fork (leaf 940910596906454227163330347068) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC false 2 5 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 132506789388489)) (leaf 99517413531813)) (.fork (leaf 703197093815532109814848192524) (leaf 4309291))) (.fork (.fork (.fork (leaf 4227425) (leaf 4522395)) (leaf 103915996995637)) (.fork (leaf 413172409089) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53286355050)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 43756789853) (leaf 54843921)) (leaf 4358451)) (.fork (leaf 871577492225609516479488393248) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 65427989127267)) (leaf 1247920940039705215139034103928)) (.fork (leaf 673482905652448238364382035976) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4366867)) (leaf 4424093)) (.fork (leaf 1223161534422098876556561989742) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53328528744465)) (leaf 629)) (.fork (leaf 136905775308983) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 931005867666333557036501762104)) (leaf 435857973953)) (.fork (leaf 4424161) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 466060649233)) (leaf 57645927)) (.fork (leaf 4276503) (leaf 53002939))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 125908377215173)) (leaf 1054795642494563965795006758954)) (.fork (leaf 931005867408065628105368862776) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4538849)) (leaf 46843117578)) (.fork (leaf 48010959) (leaf 55990941))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 66528305913909)) (leaf 732911280207620468745741565960)) (.fork (leaf 121509793341517) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1163730740281207899548793618518)) (leaf 4522397)) (.fork (leaf 57662313) (leaf 4358465))) (.fork (.fork (.fork (leaf 57285435) (leaf 48748329)) (leaf 846815668756404478836625424406)) (.fork (leaf 4473315) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 70927023808609)) (leaf 58383297)) (.fork (leaf 57613155) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 390218375877)) (leaf 141304358985919)) (.fork (leaf 139103053652125) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC false 6 4 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC false 10 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 70927023743041)) (leaf 54303183)) (.fork (.fork (leaf 67626206978075) (leaf 4555257)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 52271319)) (leaf 400957104865)) (.fork (leaf 123709085556881) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4489645)) (leaf 4538785)) (.fork (leaf 137997233119323) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 29139004465157)) (leaf 48568083)) (.fork (leaf 4432411) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 119311441764563)) (leaf 54876693)) (.fork (leaf 123709622509781) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4227393) (leaf 141304358904033)) (leaf 18144022437905)) (.fork (leaf 473577759523) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 454113813233)) (leaf 4358525)) (.fork (leaf 69823216672815) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4538769) (leaf 1188490447982663666200514658400)) (leaf 4506085)) (.fork (leaf 56531679) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC false 9 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 708149458509379421723259224078)) (leaf 66528440279095)) (.fork (leaf 58384665) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 455724622579) (leaf 138005018534011)) (leaf 4391251)) (.fork (leaf 4260169) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 87421577420827)) (leaf 955748349207967563039883952259)) (.fork (leaf 53332689936415) (leaf 478410187567))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 135805726941411)) (leaf 792339655980340863884071403552)) (.fork (leaf 635) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440477)) (leaf 53332690001951)) (.fork (leaf 55528894341157) (leaf 4473289))) (.fork (.fork (.fork (leaf 435992208065) (leaf 140202699514015)) (leaf 4456865)) (.fork (leaf 4555177) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 53331750395921)) (leaf 1188499817268446144018875940960)) (.fork (leaf 128106594902153) (leaf 470624609051))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 103916265447477)) (leaf 54335955)) (.fork (leaf 55401045) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 441898509007)) (leaf 457066963705)) (.fork (leaf 56548065) (leaf 4571563))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 990414902064898750246649167888)) (leaf 4571547)) (.fork (leaf 437334549187) (leaf 48191205)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 970595771292620742025836265480)) (leaf 639)) (.fork (leaf 95115071037453) (leaf 133))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 836910939368709853920291733522)) (leaf 69826438291503)) (.fork (leaf 4391247) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 134702859460661)) (leaf 4227413)) (.fork (leaf 44535388905489) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4489723) (leaf 443777786579)) (leaf 70926889394241)) (.fork (leaf 46734143692805) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 51550335)) (leaf 822024830477183337389646970892)) (.fork (leaf 4211071) (leaf 451160662759))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 85218258296859)) (leaf 39033669476355)) (.fork (leaf 1044890913106887354177939357734) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC false 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(monoC false 25 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 990405230067978467210733617168)) (leaf 4497955)) (.fork (leaf 42334217707533) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 470893077275) (leaf 23641312026627)) (leaf 4325755)) (.fork (leaf 85214097530891) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 4325753)) (leaf 4276521)) (.fork (leaf 4374789) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 51129505521691)) (leaf 58384669)) (.fork (leaf 4243763) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 45099130993)) (leaf 70926620958785)) (.fork (leaf 34636696870935) (leaf 58384695))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4588033)) (leaf 57731273269289)) (.fork (leaf 4276533) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4571575)) (leaf 55958169)) (.fork (leaf 4456905) (leaf 4456929))) (.fork (.fork (.fork (leaf 4440533) (leaf 49259331630)) (leaf 43488321625)) (.fork (leaf 122606352326811) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 48934106603545)) (leaf 124801482793059)) (.fork (.fork (leaf 53565813) (leaf 50042823)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 467537224469) (leaf 577)) (leaf 53942691)) (.fork (leaf 448207512287) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 57990033)) (leaf 443509318355)) (.fork (leaf 990414902064898750246514917392) (leaf 53401953))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 120406926254107)) (leaf 970605442699177659059233914888)) (.fork (leaf 37934560485379) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 841863304062557166928214507588)) (leaf 47648522262)) (.fork (leaf 21441483431939) (leaf 4342113))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 88521357615247)) (leaf 4358453)) (.fork (leaf 53959077) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 43435608825863)) (leaf 4522491)) (.fork (leaf 4325729) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4260113)) (leaf 51541311568)) (.fork (leaf 132507057627309) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 78624276406403)) (leaf 29140078370853)) (.fork (leaf 732911281978543932467369525284) (leaf 452771472107))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 72018481422339)) (leaf 55056939)) (.fork (leaf 76425118900227) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4243741)) (leaf 53332555767885)) (.fork (leaf 14844279480323) (leaf 405521064685))) (.fork (.fork (.fork (leaf 48453926946) (leaf 70927023824991)) (leaf 125909315919971)) (.fork (leaf 455456154355) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 391829185223)) (leaf 55253571)) (.fork (leaf 647) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 643)) (leaf 69823350956087)) (.fork (leaf 58384761) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 985462537371051437238592258062)) (leaf 673482905652376172523805573128)) (.fork (leaf 31339638497305) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 53975463)) (leaf 56351433)) (.fork (leaf 56631493189671) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC false 5 10 4 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 43891023967)) (leaf 50796579)) (.fork (leaf 130307497500845) (leaf 58384727))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 46734412161093)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 66524279136309)) (leaf 693292364427837485998026178568)) (.fork (leaf 4276565) (leaf 56498907))) (.fork (.fork (.fork (leaf 53926305) (leaf 132506252353737)) (leaf 4227357)) (.fork (leaf 35738356211759) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4588003)) (leaf 98)) (.fork (leaf 444985893593) (leaf 55777923))) (.fork (.fork (.fork (leaf 58384681) (leaf 141302345474265)) (leaf 53332287332425)) (.fork (leaf 56908557) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 21442020302851)) (leaf 436126442177)) (.fork (leaf 4235779) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 53332287348761)) (leaf 121510062301261)) (.fork (leaf 732911281978543928618877485064) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 881482221023039860632889884708)) (leaf 99509627953173)) (.fork (leaf 4473317) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 53598585) (leaf 134705544192197)) (leaf 139105067163771)) (.fork (leaf 747768376060085868192602570766) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4227369)) (leaf 4588001)) (.fork (leaf 4571549) (leaf 44025258081))) (.fork (.fork (.fork (leaf 122) (leaf 57432909)) (leaf 4301323)) (.fork (leaf 1228113899115955198964373258352) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136904835670185)) (leaf 4309253)) (.fork (leaf 575) (leaf 4374825))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 57629541)) (leaf 4473301)) (.fork (leaf 101716973494325) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 15971647750865510403)) (leaf 85214231765019)) (.fork (leaf 4432411) (leaf 4342033))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 56924943)) (leaf 15976151900248694787)) (.fork (leaf 35736342732817) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 85214097530899)) (leaf 49305453)) (.fork (leaf 4325683) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 47437449)) (leaf 134705544077493)) (.fork (leaf 1158785629363652716749034520660) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4522453)) (leaf 4555181)) (.fork (leaf 1247920940039705221736103870584) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4571543) (leaf 4374849)) (leaf 470758843163)) (.fork (leaf 48933703852101) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 688339999733990172990103502854)) (leaf 132505178546321)) (.fork (leaf 812149115309177476872504115208) (leaf 4522493))) (.fork (.fork (.fork (leaf 54696447) (leaf 86322064891931)) (leaf 112707257376845)) (.fork (leaf 101716972740661) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 767577834835439091427274276902)) (leaf 51944013910)) (.fork (leaf 443643552467) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 40132468775) (leaf 54499815)) (leaf 24740957888517)) (.fork (leaf 80814775779332) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC false 3 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 51132727140421)) (leaf 138005018599603)) (.fork (leaf 4292909) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 68727732084829)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1188499817268455153417153937504) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 127008827564131)) (leaf 120407194820635)) (.fork (leaf 53008689) (leaf 4407751))) (.fork (.fork (.fork (leaf 450892194535) (leaf 437468783299)) (leaf 4571535)) (.fork (leaf 123710025162959) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4243717)) (leaf 52822711)) (.fork (leaf 827006209980988204657079271438) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4440525)) (leaf 74225826193411)) (.fork (leaf 4243835) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53332287348821)) (leaf 114912858317001)) (.fork (leaf 69827109511271) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 109410601984131)) (leaf 476799378221)) (.fork (leaf 4522421) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 57809787)) (leaf 645)) (.fork (leaf 7194383321030331514884) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4522401) (leaf 4358443)) (leaf 30238650343447)) (.fork (leaf 68727597867061) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 97318390276241)) (leaf 140202833862815)) (.fork (leaf 70926889607261) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4571523) (leaf 58384705)) (leaf 139104127393965)) (.fork (leaf 1059748007188411278803332268172) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4374837)) (leaf 70926889607285)) (.fork (leaf 4391295) (leaf 4424141))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 58039191)) (leaf 132506789159081)) (.fork (leaf 55073325) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 16084304263614980227)) (leaf 123709622509769)) (.fork (leaf 127007083520135) (leaf 4522489))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 871577492225609516479219892256)) (leaf 119311441764553)) (.fork (leaf 138004481663099) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4473337)) (leaf 4587977)) (.fork (leaf 623) (leaf 4456919))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 121510330736797)) (leaf 4555235)) (.fork (leaf 132506789388457) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440571)) (leaf 4391289)) (.fork (leaf 141304358969569) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4309321)) (leaf 4407803)) (.fork (leaf 80823433846787) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 443375084243)) (leaf 4260193)) (.fork (leaf 464852542219) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 54352341) (leaf 18144022454287)) (leaf 455590388467)) (.fork (leaf 91818818592899) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 85221748859011)) (leaf 101717107974313)) (.fork (leaf 464449839883) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 55614063) (leaf 4407779)) (leaf 440690401997)) (.fork (leaf 35737416605737) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 478275953455)) (leaf 139100905971885)) (.fork (.fork (leaf 140202833862871) (leaf 140204577906811)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4489629) (leaf 139104664461493)) (leaf 111610833232003)) (.fork (leaf 129207986053219) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4489633)) (leaf 87420906365063)) (.fork (leaf 127008828317795) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140203907735783)) (leaf 123710025162911)) (.fork (leaf 121506572230797) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 4407723)) (leaf 46732801122309)) (.fork (leaf 53330676293661) (leaf 460288582399))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 112707257475149)) (leaf 599)) (.fork (leaf 112711552868493) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 4342039)) (leaf 130304007577645)) (.fork (leaf 56187573) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 49796268086) (leaf 56515293)) (leaf 4325655)) (.fork (leaf 4391241) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4473305)) (leaf 53778831)) (.fork (leaf 54663675) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4538837) (leaf 58384737)) (leaf 990414901474535384244131266576)) (.fork (leaf 4292913) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 107212249784323)) (leaf 123705863954577)) (.fork (leaf 50601672770) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1158785629363652716749034913876)) (leaf 14844816416771)) (.fork (leaf 52883652708) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 35736342749209)) (leaf 44535388905541)) (.fork (leaf 457201197817) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 55450203) (leaf 693292363247137775041065943048)) (leaf 671)) (.fork (leaf 4424105) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 673482905652448238364382052364)) (leaf 461765157637)) (.fork (leaf 641) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4587999)) (leaf 812149115899509319876720771140)) (.fork (leaf 4210967) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55974555)) (leaf 58186665)) (.fork (leaf 1129066605497276867736515969096) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 673) (leaf 56875785)) (leaf 99513654485013)) (.fork (leaf 52212482138) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 55630449)) (leaf 69827243532351)) (.fork (leaf 44) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 737863646672391243276268879882)) (leaf 136903762026697)) (.fork (leaf 665) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 50064736314)) (leaf 58384717)) (.fork (leaf 70927023349823) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4358521) (leaf 46173003905)) (leaf 4227333)) (.fork (leaf 88521223397517) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 105014032031887)) (leaf 110512261111943)) (.fork (leaf 58022805) (leaf 4243813))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 7129)) (leaf 35736342700049)) (.fork (leaf 54532587) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 47830836387863)) (leaf 68725718556749)) (.fork (leaf 51407077454) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 65427854876743)) (leaf 841863303177095435342177665044)) (.fork (leaf 58399683) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 447939044063)) (leaf 4260161)) (.fork (leaf 112707257344069) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 58384741) (leaf 1228113899115955198962762645616)) (leaf 132505178595473)) (.fork (leaf 68727329169461) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 419347178255)) (leaf 57088803)) (.fork (leaf 68725718556701) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 4325659) (leaf 138005287166179)) (leaf 34637770743823)) (.fork (leaf 4506001) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4342041)) (leaf 66526426882133)) (.fork (leaf 132503030833297) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4424097) (leaf 112705378295877)) (leaf 4325657)) (.fork (leaf 434515632827) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 417736368909)) (leaf 4407759)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4473257)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 34636696870927)) (leaf 53332689952847)) (.fork (leaf 4588027) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 1257824460501553204927940493436)) (leaf 58006419)) (.fork (leaf 4243795) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 47380054034)) (leaf 4456945)) (.fork (leaf 85214231748619) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4358523)) (leaf 4210987)) (.fork (leaf 4210971) (leaf 4243715))) (.fork (.fork (.fork (leaf 4563499) (leaf 4473303)) (leaf 112713566560333)) (.fork (leaf 583) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42334217674757)) (leaf 121510330736837)) (.fork (leaf 113809185431687) (leaf 4587979))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4407695)) (leaf 55433817)) (.fork (leaf 4309265) (leaf 46977351692))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4506059)) (leaf 827006209981051255601953816590)) (.fork (leaf 1252872095844639916863203786938) (leaf 5021748))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 97318389293101)) (leaf 4456953)) (.fork (leaf 138004481728715) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 14844950634499)) (leaf 4325661)) (.fork (leaf 139103322218653) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 633)) (leaf 4522465)) (.fork (leaf 35737953558581) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 57072417)) (leaf 139103322218701)) (.fork (leaf 4587981) (leaf 56711925))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53762445)) (leaf 473980461859)) (.fork (leaf 140204713140347) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 58219437)) (leaf 445254361817)) (.fork (leaf 123709890896077) (leaf 4276531))) (.fork (.fork (.fork (leaf 44964896879) (leaf 138003542139035)) (leaf 4506063)) (.fork (leaf 24740152582149) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1030033819615609698665949691936)) (leaf 668530540958600925356459376646)) (.fork (leaf 4374801) (leaf 4325717))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 55040553)) (leaf 56892171)) (.fork (leaf 121509793800269) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4489713)) (leaf 35737953542169)) (.fork (leaf 4522451) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4571559)) (leaf 44535523156043)) (.fork (leaf 473846227747) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 40266702889)) (leaf 140204578857083)) (.fork (leaf 58203051) (leaf 53746059))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 123710025113807)) (leaf 85218258313243)) (.fork (leaf 123709085196433) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4292891)) (leaf 752720740753933180650568089616)) (.fork (leaf 693292364427837485998026178580) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 57056031) (leaf 136904835899561)) (leaf 35737416605713)) (.fork (leaf 72019286728707) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 451026428647)) (leaf 52229017165851)) (.fork (leaf 866625127531762202371785605150) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 16079734143533146123) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 72019286745091)) (leaf 114912724066449)) (.fork (leaf 66526426865689) (leaf 442032743119))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1129071441495734758279226654792)) (leaf 72018749874179)) (.fork (leaf 123709622493385) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 35738356146207)) (leaf 56171187)) (.fork (leaf 4440475) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4465183)) (leaf 118209782210711)) (.fork (leaf 138003407855771) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 649)) (leaf 4210959)) (.fork (leaf 120406926319643) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 55531042086981)) (leaf 85221614641283)) (.fork (leaf 66526426767385) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140204578824415)) (leaf 5014110)) (.fork (.fork (leaf 57465681) (leaf 841863304062557166928214392852)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4276485) (leaf 4563499)) (leaf 56628003282983)) (.fork (leaf 4358441) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 76424849481731)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4292907) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 464584073995)) (leaf 53582199)) (.fork (leaf 48934106505241) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 139105067032699)) (leaf 129208120270947)) (.fork (leaf 141304224751841) (leaf 681))) (.fork (.fork (.fork (leaf 46708883464) (leaf 53332287234073)) (leaf 123709890928845)) (.fork (leaf 4211023) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4555237)) (leaf 1158785629363639204299945443412)) (.fork (leaf 45636067449) (leaf 4587993))) (.fork (.fork (.fork (leaf 4506083) (leaf 1105924)) (leaf 56630151028807)) (.fork (leaf 86322065793051) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 52451565)) (leaf 4506061)) (.fork (leaf 4276601) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4342101)) (leaf 95111044505643)) (.fork (leaf 18143888236565) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 61029808201775)) (leaf 136904298930377)) (.fork (leaf 1079557465668652625655670014100) (leaf 4522487))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 52480950366)) (leaf 46440415236)) (.fork (leaf 4391263) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 112705378295821)) (leaf 134702322458677)) (.fork (leaf 4571529) (leaf 4440451))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66524279119897)) (leaf 53331750412365)) (.fork (leaf 130) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 445120127705)) (leaf 4358463)) (.fork (leaf 122609976598687) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 473711993635)) (leaf 673482905652448238364382052360)) (.fork (leaf 51138609226) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 95118293082253)) (leaf 54494462076)) (.fork (leaf 120407060602907) (leaf 172))) (.fork (.fork (.fork (leaf 54139323) (leaf 133606435217507)) (leaf 52231030431771)) (.fork (leaf 631) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140202833862863)) (leaf 43432789811215)) (.fork (leaf 140204578660475) (leaf 4227345))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 137997098901595)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56628003266567) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 55237185)) (leaf 4489643)) (.fork (leaf 4489679) (leaf 43085619283))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 113810124972175)) (leaf 4210991)) (.fork (leaf 48856629288) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 141304224686305)) (leaf 53330676293649)) (.fork (leaf 4489725) (leaf 4424081))) (.fork (.fork (.fork (leaf 4407791) (leaf 70926889590881)) (leaf 57269049)) (.fork (leaf 4227449) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 133605898084451)) (leaf 1168690358493065901385463300184)) (.fork (leaf 453979579121) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4506097) (leaf 117110136348821)) (leaf 95115071070253)) (.fork (leaf 70927023611969) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 123709085556937)) (leaf 448073278175)) (.fork (leaf 57105189) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571561) (leaf 99517815234611)) (leaf 49682331)) (.fork (leaf 57449295) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 56154801)) (leaf 66526426865737)) (.fork (leaf 4530727) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 56367819) (leaf 53332555702301)) (leaf 69827243728959)) (.fork (leaf 593) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 457335431929)) (leaf 136905372803301)) (.fork (leaf 4374813) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 47832447000599)) (leaf 55827081)) (.fork (leaf 114912724033613) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 16084238292916330507)) (leaf 53331750395977)) (.fork (leaf 107211712913411) (leaf 55024167))) (.fork (.fork (.fork (leaf 460020114175) (leaf 112706183602251)) (leaf 1030033819615609697566438064160)) (.fork (leaf 70927023825015) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 50616333)) (leaf 4440573)) (.fork (leaf 1049843277800734667185862017064) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 125909316690019)) (leaf 67626341195803)) (.fork (leaf 136905372803273) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 124807791796355)) (leaf 48934106603603)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 4260137) (leaf 812149115899509319876720754696)) (leaf 4456943)) (.fork (leaf 4210975) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 53221707)) (leaf 454248047345)) (.fork (leaf 1143928535577249675705230868558) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4325685) (leaf 732911281978543932467369508872)) (leaf 110510650499207)) (.fork (leaf 792339658304644129070137081888) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 88521223397525)) (leaf 123705863938193)) (.fork (leaf 4243837) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 42817151055) (leaf 48934106112023)) (leaf 250)) (.fork (leaf 132505178595533) (leaf 44533509529617)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 46574649350)) (leaf 45631544647683)) (.fork (leaf 53330676293663) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4424185) (leaf 112713163448397)) (leaf 54680061)) (.fork (leaf 437603017411) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 66526963769429)) (leaf 35736342749201)) (.fork (leaf 136905641205941) (leaf 47245819920))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 69827109511223)) (leaf 4440493)) (.fork (leaf 55530505150469) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 140204578889967)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588017) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 52631811)) (leaf 4342019)) (.fork (leaf 615) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 39058595863)) (leaf 1183547452611514839355532492894)) (.fork (leaf 792339658304644129070137147440) (leaf 4538835))) (.fork (.fork (.fork (leaf 4506029) (leaf 1247920940039705221737177874552)) (leaf 48588161060)) (.fork (leaf 396393145045) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 67626072694811)) (leaf 114912455172233)) (.fork (leaf 411561599739) (leaf 54483429))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 141304224768237)) (leaf 87421577486363)) (.fork (leaf 4424149) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 139103322218709)) (leaf 124808194449539)) (.fork (leaf 4276505) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4268551)) (leaf 56138415)) (.fork (leaf 935920755438411884356153589818) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332287299657)) (leaf 4342043)) (.fork (leaf 53823291506) (leaf 4456873))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 657)) (leaf 4260225)) (.fork (leaf 4227373) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(incC false 8 17 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 1049828770395719859609753681960)) (leaf 1015176725534081272640691126410)) (.fork (leaf 92918464454791) (leaf 51370089))) (.fork (.fork (.fork (leaf 51910827) (leaf 53025075)) (leaf 4571537)) (.fork (leaf 136901614297269) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4358445)) (leaf 4407719)) (.fork (leaf 35737416622125) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 132507057823917)) (leaf 4309293)) (.fork (leaf 51129237069845) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 49125207)) (leaf 45501833335)) (.fork (leaf 99515801968661) (leaf 52346716252))) (.fork (.fork (.fork (leaf 4587983) (leaf 4506057)) (leaf 25839664226311)) (.fork (leaf 6425) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 30239724216359)) (leaf 53332287299617)) (.fork (leaf 29138736029701) (leaf 4260217))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 4456849)) (leaf 136905641074869)) (.fork (leaf 68726792233005) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC false 24 11 (by decide))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc5d98b5d16a22f9c189844105be0d542b58271027205c45f54bf385a60e6c16f4beb8c6e2faa5f8cb510bae2fb25f7c2650e8e2cf45a0887097db1e4c5f5caa707452f9e5d789d315862b0412d81830d522eda5f4cbd514ae29545278be914aa293c5ef8281160e2c2c5f3860a97d3262c5848b0f0502182c35d80b297cf2f6c35d824117cb25ac5f1c58713592f8646783f297bf2f541a280b30e921aec2c3860b135a2c441208bda97bb2414301828497b724fc5ed8a0d141e22bc258808708d92f6e5d5886101f61e2c04388af142612c25e1cbaf13a6096c0c186a917752f665e88bd517b214144b58587103202cc5de89ad0482021c5e184b114922c2c1404bc38cb614144b58587016620645e14bd997aa2f4440c8505016629345298bd785022c1c3054bd18cb62f5610287e7048224fc5e98bd5141e284c5e84bd597aa0ab438987e7063209044c5808715c212c25eac0fb08da21845d58a0d115e2b6c56e84b1131618c418c871297a7284450a8bd1938e2eac4578bcf8f1621825e6c2d3073610c25e5c423068a045c39989cd0b5e034c48d80ef10a52f262118b13161a279401a85fd178f182c5248280978b0fcc2584bc38c162ef458889ad096209040434bbf92762efa5e0c62b177f1cc42034bbd977a292452882811612262a5dec60b160e2c3c1408a4b13152eee5c28b8b1773105c55f8740976f105c5c18740976b0b7c5ac8890976725745d8c8eb175f274c1994bad81862424413837f13dd2eae34c85a697531aac2974ba7900e14ba5d2c1870a5d2e8e477852e974317c42974b9f8e7a14ba5cec1f70a5d2e6e01e852e9733267c2974b978cf614ba5cac22b0a5d2e4e29783dd03692e46297892903692e3e297829703692e36297877703692e2e297845b03692e26297884703692e1e297853503692e1629781bb03692e0e297836b03692e06297842d0ee12dfe29780bb0ee12df629789730ee12dee29786610ee12de62ce861696ef085430b4b758de2185a5b9c3c50c2d2dc602d861696df26fc30b4b6d8ee21a4c2974b6b8ee20cac2974b698ee21fcc2974b678ee213842974b6593521dc25b1c9350ee12d863c0877096bf1b543b84b5d8ee220dc22a4b5b8ee206a422a4b598ee2245c22a4b578ee20a0c22a4b558ee21d9c22a4b538ee2111c22a4b518ee2263c22a4b4f8ee219cc22a4b4d8ee20c0c22a4b4b8ee21f3c22a4b498a5e074406f4b478a5e0dec06f4b458a5e006406f4b438a5e27ac06f4b418ee21dec1b34b3f8ee2117c1b34b3d8ee2039c1b34b3b8ee2213c1b34b3985e6185a59bc13b0c2d2cd644e861696670e7430b4b318c2e130c1494b2f8c2e055c1494b2d82de037a595c8d301bd2ca638d80de964f0fe406f4b25928a037a591c63501bd2c861c180de963f1b3406f4b1d86a6037a58dc82f01bd2c6621f80de962f037c4c28840962b037c17d88409627037c25688409623037c4548840961f037c2cf8840961b037c10b88409617037c1e388409613037c02e8840960f037c4e08840960b037c3c183669607037c076836696031ae430b4aff8686185a57ec8170c2d2bee1b3850301bd2be61b3819301bd2bde1b388fd01bd2bd61b385fb01bd2bce07c836695e3074c1b34aef86fa0d9a576c01b06cd2bae4f6836695d31b241b34ae7904a0d9a572c36711460002571c367041e0002570c367077a000256fc36700aa000256ec3670d22000256dc367064a000256cc49303692b5e2bb81b495ab00fc0da4ad3934a06d2568c30f03692b3e49681b4959b0a740da4acb88ba06d2564c1b5140614ba563c1b50db614ba562c35f03692b0e0da82890a5d2b060da89970a5d2afe0da87d70a5d2af61ff8292957702541494ab987ca115255bc07908a92ad6499845495671df422a4ab188c21152557c0e908a92ab64288454955711544568770955311542d28770954f11542028770954b06d409e8840954706d444f8840954306d42c78840953f06d41048840953b27841494a9b8bb60a4a54cc72305252a5e1fe8292952b18ec1494a93857e0a4a548c79b05252a3e14980750c2d2a36149892b0c2d2a2e30e829295130a4c14c8616950f0a4c29b8616950b0a4c0de861695070a4c004861695030a4c500861694ff0a4c293861694fb0a4c06a861694f710941494a798a2e210253bc19f108129d6485884094e718244204a7184f22102537c75d108129b621d884094d703144204a6992fa2102533c3bf108129964dc884094c70c9c4204a6190821ca406f4a5f9082024c06f4a5d9082253406f4a5b8c82210252cc8410f3a037a52bc841021a037a52ac8410ab6037a529c8410716037a528c8410052037a527c84113b2037a526c8410672037a525c841101a037a524c84109ea037a523c841095e0002522c841028a0002521c84111560002520c8410b46000251fc293062a185a51ec165052528ee4658292947317341494a3784720a4a51ac70d052528ce1f582929463000403f8840945f000449c8840945b00043138840945700041528840945323540004a278bb20002512c2450001288e38f800094430e140004a1f803e000250ec001110e0d9a50dc0010ada0d9a50cc1f50001285e00087db06cd285600088bb06cd284e00085bb06cd284600083db06cd283e000807106cd2836000892506cd) (ReplayFast.packedGroup 6 0x3432685c8b31a152ece5d9801c97a309545e84bc3978609f25dacbb50c6d2ede2788bb69acf359c4424d7f92ea279c16f4d2596a22d6c5ae83a311220b7c08289e70e3a25d43744cdf83fa172c232835d0ed21f441e984eb19be3494166870b0b0e15f41518cd7196e2f7a6bec2a31af715f43854d7996f62dfc1864d7786c215d26bac4a1000534be35884a71a5d35ce64d86b315a607a26b8c2df112235be1cd8d489adb2e245c88b93082e0b7c44885ed0dd2122c4f389749ad7204c20c4d6989c61e7a6b3c74110061cea6b2c0c71ac7052c1b44d61991e2c1266fccdf17a1357e1b086689abb122c5dbc4130bda200c5db4d5b84ee1932688cc4b1a2135564988d549a9b0d844a54caf995e0b7c5c28d070b1a353420b4d59859a1aea68fcb911a3e0b7a6abc4e308f535566258bbf102234426a9c7af0df135463588d2e9a9f09dc4bf4d4d8bda10c424586c09a971ba438e4d498862163266eccdd1235351e633888a9a8b0e241604d43859a05346a0c0690bd134fe0a68d3d80d2239a69dc98713852f0e4fa8bb3856e2ed60b88bb504e200ec5d98bc305a534ae05588131a5621da69cc6b10e8934de2118345059a348e69185e89a6b1ac41e48d338bca11ea698ccf50cd12fb65f68831008134be131807a97630e6c5d880a89a5b241c3e04d2b8bca238423d815f0d6234a413182a100f534a64d18bc10cf9349e3b487d09a4b25ac282848511ce348e0348853029a1e1429284489a4311240a680689a3f2e245c98417179b22445d78bcd0b19337e66f82549a3b319c1054b05960a2d045a38b7f037d346e08289129a33246c68bc73301a616bc4e64d158f26146a5dac20702722ed42184d1387ce0a7c5024d1180fa26ec67c87089a1f183c686c9910446342e34f840917a134264e388ae9a0f2d644484d059952121439989cd0b5e034c48d80ef0e1607f42be85cb08ca1e141ae85250ed211243e8814d07a601a40be85e912b20b3401a86bb084625ac09a8587177a233c5e9898b135a090466b82a29a07057c03d88e10832340643b881299ff14540db4cfd939e2ac42d84cfb98fa141c61285b099f31ebc17c4cf7990e14842e3872a99eb0d8444d4cf3894204da66ccaff19b133c662481b099df214c0e18785107533a66748a0d115e11b45ec84850e6627342d780d3123603bc4294ced958e0f82574c52d15d20a3a675c17914d20942674cbab10c203ec5ec84850e6627342d780d3123603bc4294ce7996e262a672c73310a6273407785af1236034a671cadb096133862c387490501337e4e685af01a6246c66ec0ef10a532f665e8a0a99ab0da466a81aa99b7334444d4bc5920e1d325e9ca17178a2f4a5dec3450d0a0ebc2c3896b0e921aec5de4cd98cee06aa66bcadf15c62f6a66ac9070391334e57f8b7908d60c243df4cd186c2282a667c7af12d9333609b84a10b55332e0ec886912f61be42744cc98712102a663c5150a7d331633b87be99870be4660c7af03f132fe3348cbd86c2004a5efcae515c6262c50b8a5117a612c45ef83f3177a233c35d8cbb0d092f965248a4b0c16262c35d8be4997725ac2c34cb997aa141424281a4996f26b41204bd1834a21f40ca8bd097db175c5f64bb591222d645c38b8d176a32ac3a08abf19692ed612d82d307362ed265ac41705be2ebc659c2d3073532c66558740995f096c169839b08620edc2c689751122279c5c38cad891617b420b4cab93a61aa25d7cbaf03052ec65d880a4995320645e84bd581662f52653c09f12a5329632382c699471e8c23f4ca1822621e264fc56303d532761c980309937277c35a4c998682205264bc5010321325647d85f8992709943a34c91883a02c2647c9650cad323617187ba991712640974c898752011a643c9ab0d01321618b87e4990713440b34c81847a1c4263fc3ef010531f607a885a98f7150c0e64c7986ee005263bc34b103d31d6482860298e709d43ab4bbf8a1a2efa638c199177d31be4818bbe98db17fc5df4c6b84de2efa634c753177d319e5df84030c2d31965df809b0c2d318e0f38bbe98c30cfc5df4c5f89fa2efa62ec2a7177d2f065df87871781316e5df8467178131665df80f11781315e5df8859178131565df81cb1781314e5df8375178131465df89e91781313e5df86c3178131365df85111781312e5df87390c2d31265df84110c2d311e49b8bbe988b1a6444c4c438d321612620c69909520d9a61fc6e5178130f61d98bc0987701345e04c3993622f0261bc689178130d618e8bc098672f040198292953b2a745e04c3197821adc1494c2f92ce2f02616c659178130ae1728bc098531ef45e04c2789362f02612c1311781308e44a8bc0984316045e04c1f84022f0260ec3ab1781306e5df86c5178130665df834d1781305e4108bc0982b2f042898bbe98272f040cd8bbe98232f043028bbe981f2f043ac8bbe981b2efc21a8bc098172f0405f8bbe98132f043328bbe980f2f044db8bbe980b2f04134829298072f043a5829294f729ec5e04c01978209fc5df4bff88862f025fec0cd17812fee4c48bc097f319b45e04bf785fe2f025fac7c917812fae34c81dc97972f2c09a4be18f6e0a8a5d9cbb30ad60b7a5efc34515ca2b8c56f8bdf0e92262c2c38a1717a61a145f084b097e72d6c448866b0a362fc45ae858d0862)) (q (ReplayFast.packedGroup 6 0xb4c6d8851b130e270c3968877102602ac0fe88c9106201047098b1f1c362c8464b824f08262c1c56f8deb17b22b945718e1f17ca02ac0fe88c90b962b7c6f58bd919ae09045728ae309e232ac4ce89230e82214c3c28525089205340d28069090a34dc6828cdf0bd204d430582cd1bda2f7c4d6858717d2380a70fc5ed082e2afc3a088531006267437081a5090a341430588531866325c3bf82af1c3e2a1c6768c3d127a057a70fc5cb0f0a1ccc4e68525089212dc1e7887b13f138761578a9b079e29e470a4be9951a2cdc59c83570cde2fa43bf4e038c522f9405581fd11921c2c02284190efe30c41578481079e0e4401786f71536325446f8c8d1c0619bc03d8683197d386e70d85590efd386e20b85ed19561d0419b877e9c27384c5f2870b008a195427c855f01321a545868e1106260bf45ad8891175e0b4c6d888310082146c4c389c30e5a21dc40980ab03fa23244898e1b17ca07f44648d25091632ac2f684170ab21dfa70dc741066e1dfa709cbe50e16011432a84f90abe026434a8b0d1c220c4c17e8b5b11222ebc1698db11062010428d898713861cb443b88130156093c4898d2509162d745ca85bd05ea0e7c32e8e131c3607f42e58d2509162c1c66b8ae515c62afc20b88530bda13c449181a51a6e341409a860b1bda18a470a866f15fa331270dc7411956385c2f68abd082d331659f8b3b198938665a08b3b02be311c63684c69c2f104c5a08b3b1956200c2f686e1082e30cc6768c1b187a057c62384c69c2b1e34474802e9c272f9438580450caa13e42af80990d2a2c34708831305fa2d6c4488baf05a636c441880410a36261c4e1872d10ee204c05581fd0b96093c4898d2509162d745ca85bd05ea0e7c2a88c65160e297466b8b4116762b9457186630fd2129420b815f0bda34a462384f119563254491874110a6069469b8d05026a182c6f6862913ba31e43c681d915fa19ba708cb071582105c5f2870b008a195427c855f01321a5456188530e82384465589130bda122c6924e11961a2c2c58487c705fa270c189872d14aa069443b860b102602ac6824dd198fa312463a8dd11071383e312835c9bd32b0c5608de89953329c3934bd597aa0a025e3cc31022a2a4c10f4aad994a13bc55686a2997306945898b0d090a32e46548bc69a1b03bc6864e0d994a305460689d0960b323c4248b049c172bfc5b98b390cee06ac1908e099a5a0722703ca5d042138165a18b490f7d380e39989cd0b5e034c48d80ef0b9623243c2877f0a4a309469f4e01935a17426b7c8b71ade1c243d786231bff0be45754dfd92be1c0c5454dfb8b6a12e26fcc4b90b6a1f326fbc7c7138537d639688769bc329ec1124be998623094032846f07ea2f5a5d8cbb105bd3406055872d1a01286e33583c90bca11ec3588745171e286c1518129034a172c674870b0afa02ac40988770e5a270c4c3831317d237844294df399162cf459f82ce9be312546068650998b2dcc6624def949a294c5eb81170e6627342d780d3123603bc4294ded809213540b48bd3075e262a5e2cb330f7e2f142464bf18bae11cc1aa80cb043205dc161802d0bee224c3db874505461ac45f8847b0a36179433583c89bd703ec2368861115e28345d54de9995e379e6da8cb09bcb1c5c1e54de38afa08da5dbc9cd0e652f9e2458a9f15462b045618be7176e192414880a9187206e26f0c785059a377e2928d219a4217a2575cc8713762bac2cb4ddd90f6372a5ebc34512d61d2435d8bd699fb31f453d8cfc9bb731f453d81fb185a08926b7cc4b0c4601f26d8cdb11ade2fc2659cbe719660b7a5f1c1fd0b952f9656f8ce903492ef658b8b1516262c341a28bbd17ca233c1408bd30e922f8c4c54dd980da303c3fe4bb9971e2e245d7c25b175e32ac5dc4d1981de34626ebcd0f10a5375625083729ba728d431987f49ba332f441f4dcf88a2315448f4dcb9862372a6e6c7b30c4204926e5c863184e16a26e4cc49107e32f45ee4cbf9b7a32fc5ee4dc799222d0459d8d291392354e6a981f898f731ec1ec4dc598ea2a542bf81789b8723243bf4dc184b619226dfc18b100224826decb3b167a084a6ddcc6708d62de44454db985ea27f45af4db782fa256269ac36110792f861898bc3043205dc161802d0bee224c5f0874517e634d26dacb8317162e345e6c417179a0b7a6d9c3cb0e2e0c0267accf5107936c65ae82de9b5f112425b4dad890a32a43054dab8056188c4dd4d71954e35c2683cd07157e32ba6d4c5b5052936260c58d889a3f2e4c4488b910b1a347c2184d3f889234fc1ab4d1f971e347c55f874105be32ac6d3c39b04b60b4a6d2cc3d140d36862788da099f333e44b64da38916104c6d0c5ed10062ee2692caa71a49367e396810e9b3b0b540058ac49b3721ac28d4d8596762cf43774d07977610c41db858d12ea341c4488d8505bd362e3118d8a9b3332445034d97899e1dfa6cacbf10a35364e65187369b2317943cf82329a9335244484d8f90a61e142924d8d8152105c5d786489b1731ac3578d109b130b7402c4d878aea0d8405a4d8593ce2e346c1c48b0e8236064018412977713c412d82d30d820e6c24582df082617b44018bba9ae311cc5da85d707462d345a78d709adb32bc2eb847306aa19ac220851b062621ac6b6871c9a1f15046874d0d835a) (ReplayFast.packedGroup 6 0x17041454ce3931619bc1d781689c03262c3378e0119c53c563d788bd17293c4e3d7801116bd3c463d7856f16653c3e3d7827b16313c363d7866718813c2e12e8e389e131f846764f07918233b2782c70519d93c0e3708cec9e0303945624eff83822b1277ec53915893bee0e78c169df308b45454ef787be2a2a77ac4c115153bce1c08e409de305047034eef8956381a776c7c31c0d3bae2ca8e069dd316e47034ee791b6296a772c17314b53b8e26f8a5a9dc31e545f54edf8aa62faa76ec06f17d53b6e0ac8b949db30c2c5ca4ed7898a2e5276ac85516bd31761f68c5c9da722245994ed183422c62767c91116313b363038c409d9720744ba4ec9936a1c72763c1db12253b1640980aa9d8711941ae4ec190ae149275fc42302693af606c85b69d771da41824bd1939a2f425d5c4d517553ae64678bab87e62eaa648cc750f8a19a417a84390eca004c29184a3085e2c6265fcc87197d2f7e63e8bde9c2b326c70a4dc79936371a6d5cc871b5533de0f88cf69b17321c5548b771b1537766528ddc9ba731d46e94ceb98ea33aa6d2cc911b49324e64985709d6f32440024eb5992a10da759cca113653ac665086e69d5f32843454ead99420ed2755cc9b00cd3aa664d832c9917322c2434ea799161e9a752cc790d7d3a8e63a85229d4331d448c4e9f98ea183274ecc7510713a6e54684da9d3331fc0964e9798ea1fd274acc790a1d3a4e63c80389d23324c0124e8f994a13ba746cc91098d3a2e63281d89d1332443ef4e879922056a742cc9106193a0e64d869c9d03326c3fb4e7f993613a273ecc9b139139ee649810a9cf3321c1e04e77990e26ea73acc87042539ce64380589ce3321c2cb4e6f994a2742736cca50c2539ae65280da9cd331e440d4e6799362772732cc9b03d1398e64d85609cc3326c1c84e5f992206e272ecca50661396e65286a29cb3321c04b4e57990e100272acc87129d394e643824c9ca3322c2154e4f99361aca726cc9b005d392e63a82509c93321c2f14e47990e1caa722caa91069390e63a88e29c83297c4144e3f98ea139271ecc750bcd38ee63a81789c732b243d84e37991602e271acc8b120138ce645826c9c63322c3a84e2f989601f2716cc870ddd38ae650804e9c5331d40d54d439862350a713caf718e61fe2712ca9919f9381e54e8e0697cf32445f34de198fa37826c2cc871b0936f66438dbc9a3b329c68e4d79992235e2694cc911a51373e6528dce97d7300c5f54ced986633b26eccca51bb1388e6488845182a14ca710ca910a0e376a5d7cbaf07992fa66488a9f15460d645ff85329c0732841904c5b9c32316c6dd4bdf94f630ac4e74e1998ce2d6c5718b3f16762de4669830915fe11ac1358bc50a7629f430c85309ab7057c47088769b772b1c59f8b3b19a636ec6ad84269bbf12842f54d4380ca094c2d44bd797a6161c5eb82cd03492ef65ae8b571b252f2659c867715fe2f725e7cd190e16214c0fe857d0b962f3c5e48785048204d42928bbd0892350c0d24bc990a62f243c28ddf0f49386e43d8a931b952c8612382bd1c2537ae26688770de61cb2684c6d713fe0e243d788430ade2ccc57c8a7d0a61284e57c853099c718c4156846d19c6284c5078d0899c7338c6f54db78ed21f441e98db69a6f00b41618bb982ee35c610c8bc39786032c1aa8d7105a62ee42398d370bad343e68788529c2f0d542204d1990a6346465c4ded8d2a341604c8be18abe375e27c86551af735ec1f48dd697e3058c655ccab17e237a45f04d379bd20c4a655cd1f17e135ee022870b074a35ea674cce90e1615f457282a297b3069456e8bd899d3069456e8ce89af72f941514bcf99ae0a8a50eca1d1af62f3a50ecae3054532de0d28adb17b337ac2428bd8979f069456d8ce897572f3c5d54def99be37bc2c34cdf99be32dc50e8a0f1b61337e50b8baf131536c64e38bda975f2ebc6d880df11ba0d9a6d8cdb11082203c06f4db1800223d41b34baf975e36c400085f506cd36c6420833b01bd2ebe06f817506cd368663f82c9119934965488c7d14f623fc60f85b09c2332941464bd399ae09045728ae30d0a26b44678bd31315384e7098be50e16011432a84f90abe026434a8b0d1c220c4c17e89131a4a122c6d086e106ca2674114870116b622445d782d31b62146c4c389c30e5a21dc40980ab03fa23242e5810f049e017c3248b5d172a16f417a83d1073e2c1c56f8deb17b2335c5728ae30efe337c5f281fd11921dfc2e58d2509162c1c56f8deb17b2335c5728ae3195617b420b88530f0a149422481a5090a34dc6828733026a182c4e68ded096e385c65380271641385e692848b195617b420b8c311c2e2af470d4e179a4a122c65585ed082e2d0459d8abd1c2e2b3c219815f1c3234a40548c9518522ab266fc74110a606942428d371a0a04d43058ded19be172c42987850a4a112439989cd096e2f94464877f194e06245904cdf984e120461888630ded387e56f8deb17b212140d24ddd98720aec2774b2181521e2470c8c27164210bc3378a9b1bba27e2590cb21192a1fbc266886317f220cc16d4b2199361a74274895b191a1dac119866f092e11bc54d8a3711c5386e64b80f719da30f40af4da19b42104a709cb5b161a22445f2870b008a195427c855f01321a54708831305fa244c692848b175e))) (q (q (ReplayFast.packedGroup 6 0x348481d8b071ab140ee7ca8ce0a0733e3c670503798c62ba281acdad1f2629245ea50339d7e27947c78a491f2140c65088a15205f271c7d14ded9bee37b46fa902d9d8a2f3a815c99d157a198c26b8f03181e3eda61fc60119d93f6661f8fd8a05328ec5ff8edc9b4713c46d15027954e367a812ceb71b4a113c647502399ba345a70bcaa71c2d4086762900ea03f352c80c501d933a13c47b08cad1b82009c61a8f08a0372a9c68a5019954e346a764cecb15862b047648d4b1bc62e1c5c68d66a02f2d3c5ac8d4b1a353b2e7fb8ac315823b2c6bf8b851716359a80acbbf00ee151c7435013953e2a8473286e31cc5404652a8dad149e2c1c7c98bd4a01f07f46be85cb201b348c7fd500b97a63c4a801d003196940265278bd5200229547c78ce117a634e46ac85cb1a453ffe6908d391ffd401e5618ac1200b37046c69003970632c2570cd971b1e348452a8a4f19763fe67fc8d589c033804570866f0d0a05a2570cadd15c22f6a800ce0f1b6d3ffe2e58d8e9ffb2d345bb8d089ff729545278bd69ff33e545838ce09fef2b0c56084f11ab93fd67fa8a5714aa293c7ca8d5916222c3c5838db119c2339a7faca57149e32ec5ea8b0b1612339c6d84ccb94ba31946654e1d99363872688caa9190e34427f9c5d318ea2a6c6e58db30fe9372659a8c7d1b9135be5bb8aa91add35565548b6f1aa93ae603184b1115e262c1d78eb89757018c25888af0cde01245d54ff198620e542d44d8989a6321c6c44fef94fa1c5c3088992980f301c2da86eb0d19351e563814b12c2351a7f6cb6d09421dcc5094feb980e0344450868c9fd3301c4a885910d193f9e53e8951123a264a745ca5d0a760ad47454fe5980e193c029868c9fc729f4327844b1325391660285c10da639127f0cc070b820ee43464fdf958e1ebc2478d469fbb2db43d780e114253f6e52e87af10d23a2a7eccc05036639127ebcc07041a1a327eaca7d050e264a7e9cac70242351a7e8cac705ae351a7e7cac7014e351a7e6cac70c9a351a7e5cb6d08ae284a7e4ca5d0f223a2a7e3ca5d02063a2a7e2ca5d08e23a2a6eecc2f1bb9335659a8c7d18c62bfc6248c750d0612ec43a8cd5051d36fe6248c7d09a636fa67dca7b152e33ea63bcb0318ee194a6c9cb7d1b253f0e6428b3d04c13f0653d8c7d07a93efe53d8c7d0df53ef65168c730835320664080a09f7731dc521884c9f7330c437b4fb7986201927dacc31079d3ece53d8c7d139d3ec653d8c7d0b613ebe618821e9f5b30c42d44b69993e2da41a84fab99322d1420f4af798e62bdc4724fa9989231f441f4cf198fa33c2574cc7d18922ba27d3cc7d18920a3a7d2cc7d189214b266ccb3918ea3362644cb3f19122d243af4c8f991e291c4cc4fa380c612c445786851d7138be554814b118e38ba7d0caa9094217247174f9f95520d8411a8e2e9f3b2aa43d787091c5d3e6e55481611c5d3e6607586a5081936be006887f0a1134f633f880b08292eb64d388730c7e236402b8bad027d2fc642981c317e2189436c4d0d90a634340e14e0f90a62fc47074ebb93f20d5c75d8d3c97a327e41ab8daf17a135064fc8ebb1a812ede4fc8daf176d342e4fc80d31a15349e1ab8d2707a613aa7cbc35717a2034c2d74d59834a35643054dad9b5a06926dbcdb703493e560d282cd06893e4e0d284850a093e4614085fd0269369e6d382de9bc70b7c1a482f09c2f0e8c020879310612ed61d18313176a385a6cfc3a300822ed43674d159a2a0e8a68dcd1b0745341618984cd1a0a261c02f4bb3862601045d984409ad30c4c2398e169a7734ec1894ded9bda0bf41894d7182be08cc6b88d6897c32f84127815e9aaf057c6b88d5697732ee432182329baf08cc6cf8dd69a6f0a8c03d8d3711ee04a2687c2a30efe378c6874d39854634e40944f8f806a182a7c6c417015217b43d54d679ace105a6c0c0a90e8236043d54dc19b8202a25e1cbc30b4213327c5c6f3099935ae03d8d6b1af5352e6a588909f132244028808c9f0f010423986ce9957010443588309b2f32ac6cb4a8b8e2e16fc5454beb8e2e11d45f54f858e2e26f27c1c7170fa5305e2da8379182d3e062da810717d53dfe2da82269efb16d412f4f7b8b6a08c25cac14b0fba2e525afc14b0a7a2d7a7bcc14b14113dde25081c716bd2cce250811f16653106250875b18813dd625081009ee712844154f71894210827b7c4a1084d3db61b0837116bd3dae1b080c118813da61b088229ecf0d843bc4f6581a2217460b4a5b81a21fc452d4e0781a20bdc7034f6381a20ae45f54f6181a226327afc0d10ce93d76068821a958b25444258ac49eb725442a28c169eb3254445f8a8a99db25442648cec9eaf25440a94f5592a219c27a9c951060d3d4629d87ad16652c6629d851916313d3e29d819d18813d3629d899a9e9714ec3d44f498a7606327a3c53b0b593d1629d82669e8714ec47c4f41871216f45ca4f3f87121d9458c4f3d8712075a79dc38901c53ce61c486ac9e6f0e2425f4f358712272a71cc64f05b238e2720c64f069e3902799c64f0496296a798c64f068d3cbe32783e29e5b193c27d4f2b8c9e1db2794c64f0aad3c9e2e0836d15893c962e08017182d3c8e2e085e114b53c862e0864b14313c7e2e0822f19d93c762e088a51c0d3c6e2e0886d17d53c662e087749e2f) (ReplayFast.packedGroup 6 0x25dc77450d5a16a248c4ce8a3d12ee3ba47268c15181a2b647db8cb1150e419c656508d952621ec7da508fa16a248c4ce8e4d0c5229e46588fb51f7232b45438c0f1e0542d62ac8337219732c465650d397ca403c5e78c9516822cec08489d521123414852cd2917de35141cf5091a10a407c5ae8b0d14ba2c7c58e9091085e433c6908ba1214a34847078b0d17e60f245ad8de91a92363c2e581fd1d8a37d469d908b21a62a5c69390cb016a3312852cd951c2e35fc8528bf3079234cc64a8b3d16822cec7628df51a7604244a3808f211235448038d29089a0e3c85a888ca14b07f42e58d8ea1232c1c8008b1d163e2c345f29091214a365469d8df51d8a07f42e58dc3214e42848478ebea1232c345f983c9163e2c1c64a8be516822cec7348569198234a48488d95211604244a38d2b03fa423285acd4f1ce1432e7628d33192a2d745a08b3b1abe35dc6948d5b0aaa21bc6a890cb1761434e5868de91b1e172c0fe8ec51bea34ec84590b7218a26746138fb6a19f32545f28e1f16b63fec5eb90cf1ff62fcc1e48d33192a2f945ad8109128e023c86990cd20aa35446ca81fd1a92370c5dd8c27216e267449190b51f71434e842901f17ca387c5ae8b411676434c70f8be516b635245dd899d21aa2d6c6a48bbb133a05545f983c91a66387c59e8b4116763b146a88df51ab634ec694888d1a9e36f424f86831ce232745ef8d3f1742386c85d4dbd897636f286ac1fd0b96370c6c78e1b176d434e6ca8d3b211241546bf8df51a523b1444681fd1a9e172c6e18d8f184e432473c8c9d17be157469f50cf9c2e422c6a48d3b177637d40aa8ec503fa172c6e18d8f219e415425d90d1016a357c73c8c9d0aba34fc54b8bdea19f32545a08b3b0f2e4224694888d1ede3312866cb5d16b62cfc59d90cd1b2a35245d8838f1cf20be466784bb219d43367fd8be51c3e2cf45a08b3b1a7642246fa8d291d8a22340fe8d4f0b96370c6c78a971a7e12ec86650d1967e2cec867cb730f7d43363418e749cf32cf459d8e79093e39c2865cb3d16761a0c43a8e78a19305546fd90c30f9a3eda605ccc31ce9431e51b8cea9c3b294c51b8a9b186238745298a51146e2a6c6188a7514ee07fc7da821d02920c047aa8c031fc62a2c32290c69c3b390c34b86f5138a3d747aa809d1f6e3874605903d928640f2863c9431c9935966b28fa6a18b421480f8ecb216142fe5ae9085203e35fc54d8a5d17ae42fc095887b21863ed41808de51c79430e2788559066e3572860cb5b1a922eec3808a9b1c9542fe3808a9b025638f285eccb517621c8463481e51fbe14ac73550b5a16e2d6c6ca8d4916ba120453c8e4d0cc642d285dd0b7124626745298a5518623edc7da8c0b090229e4726808b1286198c77a8fef1df942de5ad8d951a922d7485b50b9a16226745498b0d16ba2d6c43d8d8f1f6a172c0fe8ec51bea34ec6ca908b1a9242de2ac8337216b379c6d350b3960e386c7c78e0f1b6d42c65868b5b177635246c78d95215f172c856cd3b1a0334040fe5001a10a407c5e98a5520022b847658f8f0e023afc8508a9b146e392a853d0a7215142ae6908f94a1532c1c5e98cbb1ab2363c69050a79536387c6c790a70dea3d5470d8bb6a14f28dc67550a5a12607f47628b5b1a922eec5868bf30792297464a8b41167642746908ba119f21e5c6ad8d29111a3dbc851cb3f16762dcc3ea87be99f3309c7628df51c1e2d6c6a48b0d17e60f246998c95167a2d0459f8b3b1aa222dc84a888d1a560aec4028f8b213e2a5c6938b730aba1efc67c8e70a1432b9466b8adf1757338c5088a15142e2eaa84fc5ab177626743608d431f6e329c75582031c2632c45bc8dc118d23f3284ec7011a662b945a08cd715be3e545eb8ebf14a2294c6718a372132354484a888d1a56426c75c81ff1c7d426e0079028a13328dc5298a510e0238fc0ff821d212f2fdc8405095916e3dc2849cbe5211b172c8468dc2a1232c345f28d3b211237d476281fd0b96370c84681091c2d423e7ca8d8f1a41423652e8ae516b6335c6a48d8f17763484380899d1f2a2f5c75f8a5119c62a6c51b8dcb14ea390a845cb51204d3dc66a78f71167a2cec56f8dbd188b39c41748c44a1132fcc1e48be517c2356c810d0211a75421e54a812b1c85385e2eb908516a2385a842cbe51bee37b46fa90209ea33d44509ca7d16da14ec30c8a12a1072d0459d8c711d1942062908edca0ff218c6138bf90249407e5ad8b51203d41f65538d14a0f7258c83ccf7d0f9941de5bb80771f4139ee5a08b3d1cf541d62a387fb1d5541ce5888b0f1e1941c65fc87b2a0df36d42eb506d9bd2175a835c31b07ee3aaa834c9c700c62ebc7a750678cc61564781506598c63e92831cb0b16123102830cb4f20b1417e5278a551ab22f5282ec3951f5d2e866cb8d8e97532ea45d08ea897b32c4c7a04cb79c3e32dc5ec8f0c99eb39ac67a8e02a0b73e4c6d68b0712822f5282cc66b154e2ed468a8d1f0bad415e1768cb0a0ab35ac6fa866b1a760f245e78d331aa1414e51989f319d541466ac8bd4a09f151c45b82a11cea34a43da8d609a073e4c6d68b0717a935ee6bd800f0a42340a826cd7f1a95412e61e9024a09311a473050479ab635aa822c6291cc1410e6138124a08330947d8503f832e3ec281ecfe3011637f2760ccbb1d82)) (q (ReplayFast.packedGroup 6 0x3edc653818f1c2e09646a88f71111a16ac6948eab211220147c583ad02323642871c1fd201e172c8718b5b1b2a35246c78bbb1a4243f2871d0e316b635246c78bbb1a4238fc5eb50e39b1e34845eb8b0d1a762c7c8508e79191a32545a08b3b04b223a408c8e3f20aa385c6eb84f11ee222342d58d2917c20aec4028dc116423412848cc251f652c8659083ad1d5538fe4ce8701153628dc74b8a751c7e3eb4829910b981a3b7287ec99d0e022a6c5eb8dcb14ea28dc74b4e799cf243f48859111221629248818ebf1f2a3e3c6908b131b1e2fcc2e583c903fa34cc7628df521223b146fa91032216292475f8f8f16262fcc1e48b5d210a407c6bf8f951a4244045938b23192a2d0459d8797070e356c7c58bef0c7a330488650919aa242445ae8e792206442c5248ebf1f1e2c4c842901f1afe3e54690910104522fcc5938b2321fa32545fa8c2712c624bc7c58bef212a0242848d0911cf2440c8858a491d7e3e3c5898a4f1a762fcc5938b23192a422c74a888313aa35348715111a1422a6c51a90fb0dea2714887cf55149e2fd46138f1d1f6e350c5668ac4a21b34a464b90eaa217424487e8e7922062d74842901f1afe2f4c81d8d2122021c044f28f91220a4282884c57f0439441e6f48d1f1a75441654d8a371c95440e7078db6a1fb43f45d08d209c7f28b45728adf14a207fc75c4e3d9c7a2a1471f5101a10a407c5ad8bbb1d9635246c78d950b9607f47628df51a762e245c78da2a1fb42445f28b5b1ff6403458990fd212240345e9903b1ff6325485e8bf51b7943f65dd8d491b2a34ec6fa8ec503fa370a85ecb1317e60f245f28b5d16b62d0459d90bd1b2a422c6a48b731b8607f487590f91d8a325c3aa8cb51ab631c446b90fca17b2c4c5f28d3b1bea3b140fe8dc2a1fb34a46bb8fd0a1f728d47254e799cf22d6c6a4909116ba369c87d8db5196243f46908ba11cf2424487d90ff9bd2347c5ad8d4916ba32d46d38db5196243f46908d8f0b9607f47628df51a76383c5dd899d17e60f2464a8c271a862a5c6938b7921fe422c084808f1ab62ec43178c63217943fe5728ae3167e2cec2518cd31ede3b3a87ecb5b1a922eec4ce8d1f192a2f4c5a08b3b207640345fa84a321fa309c6a18a851dd2325c3aa8aff12ee19dc868908b016a42246bb8d28a1fb2fd45f28d971b8607f47628df521be36f484550fb96b639e46a48bbb212231dc5d08d2117a643e481d50e397de3e2a63bcb5b1a922eec5e98c77152643e487b903a98ef2d6c6a48bbb133a31dc64b90e31f6e303c55e8f0298ef2d6c6a48bbb133a347c6f48bd318ee0d6c87d8bbb133a3b146fa8d3b211615646138fb6a1f707f42e58d8f1a4240ec5fa8c271f6e2b3451e8ee898ef2d745ad8d491b4e2afc6588bbb133a347c5f983c9192a2b945a08ae3167631dc87d8bbb133a15646138fb6a1f7422c251900d1e7e34841cf83d1184e363c6948fb70b96329c0fe8eab1d8a080c6fa8d5b100a3e2a63bcb5b1a922eec4ce8d1f1bd22f4c69d8df51d8a07f42e58d8f1a4240ec6138bf51f6e2b3451e8ee8a1f3180487550f79c1e3502871cb5b1a922eec68f8de90ab2383c6db899d17a6438c6908d8f0b9607f47628df51a76422c25190eb19c23e3c70d8d40a1c72f4c81d8bf5147a3ba273cd091192a421480f8b5d16822cec6ca866b1afe0f246998e791b2a19ac1e48d332122438c5a190f721c62d0c5f28b23164e43e46ca866b079234cc5ae9085203e35fc64a8be51a76403c4a389d5011e35447c5900717de3d2404850f99bea3b140fe8dc31d8a2f948078b5d210a407c6bf8d95192a309c4a389d5011e41546828bef0122353c87c8ec503fa172c5ae9085203e35fc70f899d18ee43ec34190a50ab20cdc80250fb967a2cec25d8e74a1f313c463b8dc0a1ef40248068d3b1a4237d476281fd0b96363a73cce1706b6128c804900d1a4243b45d08d8f184e172c0fe8ec51bea34ec5a28b89171e368c4ce90f1196232b487a8fb7194e009c7558dc10b561be46a78cc11a52356c3cb9055071e39e287acb4116762a1c87780b5199e35dc37c8d291d56356c65390f3886630f478150f1992a2d0459d8abf21de02d46678d770df234a47558d5b0fda0aec6c650ef95fe4342876c4a3201a348433583c91a6640245a18d3b1bea3b140fe85cb1b1d43ae5fa8a3d1dd143a655e8f02a1cf30ac0aa8a9119f943565fb821ca11f267485a908f1f1e338486a8fb51f722a14872cc0d1dd131de1c78e78a14b3edc54b8d8f1a7d3d266a7838f1cf1438e6ca866b192a2d0459d90e303fa3b146fa8f4916262c8c593810913aa42248528f8a9e93438c0fe8ec51bea3654848866b079234cc8048d3b171e2d145ae9085203e35fc64a8b4116762b7c7a490e303fa3b148488abf1a893d26658810913aa023c6ad8f8b1e9237026a2cdf51b2a19ac1e48d33201234ec5c48b4516ba421480f8d7f192a2d0459d8adf021227540478d5b1f1636347a4cd2909220e7c7a48d451cf62fbc1688c76a1a72e3c5c490e11b4d438e6ca90910b96437c6fa8ec51b2a438c5918b2721a5438e5e78c9b21222b945718f3f03e63a92870d0d9196940365e990dd1975437e86f8b13201a34ea86fcbd31976363c69090dd9ab2292481d50db9b1a370486ccabf1961435e5248f8e97bf2a445ef4dbd947a) (ReplayFast.packedGroup 6 0x421480f8d7f213e29748068d21220243bc73c909f14ba293c7628df51a76441c5a18e1721f23512877c1fd0b96363a680cb131a0139e673c909f14ba43d45908d951646422c0578b5b1a9243ac5dd4b2389462e84690900c98ef2c4c876cd3b1b1e44366fa910d0b952c865908b5d210a407c6bf90f5213e29745248a4b149e39e46468c9522062f945728b411676335c876900d1f1e348475f910119c628d463b8ec51bea365c86f4c77979e34ec5fa8ee9192e096482a8f71111a34a43aa8be0a1db2c4c680cd3b1a02370a886cec503f92c8687a8b2117423482590d0f5213e29745258be515ca335c7ca900d1d7e338c6e18b2103f93b0e75f90a0a1eb43d40fe85cb1d86427c527910d179e34ec73c90ed18ee385c0c78b5d210a407c6bf8a5d191a159c6eb8b231a4244044ce8dbd181a3edc5498d409647325459e8b3f201a2c8c5938b2513aa3a9c68282571a9a2fba87ad09f149e443473c90ed18ee385c33583c921ea2d74842901f1afe323464a8ec51bea34ec5a18b89171e368c6de8b4116762ff48778d5a98ef43d484f8a5d18ee43fa876d10d0cd60f2487a8b5d210a407c6bf909f14ba293c73c8c8d094643b48068d212202363c2e581fd1d8a37d469d8b4517122e3c8788cb121f232b2886d0f5213e29746ca8c7721fd43d684f8a4f21ea443473c8f49179e34ec52e81fd0b9642ac88e90551496335c5728ce3191a325408c8dd7222a40346c78d20a237325c2a38ee917fa2f8288acb3d167e2cec56f8b27164a445288ed09f149639e45728cd704b2338a855cebf1b1e42aa7a4c66b07922d74842901f1afe29245258a4f192a440c5728cd71d8a37d469d8b1316862d145c48b8f1f1e368c75f8ce304b23d2470b818f015e43927a4ca35191a2d040ea90e51dd2329c5fe8eab1aa634aa886d0f5213e441c6fa8ec503fa172c6c78d211f2a33e2872c99d153628d48728fb6a1eb365484f90f51b2a347c5f983c91a662d6c6a48bbb213e292473c8c8d192a440c5a08b3b1d8a37d467c8f8f16462c9c8868b25164e2c8c7628df51b2a347c5f983c91cf2323464a8b3d167e0e1c7c58bef0122377c75381f11b2144366a88f71111a02445f78f8b100a44346ad50f583fa172c6c78d211f2a33e2590cd951a3e2fcc1e48e79192a4462856cc970a8e3ba45fe8d5a988b2cf459d8adf188933e65ad8d49177626745ae8da714962b9466b8ebf19c62fd46138a9b146a3ba47db8d43159a379a848d0911a4d427e84f8cf917a640ec5d08d2099f3440c4f2909f1f2233e45e9903b1a4239e4842901f16ba35fc880899d215a365433583c91a662c8480484a31c1e385c613818f1f6e2a4c6a04b21964242b46ca8bd3213e40ec6908d3b1bea3b140fe85cb1b1d2c868568bd3213e40ec6908b5d210a407c6bf9101133a440c6708e7916263e3c7078b21179e3b148818bd3213e2d745c78b89168a2d0c8568d950cd60f2481d8d21210a407c6bf9101133a27947c88cf91cf2323464a8c2721e232c457f8cad21ea3edc6538f4919892c8670b818f211a35027a4ceab21c7333c37c50ada206279484f8f9119f231dc87f509f961a2f945e9909f1b2a42b484f8d95163e2c3473c8c8d21c610bc70b8c9516822cec08490ef211142b66e18ae1215943be8778d879b0e34a284fcb0d17e60f246998b1f1cf232545f28b5d16b62d0459d8de91a92427c5ad8d491776267458e8b1f161a39e470f90e3085e43340fe85cb1b1e34845eb8e1b176d427e84f8cf9085e370c0fe8ec51bea34ec84588df0212023c6a88d5b176234a47a4888ca19b2d6c6a48bbb133a37a45f983c91a66383c7628df51a76422c46f818f1aa243340c78b5b1a922eec4ce8c271f6e2a4c6a050cd992a309c084808f219a3eda84fcebf1f2a2e846904cf99cf2438c8508bd319f240ec5d08d2099f333e45f2909f16b635246f48b0d1d8a37d469d8ec51bea2c345f983c91a662c7c6468c9516ba2d0459d825911d204646a8908b1b223dc444685ab1a52356c15d880517622c847c5509f83fa370a67ccbe519f236545868bd31d8a37d45708d3a99f307f46e14c4584d6311405a50e3a20627948718f911d7e3e547078cf91526350267ccb5d16b62c348818ebf160e3e3c52a8f951a42363c2e581fd1d8a37d469d8d951a92369c862899d1cf233e4845818f015e3ed47db854d0902303c7818de6a1c72f4c871903b1a42427c5ae9085203e35fc5e990e3207634848808ce12142447488d8c951cf2445c850511da20638fc7c7509f83fa172c6c74cf996b62c348818ebf160e3e3c52a8f951a42363c2e581fd1d8a37d469d8d951a922fcc58e8b1f1cf2323464a8c2719f20e1c1fd8f8b21a23dbc84f5117964a2c9c7628d950cd60f246998c8d167a2cfc59d8adf04b2046488b8d50a2372d74842901f1afe2f4c871903b1a42440467090a12226347c5e9903b1a42363c2e581fd17e60f2473c8c9522332c945938ec51a66323459e8b3f16762b7c12c81191aa2445e6c891159d4e05fc12b8c459e8a357c6228e74a22742848818e3f1f1d438e8508b5d210a407c6bf8be521c63b146fa8b0d17e60f246998b1f21422a6c842901f1cf2323464a8b411676444c8508e791b2a44545ad8d4917762c7458f90a11cf243f412c8cf8a22b23a48455113a20e34ec765899d184e)))) (q (q (q (ReplayFast.packedGroup 6 0x422c6908ba1184e42dc7338e4f1f72198c56c8de69d2b2d6c6ca8d49177626748818bd31d2a2d6c6ca8d491776248c68f8bf30792441484f8b5d163e2c6c58e842f211643bc6c78ba10b9642dc0fe8e4f1d8a198c2528cc5196a356c87880b4a1df4414217908b16362c7c5ad8d951a922eec491822916ba369c84f8be51a422f5c87790b71b8607f476291111cca29cc6f84e95a07633846908f8f1742386c87b5111994e365468f8bf307922d745ad8d490cc6129465a8d5b18e2420c0918b711a8d43be7338e4f0c5243ba889cbf5208623cc887873e9e9309247c55105a20a3d245279113162634ec6fa8ec503fa172c52e90ab21422c945938a3d213e2cf459f8ae12222323408c82591bae4154753817f1e963a5488a8bf5184e0eec0928be10e7e1d5478e511f97fa1d5477451059e9229248819085203e2f4c65d8b5d1f1e356475f8d21214235fc880910503aa43aa882ca4917a632ec6ac8d2116ba421480f8d7f220208a43808a3d149a292c84f8bf521d61e3c6f88e3d1dba288c10e4f499e9244145e98f49160e40ec6908b5d210a407c6bf910122262c8485e90a10cd60f24699909f223e23a412c8e17184e363c2e581fd1d8a354488b83bb21ca356a88fca9b17a62c1c81d8d2116ba421480f8d7f22021c0451b8e4aa23b12946cc4f49a2262b8488990bd214228dc8819085203e2f4c5ae8f491afe440488e8b5d210a407c6bf910104521c0454d909f161a43f485485cb03fa3b146fa8d3b14ae296474b90431be2288c86a511d99c238fc7c74f49953628dc84f8d2117ae3d246138a7514de3eb483c8df09e933a5c7f9806114e23df46f850fd961a43f2878cd77210543fe5508a9f1cc93b0e38082291d85437e5e98ffb20762c3469d4ae197ca2f4c6cb8dc315c207f47628df51a762c3486f4b21a20e44346c750bda206279475f8f911f2a2c345838d211f1e43f652a90eca23330ac0925113a22644646ca8b5b1a922eec0ea90ea9a8b2fd46de5113a232444c6a28b5b1b2a35245dd90fd17ea36f287ed0fd1b2a347c5f983c91a662d6c6a48bbb1bd2427c5f2908b1b2e370c85581fd1d8a290c87590bd1aa21d545904d45a22642846cb90aa96430eec6ad50fd949236545ad8d4917761c047078bd31976356487d8a951a8142ce0a88d64a233446484590b311d2444c8508ebf1f2a2e8469050b3a22642cc75f8f9517423482859d0a11b2a2d6c6a48bbb0e02383c51b90b31c962a546a050b396b635245dd82290e02427c7618bd69acb15746c2cd651b0934be60a82da988b37d45ad8d951a922eec4918b5d1b4e347c5f98c44a13b2fdc51d9080a127068c6f84a43946e08a43808ae515be38f46f88a2d1486288c84b8eb8988b3114314846919623e2c6da868f0cc62ec44eb8e4e988b2d6c6ca8d491776248c68f8bf307922d746d38e651cce198c2528db51ab632c42c988f117613b0e71e8a6f1be144668898b5b1b2a35245dd82290e02383c84f910313ca2f4c5728adf220a446488991051d86427c5f28b1f163a370c5d081fd1a423e5475f90a11d8a32346ca8d1f17e60f246998b5b1a922eec5ae8b41167609646228d51176230bc8728d5b077634a47b8888c9d873b0c8898d951a3e2fcc1e48d3316b635245dd8229213e2d7458f9093174207f46908ec51f2a2f5c6fa8ebf2142426484e8d2f1aa13b0e889900d1742348288cd00d19c23e447c790a114a2294c6f88a6f03463ae45198e97152a3502872c22917f20492882cbd3160e40ec5d08d209a5f0eec26e84a71ab63e2c5d88bf9106630bc16d51139b2a347c5f983c916b635245dd8923213e2cf459f9113160e2c9c5928d2f211642dc88289771c9e39848728c8d0a16428485585cb03fa3b146c88ea702fe3d2c74a51059a5e422c8898b07220627947c890a111d236545ad8d4917761c048824d2fa13e34bc8898b071b2a347c5f983c91a662d6c6a48bbb133a1c045ae8da7220627945e9903b1f2234848508d8f1536172c87a81fd176244648824d2f9b2a2d6c6a48bbb04522fd48215119a232096469751139b2a440c8898a491f1e33e2889d113211642dc5ad8d951a922eec4ce8e0f213e440c76188e921423afc7ca8f8f211a3502761d08b216e2d6c6ca8d491776248c5ae8da72206393c7338ec321423afc7c7862921df32c43318db49d8742dc5ad8d951a922eec4ce8b5d1b4e2a6c7da8ad9196240ac6da51139b2a2d6c6a48bbb220627945e991131b2a2d6c6a48bbb133a383c84f8b1f163a3b0c6908d8f0b9607f487790b3163a2c7c6ca8b5b1a922eec4ce8b5d1b4e2a6c87a8c45176142ce85090b31a8143be6ca8d211b1e172c0fe8ec521de37d45ad8d49177608a43808d1f17e60f2488190fd1d7e3e3c83f8d5b04923e2c4198df0a1df34846c785cb03fa3b145ad8d951a922eec11487011a3e2fcc1e4910316822cec87e8ebf1f1e41fc6ad8d29111a3dbc851511399c23e448894c45991a347c5f983c91a6609646a884a7188a434273ccdf516b636546a48bbb133a08a468f8bf307922d746d39103094e13741dd8bb11f16356c61490f51536428475f8f8f10662fe416d50f59852350c7db8cb1004e36d2859d0b31d7d43f68508a9b146e392a761cf9521fa3b0a84fcbe5213e293c87a8e791a0243bc59090f5213e297459150ef96ba) (ReplayFast.packedGroup 6 0x35043b58b391a42363c2e581fd16b635245dd899d02aa2d746d38d1f15ca2b8c54990f5176242442d58ecf18b63b5c24e90e51d01290e6c88a431ab542465b98b3919e6380c64e81e521212bde0f78af6a1cb32547628d951a3e2fcc1e48d3316b635245dd8291133a2d746d38a9321de309c87a8d43176232c437684a71b6a356c6a88acd17f2445e48a8da4a133332c73f8bc1044234d470850f796722bf4632878916e62c7487b8cc4948735440f89111922a395273ccba51d012c9e6808afd18ca422c84f8b3f16762ce43b5878916e62c743df90f798b23d44135502196b636546a48bbb02aa387c3418d3f18562a4467e4d01a116340488189e517a640846b28d0121ee2c1c6328d951b1e172c0fe8ec51a3e2fcc1e48d3316b635245dd8701213e2c043c48b730faa2c748688c5904d6333c7a886f9151a39fc5938ba1192a39e46a8502199c23e448509021214236546c785cb03fa3b1468f8bf3079234cc3ea91111bea347c5f983c916b635245dd909f220609645219099192a1e5c1c38f8f1ab63e2c2a385831b8d44466a88ba121422d6c6ca8d49177626745ae8da7213e440c54d8c2721ea350c5d88e3f1962129c7c7849d212a4442698c38f1c0634c47385115985e0492888c5ab1d012c9e51b82591c9534be84a85ab1cfd43de8818b0721423afc7c78f9516b636546a48bbb133a383c6a08e1b174140865ad8d951a922eec4ce8b5d1b4e1fb45d08bb1153643d288ccdb508663c0a58ecb010f12428c640cf6f1f8934066ca8d211f2a3afc8508d2117a6340481d4d6591ae25247094d019a422f4c65d8b071ab22d6c6a48bbb0e02387c51b8bb716472a54882c12b1d2d3a567c5865f1bb1427e84f8e9517ea44145ae9085203e35fc88082291646410c57051059d2a2c8c8828a5d149e427c842901f17ca2d745ad8d21201a128c6808d651d2a293c5918a5d1a4240345f28d0117ea427c11490429acb2eec6a48e171afe430c6138bf5149225dc51e8eed1c0e3c747aa8d6512a2139a6b2c09d074e1cfc8778fb91c9e398416d8ad90ace35944fb8c809acb3264550823aa05b375c6c8902ca1bf363c2e581fd1d8a37d469d8b8921bd2c8e5918b5b1b2a35245dd8e9517ea36f283fc99d1b7a30546068fb71f722a1c56c90671bcd2c8e6ca8b5b1a922eec1148e9514ba441484f908b16462fd461381249e7f30d47474e959d2a3cfc57050f194a629441149093213a087279fcf3f17a643c47078d4120753cfe5e990f1220644146708f3f1f1e309c7078b131d2a40ec6908b2120fe385c5ae9085203e35fc8808923133a19ac1e48d33213e2a4c7f88d431f6e11e42ac8d8f17e240142e58c6103fa3b146fa8d3b2026323459c8d2116ba421480f8d7f2202439c2078d271aa21a0c6b24f3fa1e241fc8828ae515c62cec52f8ea5023a07cc7b78aff0cee2dcc7028f3ea1bf2e3c85a50d3a1a643b27a4ca5314a2424c10e8bf7208541fe8828bd321e240ec6908b5d210a407c6bf9101133a3a54570910319c2128c7c78c270452427c83f8ca71f7229c46f8507f97a643c481d91051d2a2b848818ce109463e3c57f866b079234cc804835b213e34845ae9085203e35fc8808b73045219ac1e48b3b1b1e172c0fe8ec51bea34ec5a18b451c0a333c37c8eab20fe37c46ad88331e9142a65ad8d49220e2eec6fa899d1d8a07f42e58e1b215143c674a910515c243c486f840f191a2c7470790c51a812c7686f8c8d21e2103c5ae9085203e35fc74a8ae1163a2c7c7fd8bd720aa43f470f8bb7184e386c54987cd21923df488c82f9199e43426ebc66b07922f946eb8d912041431659c8d2121fa309c862899d16ba421480f8d7f1c1e19ac1e48d3315263fc47db8d43215211e42ac85cb200a07f45f88d5118c20e3c8738d270d06361286fd0f11d2a2c3484f90df1a42431449190ff1a7637d476281fd0b96363a86fcb5d210a407c6bf90f11d2a2b8484f8bd721be37d476281fd0b96435487b90c2a1ab309c5eb8ffb17be43547db8fb91cce2a1c2408a71022219143d08d9d1efa198c6978cec97bf05247aa86451cce393c31486631b3943de70f8d8f133a2b8470d8bb6a1e33a548828ae1085e387c5ad8e171a92441c5dd8df5133a3b140fe85cb1b1e34845eb8e1b176d3a565e98e9521e240ec6708d951a42363c2e581fd1d8a323468f8bf3079234cc5ad8d49177626747079105167a2cfc87b8c9b0ace103c6c88d5117be2c9c5928ea7174205fc85b8c27198e3edc54b8d270d0633625efcae515c63cfc0f98ea4a1ef2d6c6ca8d491776267488291032116128c5918f8f1c3643da88cce1f167a2cec88c8e2d193a15745ef8d3ea1e34414217908b1d2a36545ad8d491776248c4ce8e0f213e1fa48788ba1216e398486a8c271f6e2a4c6a050f19b2a2d6c74a9105085e422c2078c8d1a3e2fcc1e48d331a922eec4ce8155045234845eb8e1f176e441459c8b1d163e31945f28e1f167a2cec70d8dc303fa354488c90d116e609ac05a8f511abe31247168d3f193a2f7a53cc7e916b635245dd89231cc226745ae8da7208a29e46588fb90a9a36d46079066a1ab2f5c53c8c271f7144665298a51220a427c70f86831be234fc0d190d5223143be5498c271f6d3a565ad8d951a922eec491899d16ba369c882909f17a63a5458384a32076)) (q (ReplayFast.packedGroup 6 0x32ec8698d211ab22eec114909f167e2cec8638afd2152385c1848f489d172c1c5e98cbb16ba32cc5cc90d31a4235645dd8a5d217a38fc8504dbb95fa326c52e8b0d17322b8486790d499972eec5868b5d07e224f465a9089157a30f483350039b4e0cdc2ac900299a72c1c5e98cbb16ba32cc5cc90d31a4235645dd8a5d217a38fc8504f498f123d245d88cd318522bf44ce8229161a2e6484f8abd004e30d47818fb9086629c48448c47199632546f84cd3996a334c6dd826b17823a2a7a4c78906122bf45868b99213e2d745ad8c271e9242b46658e7f2112314c5e08c01116242640928dbb172a22044028d049e9332547a450a996ba32cc5cc90d31c3e2edc5cc90a89a032a5c6128d42a18f2c1c5e98cbb16ba32cc5cc90d31a4235645dd870114ba42f48508a9b218d2f5e6298fda97332e645eb8d011c1e2f4c85c8c8d0fd2103c62291150a9a44a457f912b194e34045ad8d951a922eec1b28923133a347c5f983c916ba369c59e8b3b1b7a447c83f8c15180230347308f031f7232546da8cb519622e6c3908ad7198a2ec473780b5193a357c6bb8e712106411a894cd412075311668090b90fd22f5c6ca8b5b1a922eec5e98ba11a4243ac81d50b99b2a2f4c5eb8b5b1a922eec5ae8da71a0244ac65390b9188a40ec70791151a8142e65eb8d0116b636546a48bbb17a62e84690903b17ea36f25cccbd71a022d6c6ca8d491776440c4f28b9911d21fa485090eb1f212e665eb912b194e34045ad8d951a922eec4ce8b5d1b4e440c4f28b991a422e846228f9121422a6c87a902b17621c8465a4b9997ae34045ad8d951a922eec5e9903b12ee43aa5ebcbd715fa31948958d011b2a2d745ad8d491776427c85d8b391762449465a8b9b173233141358f5118b23a2a5ebcbd71a422e8485c8e0f1a8139ee2408cb0a1771c843cc8e1297af34047ca8ebf214223a470f8a5d17ae2c1c5e98cbb1ab242ec5d08bb6a25744ac7078d411a0239ec6ca8b5b22521fa46a48bbb17a643ac81d5129a256383c6a08d01225639ec6ca8b0111d244a475f90a11bbe42dc5838c9b1a3e2fcc1e48bd31976387c6ac8bb71b1e29e42e581fd1d8a04246ad893d2199377e70f8ba1176d44a68958e0f1a823e5273dd12b1c1e350473d91292256377a896c2a91c99377e7078d41160e2f4c65d8d591c3e377c0fe85cb1b1e2eda894d12b1a022d6c6ca8d491776383c5e98d412252387c8958bb71b1e383c6a08f951d7e42845e98cbb160e356485d8d96a25340ec4bb90ea9be73f3c6388d5aa17734045ad8d951a922eec54d90ba9cf72d6c6ca8d49177634045e9903b17ea36f2622c92312ee41fc726512b9a022d6c6ca8d49177644ac5fa8dbca1e32dc4810cc691fbd44ae88a8bd3225640ec5d08d20a2572c1c88a912b1b2a2d6c6808d1f17e60f246998d491776055484f8bd319762f9470f8b5d1b862e840fe8d211ab2377c2078d5120420e3c2ae8bb11c4234fa810c67716e62ce470182ef198e40845e44ddfa13e365468f8bf3079234047628ddf16b635245dd892316ba369c87886771d8a37d457e8d011b2a347c5f983c916b635245dd892316ba369c84f8c45215a356c0848e65193211a41548f8b1b2239ec6f950f1976244946da8cb111e218a47264ddf95fa325c2528cc51ab609ac6238e8a9be735cc6584e7b910239ec3b180911bbe37ca856cc47127a42b47458490988b3b146808d951a3e2fcc1e48d3316b635245dd8c95188a43c46a851159a022d745ad8d951a92369c5dd8a93216e44548948115181e32c46da866321d144ae6ca8b5b1a0235245dd912b17ea36f2895cd9517ae34846808b5b1a922eec380910313ca44ac85c8ba0a2573e448508a37152a23a472551299a022d6c6ca8d491776267454990b71f6d449e3dc8e42a22b34045ad8d951a922eec4ce90b71f6944963318abd13ae4492856cb411676311c6368e88a1732c1c6808c9b16b636546a48bbb133a2d746d38de9220642e454990b71f1e3ed475f8115214232c48158db497af34045ad8d951a922eec3808f951d7e42845eb8a3711d2421a680cb5b1b2a35245ae908b22423402892cc351e05439666384b49a032d6c6ca8d4917763404872911f1a3e2fcc1e48e1f224a42b464a908b1a022d6c6ca8d49177608a45ae86ed222a2ec2892cd5b1d8a07f42e58d8f176d4396856908b1a022d6c6ca8d4917762d748728b3918b643e465a512395fe1f5466290e31d5143965ad8d951a922eec680911f0e02347c5f983c921ca3254680908b1b2a2d6c6a48bbb04522d743769115176143966ad8ec503fa172c8558b2703aa43aa6a9d0a104b22c9a88acbf5222942b684587d51a02365470f90ad1d8a07f42e58d8f176e36548458d0116b635245dd8b5d1aa62ce462d90f91969354e84587d51a0229345258b5b1b2a35245dd8701147a42b476281fd0b9642ac8508b2703aa3ba45fd821d152a15fc74b50ad96b635245dd911f147a347c5f983c9213e2d0459d90ad1aa6356a890d1211b4d2b8e7628be397c6363a6a9ce7f1aa634a288fca3d223d2c9e8508a9521f743ec8504d01a116383c5e98d01164e40ec6908ae3174243946a0512191ae252487050e5994e2d6c6ca8d49177626745ae8da7152643d47da8bb1022a0af46584ae397a640ec6908ba11b2a383c5e9903b213e) (ReplayFast.packedGroup 6 0x43ec5cc909f221e2ce40ea89f318b6368c656849d2246151c8448bfd187a381c03985292049443e5cc8ae122262f4c8608b5d210a407c6bf91011a4240ec8878a93147a3e5475f90fb214207544f98a4d14962fd47788e971f024422863cf551dd9444e88990fb1732431c6908b211c2e2d74842901f1afe38fc0ea90eaa18f2e64570870121f632348608bd31f2a40ec8068ebf16263fec86390a11aa604646698dd71b8e33e470b5113a226446a71fcd2117322b845498291133a0554860910313ca2f4c6708f911c7e428459c8f471626383c8484f479a422e64570899d218219ac1e48d33213e440c8048f8f211a329c7a38b4315ed38fe6908b9915c22a4c4ce8701186228dc71f8b130a9a309c7d68d8f0b9607f47628df51a76295c52c8e970afe15cc8554e3fa20627948608f9117a633845cc8ae11c7e3e3a855c21d18063bd26e3cb131732447c844909f077604cc6e38c9721d530fe3008a3d181e303461f8eec964f309c7d64ffb96263fea87dcb5d210a407c6bf90c117322b845e98e1f16b643ec59390ab222543ee5dd91011a92348470b903b201a2edc5ae9085203e35fc85f8b13147a44046908f951d7e3b2c2788b99213e443c87d8b390ed62dcc62d8da3195a12743008abd2246151c8448bfd187a3bb47038ced00e614a401390251b82245466984a7071e3a0485dcccd1c0542c63aa8bfd1e3942fe4a488d71b45443e5498a3d0dea443c4e251139c1e2c4c5cc91131a823fee7fd90eca2272edc70f50ab964e2c4c5ae9085203e35fc5cc90ab218e2c8470b911316722e645708a931c1e2c4c148899d02aa43045e99091207542ae5cc8ae1152643045938b1321561c048508a371c95444e52790eca123309c7f88bf11b1e172c0fe8ec51bea34ec84890e719a6349c3418c5f216542465608ac321462b0c5608a9f15461dac59c8e0f16262e6484f8c5b195a32c424e91230a8e422448a8e23192a11dc7409005212216aa851c94911ae432a863cb9915c22a4c8608bd31a4240ec8638b131732447c8448a3d15262d0459d8aff0a8e428c05a8d771a52325488950c79c2e43e45ad8d4916ba26746d38db51962309c6a150af997a3ea2855d10313ca3e448558a4f215d2c9e5ae9085203e35fc8608b99201a383c6908b211c2e2c9c6a050fba1422a6c87d4af7973234ec6fa8ec503fa172c6c7511ba182383c6a0900c964f43045cc866b079234cc804899d0e022b8484f910317a62a4c5938b9915c2267470d4b279f1e3afc6708a3d164e446c7a38ca70fda25247da8fb7022a30a46588dc0a2372d0c69d911a9e8f2bfc59c8b730faa2b7c851912304d61d346638f471a5a3a8457b8eb29abb13c40f188091ab9430686090c717322b8485f8b9914ba42f447490a1161a1fa46538b07213e421480f8bd319762d746bf854d21622e642a68b5d210a407c6bf87e9194e42ec86a8a931d1542c62788ecb2162348485d8c811ab2370486a9089211a21bc61c84b31eaa3d8478f8645208a3c0285fd0c1218e329c5838b0d17322b8484f9085203e2f4c65d8b5d1afe42fc6b28e1d1aca2e6457090c7218242fc64d8ca7160e2d6c8698d49178138762788ecb216237046908c291c3a32046ac908910de30e47278bdf0c8a3edc7dc8a87090233b456250d3933a2e645e98cbb16ba32cc6d38bb121a644946148d21196a3ee46ac8b831cf5419e55e90669acb42ec86350bfa17e43068638b9921822b82745c99d1f6e3ed46078c29022a3c0c80250c1994e2c1c5868b99213e2f4c65d8b5d16b643047458d6503aa153470b8d4916422eec6d38d21217632044ce8d59176242246148c391f723c0c2408de69d172d6c7458d491aca385a860cca71732297485e8b07161a427c5e98cbb16ba2d6c86090a11aca385c6a48b211776369c69090bb190226746ac8bb1211243d46148c39150e3ee424091191961430651b8d652182385a65fc683197d2c763e68f7d05b5431e5ae9085203e35fc5838b0d17322b8484f8bd319762d6c8638d49163a385c85f8b390cee38746409089219e27cc2078cd321aa332c8628ecb21863564854814909663d540848f2b1e3219147119049191d433e842901f218e2c745ad8d491c2e42fc5ae8d7f14ba2e645708bc11d9642c486190cea1ab383c5838bd31976387c5db8d4121fb43f46ac50cf9a42433c86a4bc1961a2e6484f8c812112385c5708229184e2fe408481249903311c49e8c809c3b2c345cc909f192e12946408c472111433e5808a5d161a2e648678109127a4222640cb011902331285fcb9914ba42f457090a111d228dc5ae9085203e35fc5838bd3197642fc54d87011c9542fe76590b1218634846ac90bf1c392c765b98b011732297485e8b07161a2b8484f90f7163a1e243ea90a11782428c3a68ccf1a8e1be47098ea9112e375c08c90011a7644348534ccb9526383c583899d215234846138ff117e2439c693855d0d06317c6c24cd38cd60f246998be51aa2403c82a4f49957a4072854cbd31976386c6ac50c797322c1c5708bd31976387c5ae8bbb1966434c4ce8d211ab2431c8549003211a2eda854cb01191a2e645ae8cb3160e2f4c65d90d31a4235645dd8229213e2cfc59d8e8b21523d2470b50c796ba32cc5cc90d31a422b848638cd32006332c6dd50c797322d746598b0717a6))) (q (q (ReplayFast.packedGroup 6 0x35f48694edb9db645545078e0122b6454c68b515b947636b48678d0ea0a728ec6018a0f0566414c37a8fe71eb145662908bea9db735f466e8d0a98bb1b7c6688d7516da317476d51579d0e3a342ee8d60995f2a646158bf7147615246578c2b0dea3d4c7124caf9d2e32bc5378beb0be6258a8aacd7d21a5454e6be8cdca2a30acc78d514f8dbe33446ba8b6d18ba3c545bc8f11229b29f47e5514b8e0228f4774882d1c95452636b8ffd1b71451e74b8a751f593f6e01390caa28b11bc8435141a28237a468f8d3b1bea3b146be8cdd1a152c164ff8cc10dae3cec7468b051d0d450e5fb8a3b0c663b743c78ee8995f2a6482951419bd2347c69d8df51d8a45045c68d7d19ba345c6a48bbb195e2c1c52f914315ed32be6f48d1f1a7637d47628d7d19ba345c5c68d49195e2eea8a0cde91a3e34ec6fa8ec519d228748a091451b4635f466e8d171f2632ec8188db11fb637d4762899d1b5a386c6875145876e1b046a48b591afd450e687905b21f236d27edcd7d19ba345c5838af717ee28ec76e878f21d625046874caf9bea3b144ce8dad1c36343a89fcbf70e0228dc54a913ea28337a468f8d3b1bea3b146748a1d170e319c5c28ac716f235f46f78cdd1a2e3e4c65d90311b622f6c51d8bf72282380457f8caf0cee2ce44ce909d20aa173c7ed848319b2004c6638d091abe312c76a82dd0e8644cc716514197ee28ec54a8caf0e0244fe76e8e1313e636b47258b070c662bda7edcdad1c36343a62cc9ff1a1231647ed50bb8fda42ec7554de1983e378289ec58b1c0544ee0cb85791f7d428e5618ac12145378647f8de0a2733d8404e513784860abc828513588de0fd4828513399063b72898c78d0e2a3c8a897c0fd011240e2866cf8f12823382838c79720e12fa63cb8be894f330bc85bc125125e258a6efcb8f1712368c841cdf719562e4c5c88d7f1a953d1e1ca8f471fe136067658d81202e378a5cdc38d1db941fe33583c91a6644ac69d8b15162e36c481891291a72172a818d031142e339a895cff51a42363c69c85caa25332ec6228a4f1492363c69d8d21162635627c6caa71a3536062788ac3158236045c18f8c988b311469d8a551b1e44566908ff8988b2c34691903aa1732fdc5488c2b024a23cc7a98cfca1332e5482f8b11161e42625cacb0b161242668188bda9e272e4c5c88b471686330478980771a513cbe54986970dea3cbc7aa8ff11f7536ae2698dab1b12402a856c2bb155936ee7ae809c9ff33fe465d510d98562a440aa8cfc9d933b2c80b8ec8a14f33e469d8ce5197140060c58f129c272a54519812b0a923a5a882ca9514664412857caff09761a0c8578e28995f13c4657504993b62ba467f8f9a9a0f13c46834f2b952230ac81f50a99f520ba47d24bd797ba37245eb89fea09f0eec82750c5a1ca39f2665c12512c624bc7dd4c21984214744b150cf825621ec7f951199602311c49e8fdaa1eb218c28e907b984e41ec7d64de782aa3eca6fccc25152234946fc8ff09cf732b40138dc0958b12ec5ee4bc196ee188c7174b81949235f470e4c5d96f62e0462e50fb96e643ea811d02315ed434e65d90231f2538766728dac9acb33747cb4b6786b23b725b6cb6d16ce3c42780c9c71d7132060c48d829d1730747f85017954e405a73bc1551dba3ecc6418c9d1ced435674082eb1d0533b65dd82910d8236646d28c391b1a2e145d850ab831232c257bcf9317a942467d68f478dc63eba818d03119cd446e6be8def1c0232ec66e8d171f2538068188e0099f3339480851039afa33726a9cd531a4243048818cf91a4243044318ba099f33e3c75f90a10ba62e826e3c633214144463cb9110a053003c8144d53a1822f4c65d8f951ab23afc2a490a09c7f26546a85109896a3aa27f6ccc11a512cce5998a7d1fd93f6655d8fd8a1db2c3452c90eca04b198c61a89d71e3d34c67ed89fea1af02b438781431ca142f675f90bd21ae3e545278c771a41322e04781249baf2fec290909f97d63bba816c66b079240b287dc1510aba380a889c63911e2399a7e9c46b1fa5421652c8c76a1af440c75f90d721792e661778e0299b7336c70150c1a1822e645709085203e2f4c5ae8d7f222643ec889909f17ea36f287dd1011a4240ec4bb8b5d210a407c6bf910121863b2c70f90fb12ee28f42598bf51e3943ee5db90df947a2a4c7db8fb5181e303408a8e071dd636745f2cabd1e11427e84f90c117a640ec7078d40a13f444c84f8bf51b79427e5cc8291133a444c5ae9085203e35fc860866b213e440c4f28be517a62cf45ad8b3f20763e4469090df162643ec64688e90fd2159c8508dd71672255c4f98aff1d4231dc36b89ff1baa2a8c8078cc9199e3b146458ea7198a37d45d382e71dae3e2c317908911da388a87dcb9917a6430481d8d2116ba421480f8d7f2226267486f910313ca3e445708a9312461c0459e8b3b21f6428459c8d31220627948608f910e022e645708a9321f619dc8504d3196e631dc5508a9f2026393464a87eb194e401c4a38d3119a5443e5e48e099c12380a87dca371c95295e52b8c76a1bf2f4c860903b1a4233845cc8ae10cd60f24699910320123e3c86f908ca2272d74842901f1afe444c8808e1f176e2d74842901f1afe444c5ad8bbb1a92385c85f90c1220234848068b1317a640ec51e8ecb09e2) (ReplayFast.packedGroup 6 0x2f2468d8d3ea2cb45f46fa8ec5170132f665e8cf09ef737ec7be8f7b141a30ac8b24b619526309c54e8d4321de3a2c6b3860115963bc46038c16a2db2bc4716517d8cd60f246998d390b9645f48b690111b1e2eda8b6d16d1d8a37d48be866b079234cc69c85cb1a7632e46c78bb6a2cf459c692517da2fa283c8b68ec51bea19ac1e48d331a72172c8948bad214e3b6c5b0917d141e45b47628df50cd60f246998d390b9644a45d68df71d8e3b6c8a08ac1158640447658ff720123e346c78f89202e378c6b38f311d8a37d4853866b079234cc69c8dc322ee19ac1e48d331a723b146fa90a70b96370c0b58afd18ca37dc7638f891b1e40442e78b7907e23d8c85c8d3f18922cd46848ac4a2ef35448ac8947081e0b148094f31a09a0aac69e8b7906122ce462c4b619a762c345a18b4519722f546c78d211ab22fdc69e8dc3184e2a4c4318e1b06021f348b591591efa34fc6a88b3516c237d46fb8ec71a762e445c98b891b4619ac1e48d331a72172c6c78cb9184e2a4c70d916b1a7e0c040a48b351eaa191479888631f12378c6bf8d4b22ee2bfc33b912d1a363a725b0cddf16c2035c872ce7d21ca45ba62ccafd18ca31648b74d3d847e173c69f91631aa142e60b58b392171458e2908bf714762a446158f1b22c545f6507916d1d8a37d433583c91a6634e42e59129175a45f469e85cb2022363c5db4d3d9a7632e46c78bb6975b19ac1e48d33172a402469d8b15162e3eae8188bda95db38a47bbc013198e3344678818b1eed45665fb8a3b22b12a9661588f31ea633f28becc7922da3b146fa90a71bee19ac1e48d331a723b6c8be9009163e2c6c2178dc31f1a2ce433583c91a663b6c7628df51bee3b246558f63152630c48048c651d96405c69c85cb1b1e40445618ac1154a2a7c52a8aa115fe2b6c7638a3b18063e246f18d6716f242e469f8c49047e34247a88e290d9609ac4f18aed05963eac6c88c89175a159c3df8d3d1906344c2e2888f0621344e6898ebd1f3236bc6c089710b1136066c0851f063e1c626c0ca93184e2fdc5068d8117d643fc2e185f3060242dc7a38fbaa1ff111406789f1056221926c0c1470f9624343b08980a2fb3b6c8b68ec51bea19ac1e48d331a72172c69d8b0d17aa363c6908d591d8a37d433583c91a6634e42e58d3b1b1e32e48be8d3f047e2cd45c88df717263b1c7c48de31712368c6bf8d4b15fe31e48538dc31c3605241808f551e6219146c08e1b0f9a3df47aa887b15263b146fa8d3b17262e4465c8d1715fe0d6c6138bf7047e2cd433583c91a6634e42e58a3b1dc2373487a8521192a33bc6a89175215136066ef91770cee44b468d8e289f1b3b245a68f8ca1732a4c6138ec51bea37dc85c8d5122d643bc65384791b0243c41c7913c9ec72fdc51d8c8d0976354429089471ec6027487f517f98a23d425b0cc9509ba0b6c4198f8a9a37312469d8b49168637dc4ff8013199e334468d8ffd16ee31443df8b6115d1346e5fb8a3b1a360dbc5f5517d8cd60f246998d3915223b146fa90a71856370c8b58e1aa25b31cc1658d910ace0aa4896890f0cc638c40a18d66a173251c85c516da2da35f48ae517b984e2a5c7d851718e7e410a826ccab22e241328bcccd1002645ba8bbc3370ab2359a896c567225945ce8b989fea2eb2cd467f8cd11b12004c5788e28a2e72db46844fcb8dbe33447e58f109a0b34143da8d88a2e32d3c5f65169969a2fb28b6d16d1afa343c431905b19ba345a8b7caff17b942a60c08c5f215145b65fb8d7d19f22874674915b20622f6c51d8edb22da41542908f1b09663394687516d9afa408c57e8bf7179e33e469d8a3b1422283c6878c31184e2a4c6728149060212cc3e68f8317d6454c7be8c8317c2049464a91611aca2cd48b68c211e6545b66248c47180631945088d0d1fc2317c0c08f252152306c36f8c5d198202147434ce59c3633946d6516b86023e0c67e4edb9db645ac76d866b079234cc69c916d22de45a4762516f8b96363c5248bb71b5945b65c08edaa2d72e04762907f1be945a65268df50cd60f246998d390b9644a47008a950c66427a8b1c14f19f9427e5fd8a3d213e392c4e28f1b0f1e3c728b3cf1b029d427e5fd8a3d03aa27cc84f4edb9db63b146fa907f1db63b146fa866b079234cc5078d390b9644a470091670cd60f2469991632011459e76d866b079234cc69c8ec51bea34ec5868bd50b96363c6908d5919722edc5078ec51bea172c8948e011476429c8678dc29e5b454c0a78cfaa2c719ac1e48d331a72172c6c79011176e3b146fa8df71d96405c33583c91a6634e42e58d8f1d9240445618ac114aa2a548b1866b079237d46998d39214e3cb42e98dc29e5b19ac1e48a3b152a2fdc6fa8d331a7228348538e4b13e63c6c259873f0e0e370c6138cca9f7b28ec5068e971c9604644f98fbd1e5a3b7a665ce8b199545966928ccaa2c72fdc51d8ec51bea37dc7638d330dea27147a991531e36356c641852106de311c6a88d1b169a2efc8b08f891a7e378c0158d67010a2dd4717861f0246455a53ac3370ab23672675c54918622a6c6758e970a9a29d48af8dcaa2c330ac67e4edb943a33a48ad90311db636c26c4c43d1ce636247bbc02b1da936fe6ba8dbf15d200ac7bb515f82920c047f18a8aa2bb337468551539476003c5ff8f1aa2b7)) (q (ReplayFast.packedGroup 6 0x173c57f84bb15da4524714880118ae27fc0e4900b00562f027bdca931ef545d68ba915aa20733747cb5175952a37d47628b0722ea330c8818d16a003312436f8cff1e2210f45bb90011c59412e219904aa29312ec59a8c4915da38a44009148a2b737d47628d7d22ba456c6fa90cf1ad637d47628d7d22b20c046728d0ea19f37d4762915b22aa283c8678e01097628746748e7722aa40c45ed85cf170235f48118afd18ca2e2c5c68d651afa2a446158cdd1a2e36b4687916b1c3535966b28c49166a343c70e8c79158a004c8b98ffd00963db44008bd69c3b309c8ad8e771c3a2a4c5fb8cf91422283c5c58b8d171e33940a487cd1efa341467f90a91e6643d46864d0589a6049485b8c951a09433e6fa8ec51afa433c66e8d16a19f456c6fa8ec51afa28ec6d68cdd1a16433c6874e779cee2eb4762907f1be92eb65d68b0f162239dc6d890311afa434a73bc66b079245045d68d331a7239dc7628df5214e2c4c69d8b11161e172c894903117b6283c77f8e011d8e40445618cb1158237dc51d90291ab6405c25d85cf133a2bfc24185cb1b1e2edc68b910d1a7e2cd48968e291b8632b436b89ff00262a4c6138f3b198233446af904f215245a47a38ceea02f425c6a84f8da09e356a763cac315823b146fa8df71d8e3b2c7c690171f12378c6b38ec51bea37dc7638f890906172c6c78d331a2640442e58d8f0906173c25d912d1a7e3b2c57f8bb71d8a37d46fb8ebd1d963b146fa8df709463d8c85c8dc29d7b3a8c36b89ff00263cec6608d5f1d7a3cb46e14ebd9ab6413c7b190b91b85344e6a89011176e34f48b18d3f0cee44b65bc8c6715fe312459a91731c5142e65bc8ec51a663cb485c862f1ab53bfe5d6866b079234cc69c85cb162639dc7628df51a76363c8088bb7214e297c6e18f2f98622a5451d8c03141a2fdc61385d31e5e3a5c72589f30a9a3e043e68ef90ae63eb2863c6f51ea633f25f0cc6f1f39454651d8c03141e45427decc311476300c5078bf71f7a454634b86f5138a3f8c8a88f58a09b23a426b8e4a9f7b2fdc2e98fbc9baf1f5470151779ec63b2c0aa8cfc9e5f309c0308f7d216e3cbc4b14cfb9ec633ec7654e779afa457473b8a931a1d39de73b8bad1afa45dc66e90a71bea45046eb8bad22ee297c7bd8d0e9baf3e5c6eb8b11161e45548188bdb047e2cd46248aff1afa337468b8bfb090633e46f68a3b14be12ec71486d713fe004c8bd8f3b198233446af90a91a1a343c60e8395209a413c5f0875520b6431a6ebcd6b1a1e337468b8cf914be14845fd8a3b20b6309c8ac8dd71f020c043008d431dfd332e506905b184e332a863d0c71f59413682d8fad133a12cc6d18f1d12ee45a68b4904ca2f7319c5bc91729ef730945fd8a9d1476300c4a0916b1ef63eb477889430f1e3be477089a11ea645ea665d1590b8617cc1808cca9ac335847444d09811225dc7784f63a2d2352c6555177975a35f45838af719ba345a798cc5115d139de6be8e7722b9453e5fb8edc9cef39dc88d516d955e394a841cab91c8d39de54a8bad1afa2c1c8ba8cc319ba345a661c63315ed45d6583909f15ee440c68b4bad975a456e83f8df51d8a28746748db122b640c276dca3b1db545f65498e8a975b2eb48be866b079234cc69c917495db12ec57651758b9645d469d8cb91b1e2eda8bac5cb2022363c5db4fdba1b630a47db8d431fb538165488c2510f63eb2804cbd51a46356268dca95220a2d8684f9050975b45f48538d7d1d8a283c33583c91a6634e42e59129175a2d8468d900916c245f468d90a70cd60f246998d390b9626745868d8f1a42381433583c91a6645f48538d7d16c242746a884bb15fe283c69c85cb22522eb42e78bf71b1e348465c8d1717262e445c48b4716862c34762899d22ea34cc84e8d5117ee28ec1148a91185640a40928c951a56330c73b51759a7e2cd46e18c271526386c7f88d431ab233bc6588bd5215236f487c911f22ea32b46ad83bb2105402669d90112012363c69e8afd213a35448b68afd18ca345c2e58d8f133a31e458d8dc3184e2a4c7f88cef221a34fc6248b352152317c8a7516da2da34fc59a8ac513fe44648148d5aa2db12ec5fb8afd147605545488c2b1f6640a476e8c9d1ab6320c88c89ff05f245b47514ff7831638b26c4c43d0b9e11342ae8d8902ba38b2702cdc31282386c8284d1b8cd60f246998d390b9644a45078e01152a429c33583c91a6634e451d870117ee3b744f98e4b0ba6370a67dc15519f5387643d8e1c9db709647255127952a0464893517d9bea3b146be915d1bea3b146be8b61133a33946874b6196c219ac1e48d33141e34e42e5917d1db62e047628df522522eb25b0d07f1bea3b1450e8ce922b6377e8188db0a2cb28ec29091669db745f433583c91a6634e42e58a491b5a3b6c8b28b811b1e2edc5278d3b17222e4c6f68ec71f12378c5c48da31afe352c33583c91a6634e42e58d8f214e2fec51d8c03142234f457f8ddf0cd60f246998a4f1bda34ec69c8b9117263b1c7c48de31712429c5fd8a3b1806284404489771e3a12cc5b08dc29bbf377c1848d1b06122bfc5c88b93149e37b47638f891bc62e247628b4716862fec51d8c03142234cc63c8dc316c20c042598b7322b242c46a88d5b05420eec6c38e049a37370c6138a9312822d84180916b1672) (ReplayFast.packedGroup 6 0x37e46908d8f1742172c81c8d391aae1294847840f178234da6bbd01f1cee347c2eb8f87154e34548ba8d87172235fc50b836505222f3c5c78b8921b644946568cb105da35dc4e3911d1aae3b0464e88111bb218e46a84ec1a03e347c6c38a17052239dc2eb8f87171e2e245c88d7f21b62a9c68a9175224a32b465882ed1aee271c88e8d5716de3b046678ccb1aee2fdc4e34ccb9476285c5e78b49168642046a88aff19953b064e382f917ee271c51d8a17179e3b748408c8315d6354288ecbff001e44726bbce0f1672361c50b8365162e2c547868bdb0dbe40c46fc8d211b1e172c69c8d5710de30e45568dd9183230b464e83a11a4e35dc69b5175a03e2dbc59c8b911a3e39dc6bf85d7171e2e245a28b43162e2c546539175203e329c6c38b911a3e39dc6bf85d71972345c5c78b892002355c76089c716de2ce450b8bcf168a2d0c75585ab19e6380c40891709d833e1c85a8caaa2eb3c3437c858b1d56380c7c384f721b6406650b8b8f171223c489290caa2e342746a85001938e40a450b511d987221bc88e4ff18b9e362a6bbc6831f4d3d9e7508ae717b9361e5538d1f1cee175c68a8677168e2d0c03b8b771b0e431282bd05719593f1e044905099f705ac8774f63942e26745c78b8915263f6a862cb4916862bfc3df51779f4222326fcccbb16262c3486e4a17a03e2e445c78b891b4635fa605cb471686302c6944e0199be38027d1ccbb1956345c7c94cf99ad235242eb4d4b969e2a9c6cf5023970235f48114d9b943a33a45ed90311afa434a80fc3b70bae2a9c6fb901f1cee366c5a68d149b3737dc80f8e771a96366a807cb131b6e2c348194ded93ca36de7078db69bef37dc6fa8ec51bda403c67c4a15942a28444e38a171f4534f650e8ce91bbd3eee7cf8fd09e5b3e7c05a5141949a294c7ffcfff1ff132ae66e8d391b85442666391089d9328f45fd9080a1ab127486a5039855e090c81c50f3957a43ca640c4f11cf637045c18c8095db370461c8cad1cf610cc5f25097987a2f92745ca931d163432853caff09460c247504ac589762bfc5628b251c5144ae613899d1526386c7c78ce1128243e46a190caa19b218c8664a1b90c6424a797ce5908c6395a790cbf9029e3d4c8a98f2111e6068c4b1505d983a4172622c9af1e21402654c91609bdf1e646d1515b9852350c7db80271b39442e68b8af699d72a6c51d8bfb07ea33aa829c99d0e022a6c6188a3b20a6442c8a3ca9b08de451a675d14b1db93ef666e8d0aa2a330c45fb8a3b1806283c54d915119d63ef273bc66b079234cc73b8b8f22b634ec8088d390b96363c5db8def0cd60f246998e77171e456c69d8d390b96363c6909009149e311452c90991e5e38048088a1b1a7e08fc59a8c4909062e345c58aff1d3a004c0e48cd116e645cc6288dd115d2200419e8b5e9bdf40246f78e77171e456c69d866b079234cc8958d390b96363c6908a4f188a296484c8f2f1c02404450d8d3f0906429c6be8df717162e3484b8aed1aa1425e5fb8a3b212e456476485f31955286e73b8a1b171e456c69d866b079234cc8958d390b96363c6909009149e311452c8f2f1c0237bc84c90a71afa3b146fb91411e5a356c7dd8c251526120c8088a551a7a37e48b1816b1aa245dc24e80d7077643125f4caff09763a8a862caff0a8e43147514fbb94aa31e46fc4defa2b619ac1e48d331a72370c8534f2f9cee2e3c8ad8d3b0cd60f246998d390b96363c8088bb70cd60f246998e77171e456c69d912b1a72429c52a8f2f1b853d1e60e8f469eef2cd47bb5009a2b619ac1e48d331cee2e3c69d8d390b96363c8088bb722b619ac1e48d331cee2e3c69d8d390b96295452790091bde39dc5c7915b1a76296433583c91a6644ac5278d390b9631146c78d212132429c6be8ec5171a404469e8fbb17d23eec33583c91a6639dc8ad90a7171e34ec8958d7d14b2293c69c85cb188a363c6909099202234f457e8c651d8a37dc50d8b8b171a45046e18f6314aa3cb46fc8d5b02d6311c49e911919f63f1c17c8f671aee413a7b1cd3f166a3dda5f4cd5122b2458c30d8d3f17d22cd46ad893d16e619dc62c4f77a2922b145778f769f7719ac1e48d331cee2e3c8ad8d3b22562fdc57e8c65214e35f469c8a3b1bee450463c842f1b863eec73b8b8f22b634ec808866b079234cc8958d390b96363c50d8a551bf234fc59a8c271526429c6be8a59149e311469090991a7a2fdc51d8d1717162e3425d914915e22bbc7b1899d1dba3fc46418cef200242a27b1ce7722b6429c33583c91a662e3c69d912b1afa3b146fb8b8b171a45047658ec91ec645c480c4fbb9aa2425c8ac8ecb0be63d8c4a39042a033356c150900119e200ac80c500199a24534800517197ee454c08491709bf3309c5498bf7154a37e44b190b71f76230c7a98cfc9bdf39dc5c7915b1a7619ac1e48d331a72172c6c79011176e19ac1e48d331cee2e3c8ad8d3b2256293c69c85cb188a29647008a55214e3cbc6e1515b9cee286c6fa8ec5143a33a48ad8a5f1bde37d47628d7d22ea45726f7cdb1206235f44e38def1d82292c5e58eb89997188c3df4cab98f2128c8218947195545d66fa8ec5143a33a473b915520622f6c8ad8a0f22ea38042418d7d19f2297c5838b8b171a2fdc6878a9319ba345c57b8ccb20aa3dec8818aed966a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c546738db11466453c50b4bcf9cfa2e8463c8aab95363f6a7e3ca61102241626f0ca911bc13a965b78fa09d0b2d1c5a18c0117fe3a146ab5009942e347c2eb8c6d18d6355c68a8bff038a3b72818d03122ea380450b8155201140c66fc8d2120622a5c5d050b798d62dbc67a50319856285c0aa8cfca2934524615901f1c1e2e3c5c48b911afe40c486d8cb91a7e349c6c785cb162e37e450a8b1519ce36c469c8a17216e2c5c6fc8a15162a339c6d8909b142d42de6ab8593213a34da8a4d01f171e2e245c88d7f2062436c8a490b722ea3a9480c8fc71bf234846c785cb1a72285c8148d570b26427469b50b7a03e383c8a48b8f17122e4468f8e771afe40c486d8c9522ea285c06e85d719722c5c58a8d3f1a4e363c6fc85cb142a339c7008d391b6244247c388e9216e34dc2c98aaa9d4b285c0aa8a991f653f1e50b81551c022a647d950b78a4239528a4ce0f22ea452480f8b8f17122e4468f8e771afe40c486d85d7216e3e1c25391750af234dc2e58d8f1a4237e47e38e00a293349c6fc8fc71c0142de80f8e0f1b6e2e3c5c48b911afe40c486d9175142e08a45898b0d216e3f1c7078a1702aa349c54c8cfca16f38046fc8d211a4e363c2e58d391a6640642bc8d370b261a3c6ab8bc317fe44bc85b5019a01e2c5c58a89c720af2eac6d84fc7a03e2c5c6fc8a15162a339c6d88b8f17122e446bf903121b6285c65c8fc7142e05547124fc79a7e363c2e58d392052355c2c990ada13a34da818ce0f22ea403c58b8b15206230bc80f8e0f1a3e32548568d8f0b9634e46999175172239dc6bf8a170452175c7e3901f1a3e32548568d8f0b962e4473b8d7f142e0d940aa85d703f6415c80c8f872292285c51d8d39182a30e48408d57077634da8a4ce5d156e3f027e3cd271bf238048848fc71f0e305461c90191aae415c1d08d370bba2f0c46890b69f8f407c68f8c95172239dc6bf8a1706ca175c8848f8720322ab2818c9c71b6240c45d58df91a4e2a646168a1702aa33f2884cd39142e442484e8a16a21334dc1dd8aaba136355a82bca1706ca2e3c5c49056a15b45d450b81551972348469f8df9185a38947005175a03e2e4473b8d7f142e0d9465c8b8f171245d464a90ad1a422ce455590db22122ce458b90ad1a4237e450a8b1519ce2f6c8ba8b13161a08fc7e3844d229235d467f8cd1023a0bbc009916f21f605ec75251499f8e347c73b8b9120362c5c8568d211bf2285458a8ce717b608fc59c8b9315d233c46288aef15fe4522884cd3f185a07ec33b9057203e285c68f8b911afe325458b8df9142a2c546738db115fe30b45ed82290bae329c80c8f87221231e45fb8124a0af2ab46ec8c3520ad3f1e68f8e771f8e406e2eb833d20353f1e68f8e770bae3f1c5b78aa71a293f1e68f8e770bae3f1c80f8b17215a34846fc8a15162a339c6d88bf7171e2e245c88d7f1556436c6178bdb047e328459c9175192a31d450b836505221dbc5e78cb90cee2edc84e8d511e5a2bfc6248b491686315462b8b6315d23f2c53e8bc49e5b3cb464180771aae30e46cc8aad03aa243c2198ca7195a382c6588c73059616645698e3117713f1e5538d14955739dc8ba90ad1a4232e45558d3f1f8e347c2eb8aa71a2a31ac27b8b6f207219dc03b8f2c9f8f2c5c6fc8a15162a339c6d88c95142e08a468f85d716262c342538f8717ee30ac0928dcd1f8d2aae68f8e770bae2a9c68a84f7162e42b46908df9142a2c546738bdb1672318c5748cd1002633fc1778b8f15560d8c79e823f16de2ce433b8cd91c560b2c5b450bb95723f02895c2ed1bb142b658a8b17215a2f6c818901f1b6e383c6fc8b911afe285c5c78b8916262c345d0912b1a8142b66c785cb1a7245d464a8a1701ba271c8568c8d089a16cc69b8bb90a42171c72950ad9b1e172c69c8d330792298482c8e771a3e363c2e58d391a660f242eb90ad1f0e42ec6bb8b73138e285c6358f2d00ee40a46ab4f2d9e5a431285dd01f16e6271c69983c922ea32545c88d7f142e0d941488b8f1712436c88e9019224a355c6568cb121762efc03b90c505da02d46ec8c9d1f3d42ee53090589aef29846bb50ad9b1e172c85689c71a7245d450b86ed2052355a856d01f171e2e245c88d7f21b6271c6c785cb1a7234cc8ba8c95142e0d941488ba1185242b426e83bb1786355c5ff8c39001e36642198cad1962062485d50ad938e285c84e8d36a177197c72d4d7789ee4162884cb45168644247b351758cee383c68f8e770bae2a9c68a91751aee42ec6a090ad1b0e40e658b8df9142a2c546738db1142e2f3c814909d1aae354285dd01f142e05545c78b891722347c73b8d7f1672175c5538d152176436c71090ad1b0e32e458b8b152072348469f8df9142a339c5ed823f21ca31e47b150e5968a2d0c8725039942e0d946c78ba10b9630a469c8d371aae11dc61c8aaca1772dbc5a28b4309ee42ea856ce771a3e175c5538d1510222dbc5a48b43162e2c5457f86230f7e09ac05a8f4f1abe2baa7b1d01f172235fc50b83651972345c5c78b8921b63d8c6558d57187230bc8564d77a03e36dc73b8d1f0bae2a9c68a8d87172235fc50b8b8f17122c5c58a8b13161a3e1c6bb84f718d640e473b8d1f0bae2a9c68a8d771b0e3fc48008d569fe32f3c7f889c7213a285a7f8cff11aa140e65ed8ecd2062) (ReplayFast.packedGroup 6 0x42826f6c9151ab5379e6698b5d1afe15e46f391009c1f3e3c6704a2f945e28ac77a4beda18231e4887cb3916e6443a870cda70f321c848704e79913633cc69a85ab1cf2373a819cc6916e233d268fca910a0e3efa555d0fd1556087267ccd1f19f1317668f8c5c9b6f36dc8194df797da37da765cb7720b12ece68f8a55055e2eca844cd1f211141b668f866b176641b47c34bb59a3e2ed280fcecb203d2c6668f8b189d9f347c7674f8f9b6e3e3a693ce0f1a4d3b5e68f8ed69db3347c76c4f419a3e3d0278acd1f1e293b4668f8ed09f2337b47c84f0f9a3e3c3a6b4cd1f1ad13aee7078eba9a83383c6a04d7f9afe407a69dcd1f1a75324668f8c9097e7347c5f94aab97a6292c5288ff8a1fb2f4c5268a531ff1420651d90809c2f43045e9808901fa3fe2873ce0f1c3e439c69f8d271742441e8608bd31282218c7fc50e7a1ce36546838155220e2e8454b9160a20f365468381551c3e2edc5489160a22b2f4c860816b011203f45d09114a1cf43045e98ffb21ce441c6fa8ec503fa172c6c78d211c2e2c1c81d894115c1385e6c78d2117a632ec6ac90c110c62b82873d0c118f22f4c65d90e71c2e2f4c87390c1160e40ec4a08ae09c2f40346ac80fd21ee385a7fdce0f17a632ec70f8d3f1a4e3fec87e900ca1cf383c6908d41203e2d746bf90e7220143366db90c1219a2f4a68fcd1f155636545708db7155643045e98b13161a43327ecc9fb1fb12aae5868aab0b96363c6908b13142e45d46fc8e01162e285458a8ce71b6234646e19135153628cc3808e4b16c230344f98edc96c345d455585cb1b1e34846fc8e011a32370c54d8b13161a44d458b8a15162a339c6d88a33142e2674380914716c1402654d8a330e02453c4f98e4aa033188c7ce4aaba2ea2aac80c8a172012407c6db8b8f17122e4468f8e771afe403c86d8d39142e45d455590192052355c7008d330452175c5898b0d1b7e0eec2ee8f87178644bc5fb8a789b7f45d45559019142e28ec6df8d1f1cee34e450b9175155640648148d572062175c5a38b4319060dbc6948d15111a00ac5df90769b7f2fdc76e5009a13a34da5c9cbbf20ed403e68f8d39142e45d455590192052355c51d8b17201e2c545088ce317b640c473b85d717262e445a38b4318c640246df909d142d36fe69b859310ea2fdc76e8c8306de34a468a888d1b7e2cc47d04b638b8e0e8472c504998c631ac8244aab9cee347c2eb8aab1f0e234468f8e770bae2aac7c38b63142e1c0451b88e91c952d8e7078b63152a3502555cb631a422aac54d8ba09557407c5558c0b16c634848188b911afe285c4ce8b8f17122e847ed8c63203608847b58b45168626542538eaa9ed73dac69b4dd796e6375a7b5c259142e1c0451b8e4aa037347c73b903120362cdc58b8b1519a22ba47b54aaba03e302c5b18d21172235fc50b899d171e2e243f68aab1741302e5b18d210ba62e825b1cb631a3e302c64a8e770bae2c5c6fc8a15162a339c6d891091f0e23a458b8df9142a2c546738db1142e2c4c58691431d864142605d031162e37e450a8b1519ce36c45ed8a1718162c5c6fc8a15162a339c6d88d39142e2d1c5a186df198236ac1fb8d292052355a6d5ce771a3e175c6d5901f19fe0bbc6ba85ab1722347c73b8b732062406c59b8b171bf2285458a8ce71b6235fc50b870119722c4c58687d51c061fb45e78d1b176d36ae7c388e919fe0bbc21e86df17222dcc818901b166e2c5c6fc8a15162a339c6d88bdb1a72285c3808b9316262c346d58e2b1a6e3b2471e902917aa355c6ac8f13092e03245dc4c0b9816134c8564c0b9a3e39dc818901b166e2c5c6fc8a15162a339c6d88a3317b634e450b8cf115e642748a7909b1a6e320c6ab815118152d8e5898b0d0a9218cc82850319c1e32e48188d3f1a4e37e48ba8e0116c62a6c5d04b639c1e40c46938df9197234fc6c785cb22ea38045b18e0f203e33dc73b8b8f17122e446bf8bc521b632e48188d3f1b1e172c69c8d33079235dc58b8d271bf2285458a8ce71b6245d47008a3317b645248048c731e5a285c39a82571982357c742913315d53cb67968a6116922d140938ea715ce362c82c4f2d82322ee25b1cd3716c63cb267bce0f2062349c6fc8cb91a7e45d47008c8d18e6383c8188d271bf245d47008cb91a7e2a6c5d04c73962e37e450a8b1519ce36c45198a170e022c4c5868e4b226a2e825e2ce0f162e40c46938df9142a2c546738db1197234fc6c785cb1a72285c06e8bc518e634dc1d08cf7065e2ee2639ce0f178a39dc68f85d7154e345465c90311a7e363c2e58d391a660f246939149168e2d0c45b8f8718e6355c5df89311a5222347e38ea498e72c5c6fc8a15162a339c6d88a17052244725e2ce0f1cee347c2eb9031178a3e1c6398d271bf245d47008a170452322e61788d1191531ce7078b172062349c6fc8a15162a339c5fb8db0978b407c7078cb9206234fc65291751a4e37e47009149172235fc5e78bc5162e37e450a8b1519ce2fdc6d84bc59c1e2c5c8188d271bf2285458a8ce71b6245d47008a33142e3b746418e0f162e40c46938df9142a2c546738db1197234fc6c785cb1a72452450b8b4716861be46608d292052355a5e7ca17133a2e3c5c48b4516862f3a5b1ce0f162e40c46938df9142a2c5467385211b613cb658b8df9142a)) (q (ReplayFast.packedGroup 6 0x333e85386d713fe07246638bd9199e34b44a490d11c0634ec64b8547193a32546da91071a422b8c5f18d7f1f1e44025e4cbc92166372436b89ff002607246638f3717b2333c7b48d2d18f6252424e8bed21a23acc69d81e50a8e2e8c75a857b167933166e38d5315fe430463c8cc521c639f2626ce19222a2d446338d5315fe2d745ad8c4d1292255476b8f6f1989313664a8d5318ee1a0c70c911516a231346338c51166a430463c8b5d16ae2d6c56f9123192e151c7ba82ef0b16226c7a18cff1e9a3c547b48db5220e34846bf910115c62f8c7c78c9d1f4a31ec74c811b01463ad27bace19222a2d446a990c118f2448c6338b731b8e31dc59a8b5d16ae2d6c7598e03193a3dd488a8b510a8e325c64a8d5318ee1a0c5f983c91a662d746da91071a4235fc88080dd1b1e172c0fe8a431d893dd676b8f7516d13e3e14880dd1f1e40a448a8e231cae291c3f1821c97c72fcc1e48d331aa22f8a571cbf30792356c5714db59c3231945e990d317e60f2469990c117422b846e18d211b2a07f481d8d071b6a3b146a88a63052243f26facc7703ca32746a9868316ba441c6908df51afe40b46699089167e07c406e9110967b2cf45a087250d8e3a4270ccb731b8e354c57f8c77166a31248608c7916ba2cf45ad8b41201a44545a88e191ea245cc76c826b0e4a1b1c1778bdd1d42252424e90d10d062ca47598e031a76151c5d181e51d233a4475a4b5196a2422c515500d9aa6430463c900d1c2e441c69090f7222a2d4270bcd53218231e45d08ae11a42385c707500da01a34848668ba0a22f10cc88b4dc78cee354e6a98d211b8d2d465a88df69aa72e8486089411aa62c1c8608f910ba642826facbf3079234cc6ca8d8f0b9607f46a88b5b1a922d745d883a118523b146fa8d7f22020d947c580211d2a3cfc6da4e9596ba35fc880836517e60f246998b5b1b2a35246c78da71762172c65881fd03123b146a88df507423a5279fc0271e7d37de6fb908b16412cfe8808a2b9a42441c57050fda22e356a876cc291f5d3e3e5268f8f160e3e4487690a12182174c87e8ba11a4143b633b8c77166a43f46908bd321da36546c785cb03fa2d745ad8d491b4e35fc8808bf3079234cc5158b3f1aa21a0c8428bb1145a32c46da8c351c6643f46908bd321da36545ae8b5b1a92369c5168cb11b6a2fcc1e48d331b1e172c0fe8b3f1aa242145d88027174138ce7198c9521fa34846c785cb03fa3b146fa8b5d1afe44041b28c7717e60f241dd84dd1ab63e2c6178ddd1cb632743a78d8518be2fc2719d125211528b687e8d2117a643b46ca8b5b1a922d7463b8b3518922afc65a91151c32422a59fcc77166a3e3c62490c118f22d7459e8b5b167e28b44ab8aff1d421b5c4ff8cc91d4e25a48bd8f14945b2fcc1e490fd1a42363c2e581fd1d8a36440f88b5d21fa34846bf91010ede28c451685c71a82229c7194a2ba1fa34845e990ed222a422c87e8d2116b62f4c8768d951a922d748908d8f0b9607f47c78c77166a3b146bf910108a628c45158bf3079234cc8608c7915fe316c69d8cbf196a331c6a88abd214e255c5968d91224607c464b85471bda13627c7cbd321fa34848768a53149a430463c8d531f1e338488a8e0fa1ee422a65fcc77166a430463c8cbea10b31dc6318b350d0621d425d8d84a1db294c52690ed210a383a63bcc771bd236547fd90e7217a428454c8cfd1bd236546158ffa98ef439c5ae8d7f02aa44046908dc69bd3439c6a98de918ee439c84a8ae5211531de63b8d211b8d2b966a98b0721822b9466b8adf161942565ad8d4916ba448487390951bce44ec683836516b635245f983c916ba387c6c785cb03fa3b146fa8d2f192a129c1dd84dd1762356c7c58c2d187202dc72e4d2f9bce439c69750959a4e371a697cd53218231e45ae8b5b116e34bc84a846b0b56435476b4e1fa276387c68f8bb69a77430463c8b5d16b612d47408e7f093a11ac76c4de7a276379c5f983c91a66387c6a881fd0b96363c69f8d1f176d44ee6f390e717e60f24699913b21ce34ec76281fd0b96363c6908dc6a27735440fe85cb1b1e34846e34d3b9bd2439c6fa8d3b22762c4c6c78a9d21162aac6cb513b9bd237d469d8c9d16b635248738d53160e43045ae8ae519ae2b7c6e38d2703f62ec489d8d53218231e45ae8b3d16b62cec4ca84a71ce23dc43e285ab0d4e1b747408dcf0b0612747a08bbd18d23184735513b961a422a54ecb5b1a922d748904b1396b635248738b5d1a422c4c890908a961b02244688b0c9557354c58390c115ca335c56f84d704862c367c88baa9bcf43048738d53160e2f4c6f38d212076298c5868ffb217a428454c8259146e15e45558b0d1ff6439c85e90a11aa62c1c5e98de71a4240ec2bc8a9d21fa2a6412c8a3714f644ec45a814f1bf63d7c03083c31c7637145138fe31c8e0acc6fe513b9c3e44ec5db4aab955614847708f1b1ea60ca48418fbe9bcf2c347fd90e7217a428454c8259146e321c6a98b5d1bce421452b8d7f181a44042bc90810e0205547df821d144a38ea586d0e71b2a341c6e38d270af2439c6e38b0d1a4e05546158fb29b8f354c58390c117a63e5481d8ebf1b8d2c368738e1f161a3e5475f90a1152a2a6475d4b0d9a4e2a446a04d1f9b2a341c0aa8d1e9627354c58390c117a63e5481d8ebf0e2a) (ReplayFast.packedGroup 6 0x30c40a78c271b963bf40aa8ecd203e3d4c50c88b494833eb47dc8a83190229047998fff18022fe45fb89c71b363b146ad86ed20293ffe0a78a411f0617cc7928c211fad285680681551d9a2eec80f8dfd19f20f246998f8310c625047728fff142929065208a451e49354e5288d5294333ccc53881ed143239dc0aa8dfd1776352480f88b51b3a3c247c38c2716b23e0c2f98df1190238bc64a90929c5f40340aa8bbb141a271c6cd8ec51bfa407c67c83c91f0617cc7178a5314a23c82717c9631ab6300480a4df1a01a39dc0aa8bbb14be28344e38d9b1d8a22d47f28dfb0f9a309c5ac8dfd1a92407c6ce8f091f0e360c8648cf907923e0c2f98f5f029e30c47db90971506356c7928c011be2403464a8bbb141a271c6cd8ec5203e37f467c83c91a6634e42e58b5909e242fc3ea8547202a37041fd81df1aa237ac1018eab0b5633cc83190fb1b8d28662f78a189b970554766901f1f0622d45228fd703da3cca77ecc0317ee3c92784cabd02aa2eec5ac8f5f2186198c78450159cee37f45dd8d49154e345427b901517262232864c15521923b368068bbb203e37f467c83c91a66450466f50c99cee05545dd8dfd1a92309454b8dfb0f9a43247c38ecd16b6350c4a08155116a407c6fd87cd1bfa3bf46e58a151c363cca864d00d02aa2eec80f8dfd19f20f246998d390b96363c6908c25152e2d647c190c9055e090c7fc8a151dc93b360aa8dfd1dfa407c6fd87cd1f063b3450a8e2f1d9a28540aa8aa71a0e37f477e8adf1596381256fce7715be3b3469e8ec5142a05545dd8b591b462a9c6838dfd1dfa352468a8c25152e29ec80f8cf9079237ec3e684f1029e30c47db905d18f2298c1fa8fe11c023c9461a8c3d1b82356c15e85470dda0c2473f85ab09ee2e4a717ce1b1dc9377e5888b0f1bbd38166128a7b1bf61f340a78c3112822fd48be8fe11e493b36806815517762d646d18dfd1dfa407c67c83c91a6634e42e58d8f1a422b7c4e38c25152e37ec3e68cbb21a635f46e58a491ab22c44587849d20e63b3437c8e051cee3b140aa8bbb16b22a9c6838dfd1a92345480f8cf90792053c78c8c81159613dc6358b6f1c5e320c88a8c950dda29f46ad5115994e41aa702c9411f6d372e80681551776407c6fe8cf9079234cc69c85cb1b1e34846fd87cd1c363fe26fecbbb16b22e1c5c68da29dfb40340aa8bbb203e33e41e48d331a72172c6c78efd19762edc7c94efda01a05545dd8a971bf63f540a78c3114f63bf46fe8a3d203e33e41e48d331a72172c6c78adf138e2e545db8af69aa73fe450a4efda01a39dc6128a9702aa2eec6fd87cd203e3e0c45a8a8f157a2aec77e8d071aa6350c5c383c91a9234cc68a8d390b96363c6908dcb201a31bc5a58c25152e37ec3e68d4318f22b2456f89c70faa235c2358fdf1f9a1be42a7858b20c639fc7548c951c0a13dc7588bb716d204cc81a4e0582aa2eec5ac8f83117213c46408dc103f644aa6e5cf87055e090c7fc8a151e652b7e54b8a7b1bf630c45078adf1faa28ec77c82b31422283c54b8a7b02aa37ec80f8f83029e22d46188fd514763be455e8d9d1b96309454b8dfb0f9a218c6a14dcb9dca2fec78d4b5797f63c9256fc155203e28445078c25152e37ec3e68f8315be05545ab8b5b09e22eec5ac8cad203e28445078a971bf61f347c1814f159a372c7028ee517f628e478e4adf9f6e3ebc43d89411dc9372e34d8dca96b339dc6bf8b4f16b241f66a4907c96b72e0c5c28d831afd2d5e54b8c251bf61f346a181151b9728445078dfb0f9a055480f8f831b9625047724c87958244945dd8cf895f72b0456190ca991332544378aeb0542355a5b5cb6b0f7d455e446829b22ad2a865508a9f1cc5401e5d8900719f129f63aa8bfd1b312d4e75d8d3f178e2e825aace7716aa2d4c5a58d15176a32cc6a450999022188c7d04bdf94aa2f7a825cac1209545ae5488c2b22d53ff66258ffc9c1731d46508e0aa09b2a6c51b904ca0572a6c2ac902a9e8f2a4c7a34d09947a2fd46844f01975e3c0252cca5921313f7653e8fdc980f29146034fe5948a3f925b5cb6b15f63222647caa3191d35266a485d69cf30af473c50338e4240ca85bc4f7216d374659a8dd0a21f19dc88750af966a42ba87ac1ed21e93b0e2a48ec29aab321c6aa50098ba64022893ca37224d43ee59b90fa987f2af461f4b5d985633f282eca9320b9425e2199096a29f28cc8a750b1947a42c2878c72121e1410654b9040a05f337c8174b9599be2e52860cba31b9d31de38a8ee8a1bb437465d4bcd9ad241642eb9061169a2f32683ce7709e2341c65685d71afe2d3c68a4d5389e2407c6b64dc79c322bdc6c78d3e9c3329246c78d3f1b5939de8068e76978f30a40c48bc6a01b403470c8c6718a22dcc6e38d5315fe31dc59a90c118f22d745ab8b5b15be44545a88bc91c3244545a88c6716e6371c6a98aff18ee2cd45ae8b5b0d06333c6a98c770d06430463c8e19222a2d446338bd321a62dcc6e38b3517e60f246998b5d16b6255c5948b2b165a31346628c970a8e2b8478a89491d0216ac1108cf31a9a380c5f78df51b8636d40fe8ec51aa21e5c6ad4ae1a22a2d4459690c118f2354c4ab8b2916563134662854716e6371c63b8b3516ba2d5c5ad863d0df2153c2c58bef1d0225245b48e2b1bea2b846ca91211a91))) (q (q (ReplayFast.packedGroup 6 0x456445c4be396b60e844e38a3b0a422f8c7cb91071eda0f246998caa97c72a446168fb3029e3e0c78d88b9182a3a3a571c9c70a422eec5ad82ed1bfa35245ac8ca7217e37647c388b9081e3e1472a5107994a2eec5ac8bc719023672568c52114762d6c7478c151e352d8e5ad82ed1eda0f2419486ff1d1e376461c8d5b16e22eec5ad8f6d079237f46a48ca711e22d8a784cf6d079234cc6558fa31e112d8e7c390d10b16380c64686fd16c63642747ce8f15a2397269dca3b0a423c6a6f0cf6d079234cc69c85cb1b1e345c69f8cab19de28546f050d198e2217c7ef4e45986e069c7224d2d986e0dbc7224d959c9e399c4bb86291a054506766901f01fa45028bbcf6d079234cc6318cab1f2d45060448f329a9b14ac6a68dfd1776406483e4e778b9e38026a6cdfd177635326a5cd4b1ced40368069140a04740348114d9ba01a366a7bbd00d1eed3e8e8068fa2995740346554d89a01a36228aad00d22a92e068068b80a237403488d5069a01a41a2831d00d20c5367e6cf8e769f0f3e1c73b4d39a01a34e276ad00d1da936e68068db896bf40345af4d159a2a39da620d00d188134de8068d369e1b40347864d7da01a35f2687d00d1a1d3a1e73b8dfd17763524641836f1d0e45dc68a4f099a2e3c245f94db596f23f7a6faccdd1a2e340a5f7cab51bb12cb62bc8b2c9a9b1abc83e4ae19bfa2eec408907c9b3b1f347bf8149203e30a46ec8e8f186a0bb46ce4cc592623e725f0cb790c462f82626cf251cde25bc7f24def977637bc5ac4b2d942a30947d94b2b848e4082846cd171c873c2481a512b811e44aa7aecc2b15223eca80ccb7718d640625e9d00d17a62a4c7b683c91a6634e42e58d8f1a423d747b08e43211a28d45ea4b2996ee2efc7cd4f4fa01a3d3a5f9cf93206a32ec5ca4bd3a01a3db41e48d331a72172c6c78d2108de333e1fa8bd497930cf483e503f9526285481f4b518afe3c0288acb1117562f6a61ec2af21193f868068a1d19d245547d54f4f96162c247a74a63a01a2c445878f4e9bdf1c846f74e058e2a1e346814e3d95fe45cc7b34f5f89e22eec5ac8a191b820cf44088c9d201a27cc7b683c91a6634e42e58d8f1a423e5475f8ecd1ebe40347b683c91a6614846a88d7d22b93d7e4e38f211ada35646a88f01185a1f8c35e8fc11ebe0f0c1fd8e58a0c328646358fa096af403476289c716ae15245fb90611eda1c04114914f190627cc1b78e3d176a29bc5a68b7712c633e46178bb118d613dc7d04b57879234cc69c85cb1b1e32bc6a7909d1aa22d5c2698bd096af15244e38701229e320c4f98ec31c7a325424b8d91024e13b473a4f6d9bfa3db265bcbfb048636f284fc633213d3db65dd901f19f129066ea8f6695bf3e4c6818cbb228638026accd3f1f2632ec6ac8b9515ed35b65258a5117a92a0e251842f1a0e345c5638ba11a42417c5418d331ada0f22541d00d195541ce80690730b9e120c7518b2f22dd341e251842f2069409e8138e769ea732cc5538bb4a1bb43747004cb38d822b045618cb3170a2e2c865515b961e2c24691cd2321b93c868068d7d21a634f283ed07d1ced29d65648df19776368c5ac50c99422283c56182af04863b8a6fdccbb176e3e4a6accd3f1c323e4c5888b0f19763eaa5eacff9172a2f546ac8f0996222c3c7d55051894610bc8284fd5938e3fe46ef8b9520a13be67ea8ef8942b39dc50a815517762d647848ac91b462de480f8dfd1a9237ec3e688b5219237c46538a7519022b547c38c6908d61f547ef8b270b163c826f8d00d1cee432450a815517762d647848ac91b4637c45bc901f1bfa33e41e48d331a72172c6a48dfb0f9a13c40a788b51862456c73b90c9142a3c240aa8dfd177635246fd87cd1ea6341c7c38a831832303456f900d02aa2eec5ac8ac91b461c846348b79170a37f45468a4107ee17548788fd10b1614ac7cf8ead1cda2d947b64a41951a2a140aa8bbb16b22b246d1872118d237ec3d08e032066162c64a8fdf192e41147788a4095bf3ed42408a41147a2b7a541ce7702aa37f45dd8d491a0e3e1c7848a151bf61f347dc84811a1229028adcdc11852456c7dc8a83151a12042b28a411fca34247c3846b11ae1f54701858b196e3f7c4e38c1b16ad32de6c7858b176e32da56fc9771dd9341e0aa8bbb16b23c245648da30e42432450a8b791bf61f3423587d521e2309c2c58fb71e432a3470150c9a01a39dc50a8df102aa2eec5ac8f09203e37f467c83c91a6634e42e58d8f219235247c188b91bf61f342788c9d143232046e08c291f722b5c7378c371a2a0cf45e84e2f966e2f426f8cdfb0f9a37c470d8a409be33c246fd87cd022a2a4c4a08b2699b7336c5744a458dba373a80acf931fff32ec7004a199cee37f45dd8d4909ee2a9c68a4dcb8faa3ac2520d00d02aa2eec80f8dfd19f20f246998d390b96363c6908ecd116a354c7994acf938e377c5ca90349e1340340aa8bbb203e22d46ce8dfd1d9a33e41e48d331f0617cc6fd87cd1ea6309c50a8f09182a2b2c5678fb71f722a147768d390b96363c6908d531e6629c44b14f0982aa407c45a8d9d1bf63c245fa8601147a3bc2784ce77201a05545dd8dfb0f9a309c5ac901f116a36746fe8d491d9a33e41e4814f18623c247c38a41201a05545dd901f1bfa33e41e48d331a72172c6c78d211aa6) (ReplayFast.packedGroup 6 0x35f466e8d1714be408c8aa8fe1060237946fe8b7322d6384c8818e01166e134c6838c589a6335ac6ad8c470faa075458091451c022ce46838d311ecd2c6643d8f55142a3db41e48d331a72172c6c78d211f2a3afc76689c71e423c0476282e11ab62c641d083fb1b392c666a88b1917762d6485f8995077643ec67985ab1cfe3aac64c81a318f23bca58cce211ab13ac687684f117762d646e08dfd1a923e1c6038f171e323b3480f8f2314ba3ac453a8be316322cc450a8e2096632cc460d8c6f173a34546388a3d17f60dbc78d4c71938e31c44fd8a7d17fa37ca598cb1914ea3d542358c369d632eec5ac901f16b63c9c300901c95fb341c57e8bdc9bff3e746ff4eaf9d5e2cc47584efd932a3d540a48bbb16b242fc7b683c91a6634e42e58d8f1ab243ec67985ab1cfe3aac63c8c991dfa3bcc28e8fe4a20f28547104db58b3229d45dd8b59217e2a4c3ea846b1b6a0cd437c8ab11d5632548834df389e6323c75b4f1f96e22eec5ac90bf16c63c7a61bcb7117762d6485f8fdf0b1630dc6f98f1f977637f483e4c37947a3db41e48d331a72172c6c78d591a7e271c5fd905b1dd92c665dd8a7516e22f8c5ac90bf142a3db41e48d331bfa352464b87551632306c61b8fdf1f9a34542c58e211be63e5c66e8d7d1d8a35446ad8ae11e3d2c665dd8b59217e29d45b88c970eaa29745f18c7115b62b7458c89c71806299c53281150f9a3dfc1808de51ec205246148c0718623db41e48d33182e31347f28c9d12de396c64a8e83177637f4637907c9d073f7c37c858b1b96327c7858c991d063aac25189950dfa35446b58d91224e446a78fc9311f4137ce3ea8b62963329747b683c917022c646f98ec498e32dc45dd8b59217e3db41e48d331fc23b146a88d5b15c226541dd90d118e215a437c858b1f9e39fc7018a6316723a4a876c4f117762d646e08c29180e2a4c766901f21da2f1c7db887b1e4e3c8c55e8c3514ca3c7a6a6cd4d1abb3db41e48bbb16b213c460d8c6d18d2356c65684331e3d35366318c3f094e35347354c3f97762d6415e82471b45301e6038def14322eec7b683c91a6634e42e58d8f1a4230fc6a98a93142a30c45ac8ecd203e13c46ae8a7b184a45e408a887b16b63f547718cad14762af47ac89a11f6145e66ae8c2522f230fc2598a931f5a43b47d78e1b1bfa2eec6a48b5921863e1c63c8c25142a3db41e48d331a72172c6c78d211ff2340c5968d1719ba33bc6be8c611aa226542538b731cf22ce47128e00980f2eec7b683c91a6634e42e58d8f1a4230fc6a984b3152630c45ac8ecd203e13c46e08c8121da30a45e3905d10f62d6c7ea8ee7195a300c6038c3517ee305a73ccbbb16b240cc7018e791b4535768bc8f6d079234cc69c85cb1b1e348461f8d5309663b3480f8e1b1faa340c5ea8ee51a2e34fc8ac8cdd19de317c59b8ae91afa33fc6a882ef21f53fae2178e00a1db2eec5ac84f11b8232048765179942a3494259917d18f237f45dd8d491e8e3e1c5ac905d190230fc7b683c91a6634e42e58d8f1a42386c2e9905b1ff22f5469f8e0118c62cdc574823f0ed645e261fc4b3187e25048be4c3f987e2a4c7f58bbb16b230fc6408d5d218632942ef84b31526285461289411a863eb46548abd0c023ec453d8a3d14962a4c6188f6d079234cc69c85cb1b1e34847ca8ebf1d9a065c4d08f011eb22fec7764feb9282309c5dd8b59190235746fe8d4921863e1c6528ca7147a177c39f84b318623db41e48d331a72172c6c78d43195218045658feb138e35646318b3717ea2eec51e8dfd1a923bac7768fe51eb6301468a8e45192a0492722c7d5216d3fae6018bfb1dd63bc47f28c16987f12cc4a08c3e9ecb2f947f58f649f0b34fc80a4c3f95262eec5ac84f11f6e3ed461f811516b632b286fd01f12ee090c86f4bef89e22eec5ac8c1316b632b461a8abd0742275c31c840f0cc63c7c19486ff17de3922609c3a1177637f46a48c1311723e147228f870c72103c7ab8f09138e148472a511387ee3e7a7abcdfd177635247228f87081e304c7bf87a1097a3d847ab8f6d079234cc69c85cb1b1e348488982af048643247ea5113985223c48898ad91f71391653a8be316f22eec6fe8d490742304c37f8e451a2a2d6485f87d518de11ac6da858b16c63f4457188b91f0a3e0c1fd90bb14ea2de45dd8dfd1a920e8460986ff1c8a34545ac90bf0faa31bc2358db50b162d8c7b683c91a6634e42e58d8f181a30b469d8e8ea17742ec7b683c91a6634e42e58d8f17a142ee85d8e569d1f271c6ac4c1398260e841fd8c2f1d1d304e1fd8c3705da37f45dd8d491a2a306c60a8c131822303c6508a7517c62de41d08ca51eda0f246998d390b96363c5ac8dd9194e32044788f8708d63f3c7e88ae315a22fcc2a6825910ce3b3469d814f0652395c55c8f811f823be41918e9a97e7271c5318bb717e52b465688d3b06523952568c9c71e112d8e19e8b371c052b8e6418f5f1f3d2f8e1fd8a7516b60e848838f0916b60e845f18ae3138e148451d83a111721bfc7228b63181a2faa571cae31d1e30dc5b14ae3977637f460c8ae3155241f2571cb3716e20e845dd8b5b1bfa352468a82ed18de0cf46ec8ae315d223c436f8f8708d63f7a722cabb1c892d8e5f183a11bfa2eec6a48d15138e2d6c8838b37067a343c7628b6315a2)) (q (ReplayFast.packedGroup 6 0x301c6a98ecd203e30f486f8f22a08f2dbc8768a191eda0f247ce901900ee411a6a3d0ed1bde28645dd8b591e52430c64d8c07142a354c7b683c91a6634e42e58d8f1a423b3480f84f1192e198c3f48977195a3c9c7918b7118d2351c87881150c52297c61e82af17be12242c5852b02920c0464a8e6b1b9e37946298eb1194628ec71c9145193e3ab45978b391cd23f2486e50ed97762d6479490c3180e354c766901f09e237048768f61187e3c8c43d8f2b0cc63c9c31491069e573ca45dd8b59218613c46e08d5321da21ec7b08c071e9218a4883c59905da3c2a7a4cbbb16b2407c5ad8f491e4d30fe7948c07147a25dc1218bf51e393ca66a98bbb16b23ca46fe8bbb1a923e1c61f9107147a29246038a931eda0f246998d390b962d6480f84f114323cac7908bfb184e3dec4a08f1d192e18048588cad1e4e1be42c587ff0a562e0c5b88c691a86373c7358dcb06022d946308c6322b2364c70c8f970b0633747558e3f1af93ca66408f28a1632eec5ac84f1192e18048788cac9e43301c6fe8bbb1a923e1c8838f2b142a3c847588ec5143230fc51e8f6d07922eec5ac84f112822fd48588f1d1ab618046368cad1cd62dc4868852a9e573db41e486ed1e561bb42538a3d1eda0f245fd8d7b1e353cae7908ec5128242c46ad51079bfa2eec6a48f87180e354c7b68b591d9a407c791910719023cac7668d53180e407c791887b146e04ac7f94f2b9e56408458e8e1b22b20c02810cf2b14be2eec5ac8c811432329c7b683c91a6634e42e58d8f1a4213c48108f2b17762d646408ac71b4639046038f6d079234cc69c85cb1b1e43d46318a8f18c63b146d987d520c12a3e8aa8a8f1c0143d669f8f931976380470d8a8f18c243d2810ccad16e231a472090211c36318463190f4a04339ac36e852b19e6408415590dd1b8e1dac78f51079d9a354c603901f1e4621ec6fe8bbb1a923e1c5498f29220e35742378fb5060237947094d5d9aba3b346a98c07203e3c8c43d8a5f15263db458e8e7918f23ed48b590151fd6318c59b8a191eda0f246998bbb16b213c47628d51132a35348198abd19593fae8aa8feb204539e67b68ecd1aa6301c80f8f231aba2c74883887b152639e460c8c6118c643d47d74e79943237bc6038f6d079234cc69c85cb1b1e2a3c7008cbb22aa3e4c70d916b1d8a354469f8995166e39e2720d16b1c353cae52f8bbb16b23204653887b180e3c5c78c8a151aa63db41e48d331a72172c6c78d211f2a3afc6fe8d491d9a407c4e38f211e023ac476282e11c36218c79581a3029235647208b3719322b4c6c18f2720963c844e38f6d079234cc69c85cb1b1e34847ca8ebf16162c248318f4f1b6216ac1778bab0ed610bc87d8e81222e3542825d0dd0ed6412c6038f191eda445c58e504ba0c242dc6368d151ab627ec5fc904a9b673c5c78c8f6d07922eec5ac84f118da31a46ad8cad1efb003c5ff904aa02b3db41e48d331a72172c6c78dc71a7e10bc80a50f595263db41e48d331a72172c8b58bf71f2e43d46774b1d8792325425386ed0fde35ac6ad8deb17f220cc6138e1b10c62c72547cdef177637f459c876b216e41f273ccd4d151e39e26aed1071aba45641804d5d9d9a354c603901f1c363c8a883ca191bde3b346a98c07203e3c8c52f8a151eda0f246998d390b96363c6908f951d7e271c7908f011d8a3ac48838a151d622eec7908ec51d9a354c7b683c91a6634e42e58d8f1a423e5475f8f01138e28646f78c0716b213c42538d5d1bde2dc47be846b20413df66f789c718d226542538ecd1aa63db41e48d331a72172c6c78d211f2a3afc7808a190b1614ac78f8e6b1ab2306481f4d5d995a2af46ae8f2b1cd6356436e8cf321f5441e6a8910716b62dc46348f7d1b660b8452f8f6d079234cc69c85cb1b1e348464686fd0ed6364486e88c517a60e6486b4db39b66437459c9033192a386c83c8a1aa20f28547588bbb1e423b146038f1916b213c46d18cad157a357488b87d520c136ce43d8a93146e096423791451b663ed288bcf211d8a3db41e48c950dda356c5fc9116a0c328646f78dfd177639ac36e8f7919e622c47578ba720fa2dbc83590609d633b346a98f6d079234cc69c85cb1b1e34847ca8ebf1e02271c6318f2b1ab13df683182ab1f99354e7b683c91a6634e42e58d8f1a42292c6a94f2989e22eec5ac8dc1180e407c87681490f9a3d847aa8f291efa3dfc7588abd1e4e0454883859905da3c2c5dd8abd1bfa3524603901f1e4e166408a8a811f0e2a4c7b683c91a6634e42e58d8f1a423e5475f8ecd203a301c80f8f2705da166408a8c29152629cc53b8a6d03c22ac47068962a03b3c8c80e84f117762d6455e8cad1bfa352455d8d1518de2a246038bfb186e03fc78d4c3788d630da80ecf01072e008a758d0ed06023d842788bbb16b237046fe8d491f0e301c80f8eb1203a29d443d81491e523d845dd8dfd1a923e1c5768c6f0b320bb47858c9914ee36d2576cbbb1bfa41f280ecb5b1b063c9c80e8aed186a325c58c91591476325c52f83011bca3db41e48fe117762d6485f8f6d079234cc7628d511ab62b844ca83bb1dfa02b46c88763112e41d46668eae9dfb0eec4ca8ae110f630a46038a15186237f45dd8d49154e388468a8efd16de2efc4988dfe9fc335f47f091552046337468b8d31132a) (ReplayFast.packedGroup 6 0x129c68180891f0d2af65dd8d2d1bde28646fe8ba320fa2dbc7564efb977634b46f78a191bfa3bea5add0df1a1d3bee7358c6b20f934b686f8d0f1a5a1cfc37f8efb138e300c2788bbb16b237045ad8cad186a2af46198d53185e2fdc812866313ae023c7838f051cb63d9460b91410c5a0b6a812cbbb09e22d646e08b5b195a3bec4e38d2d065211f48128c2f0dfe30d46fe8d491f0e37fc76f913107422f8a898cd2d17763bec2788b591b822d6c65689c7065211f48128dfd1a923e1c6ff8bf7185e3b7c89890bf1e2e1cfc51d8c03186a30cc6a98f6d079234cc766901f1aa23e146aa84331b32249c6d48f5b221e3fa27c2cf6d079234cc69c85cb1b1e134c2e78f849dbf2eec77d84f116b237045ad8cad138e34b4194847d204a37fc5fb8f17138a28ec6a98f6d079234cc69c85cb1b1e3b3480f82bb07f635546a884d30b9e3b7c5f58d3f1f2632ec7008e131e6618043198eee9bff3b144e38f6d079234cc6fe8bbb1a92320c290800f06de35446ad8d1515c20eec5b78bbf1bfd443e8878c7905b63bc428e8ee6a21f2b8486f8f6d079234cc8878fa31c0135567b683c91a6635445dd8ec51bfa356c1dd8d5520f940967b683c91a6637f45dd8d49191a40947c389951aa20e8429083fb1ca9409661a8abd1aa6198c4eb808f1e0a45047274f179a5a053c2788bbb16b238846e04e879bfa2eec5e44d2d9a5a3bec4e390df1eda0f246998f1b1d0e13c45dd8b591b822d6c6568efb138e3c5c6fe8d49204a3e1c7b683c91a6635bc7628d5b1aa2134c1dd8d5520f935be86f8d0e9d0f32ac7cb4f7d9abe39ca78dcbf71476148478d4f8380ee2ca2696c4f117762d646e08b5b195a2af477d89c703f634b47108f83117222d46fe8d491a2a300c6198a3b185a31f478b90251f0e30d486f8d531eda0f246998ecd203e3df46ad8e871ade297c791860117f63bbc7928fe518fe45942148e5d192a3e8c6878de11aa235546618e769adf2eec6fe8d4909e22d646e08b5b195a2af477d89c703f634b468a90251f0e3db41e48d33177e3a1c81191631aa22b841dd8d6e9efb437c7628d0e9e2f3c5c78c8f7c9d0f37f45dd8d4909e22d646e08b5b195a2af477d89c703f634b468a8bbf1c423e0c2f98b6f185a40947c38d531d9a407c52e8c4701ee3c8c51d90df1eda0f246998d0f22c62fdc6e68d511e3632545708e869aab34cc7628d511ab626546aa4be39cba2ad472b5025957a409277dd0df1e113f5e7eb8efa96b7437c7848bbb16b62f8c7b683c91a663ca47ae8d511b2a336c4e28c9d21be37f46a48dbb1b123e8c70091271f0e265478f8be10b1536267b683c91a663ca40fd90df19563e5a6ddcf6d079234cc79481fb21be36ec5dd8b5b17c63db41e48d331e523d746a8844d1672271c51d8d9518963b1466d847d193a2dc463390df1aa637f46a48ecd203e13c471e8d8918f22a0c6ad8f8717fe23c443784a5223a411422c80731c0e3cca6ddccab1f2d36565dd8dfd20f944c651d873f138a354c766901f1c263b7c09286331e65336e5dd8b5b1bfa352466d8f8711e23c6479481fb193a2f8c86f8f6d079234cc7848cab1f46343c4e38f971d8a354488e8d5b011e44c4700844d1b1144c686f8f6d079234cc6558d171aa63b3480f913111d2449c6dd8d949b13134c59b8b71170a2e0c6fe8f1d19e20d8c67f8f3d05de362471582dd024e2da278ecaef2259336e5ad8be321be3db41e48d3319b6314c62a8f091a1e3b1478e8d5099b72eec5ac90bf1e5207ec64e8b5b17c62dc47b683c91a663d746a8899519b53ca65dd8b5b17c62dc486f8f6d079234cc6fe8d4916b23ca45448abb1a2a31bc7848cab1a1e271c68b8ec51aa22b848958f7f22a544ae5dd8b5b1bfa352437f912b029e38845dd8b5b17c63db41e48d3321be343c6a88ae116e22d6485f8995180e336a895d12b1f0d34267cf889a9e533ca45dd8b5b17c62dc486f8f6d079234cc6fe8d4916b23c246558d0f138e345c7628d5114762b846968d151efe31bc8a9cf87217e2fdc8a98f1b1ab6320c42f8fba9eff2d6c4788d531d9a407c895808f07ae3dfc8a087a11a12365479187e920893c764e38bf715c22dc451d8f6d0792454c78d8d5b10be0eec7434f2997762d6c6fe8d490dfe3ca48958f86a24f437c78489c714763db41e48d331956345c54a88e91c0a392a6c8cf6d079211340358e011b223814893512b91e244aa7aed0df1a1d3ca686f8d0f029e2d6c5f18f6d079234cc6a88f291eba301a794cbbb16b62f8c7b683c91a6635444ca8ae116b242fc5b88f2919b5301e62a8bbb132a2d6485f8b7121be3db41e48d3319563e5c78f858b08d63f7a66dd0df1eda0f246998f0919563e5c59b8cda9e53053c7104d479aa23e5c6be8cdc94db393c5368e62a1bf437c6a38f29180e354c766901f1e3a3d8404e8d4717762d6479490c3180e2a4c6fe8d49203e21ec15790971e520abc43d8a5f013a351c8768def14322eec5ac90c31eda0f246998d390b96363c6908a75208a18a45b88c951c9a385464685991e16328c6e786dd0a5633cc8788e0316720fc486e50979b063c9c84b8be5182a306c61d8d151cc229cc83d4e619a8e43b46f78a1917762d6479490c31c9a3984646840f192a411c2c5852b21823aba78ecf23147a090c5fa8f1ca1bf2eec5ac8f292186)))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc6bf8547077634fc6958b3514822232744cd75169e0f246998d390b96363c5c28b8b1be208a45068f931a062bdc8178cbb18ca2c045fb90291c8638047448e1b10c62df48ae8d0b184235f46778b5d1d8a2ce45e88d5b2152312462f8c4718b93a26506902f1f2635d465d8e011c862bdc6818b4f079234cc69c8e8917ee2e145c58df114763b746419029213a2c045a783c916f608fc59a90ab0976343c7628d5b218e311c6bc893d111a2c146a78d6aa1572d3c1e48d331aa2343a744cdc3180345746bf91029ad738a45788e7496fb2fdc5a783c91a662e145c58df1133a08a45be8b7b10c6309c4b18125213a28ec8148a71192a2d746a88d6b1802356c7dc8d7d1d12329c855910318c6384285acb85171637c44ce90b519f535e68638c471af128d635e85791f81431e5c28b8b1be208a464a85931b9a30bc86d4d7598ea2e145c58df11aea431c5a783c91a662e145c58df11a2e28d48048caaa18f283456f902e946b35d45a783c91a6634e42e58d8f1a422e145c58df10e023f545fa8a350c663ba48638a95176d35d65c28b8b1be21c042a48d751d1a28dc5914e8d969e0f246998d390b96363c5db4d7594a629245288d75169e0f246998d390b96363c6908f951d7e2e145c58df10e022bec5bd8b7f141a3e4c57b8f011976311c8a78e131c86320c49e8e8d111a2d5c6be915c9aeb2e145c58df10e0235d47628d7d21a6337469e8d171446374c882915c9ba735d47628d7d21a6337468b8d3d18ea2e145c58adf1be1288e2a486331a0535d65a783c91a6634e42e58d8f1a422e145c58df104521c046ad8d75138e2fe48178bab1536309c2e989630346288c6e98bd4a05f2d3c1e48d33205d35d65a783c91aea356a5b3cbff14662d9a6bacb851716426c6f84d7996f62dfc6ba8d789d132dec5bf852b198235e42658e88a11b434c66e8b95211935665a783c91a6634e42e58d8f1ab139ee1d0836501ba245461c847717c536c61d08c2d0d7a3f02817cd390b96363c6908f951d7e271c6b6902e97572d3c1e48d3319563e8c68b8acea0af271c700905722b643745d58b0b1b61333e6148a9b1cce29ac66751359e9e298c86e91351ccd42ae5c28b8b21b642ac73d516f970e2e34656ccb11959367e7c38d9f169a3522767cadd15b631947674e099c1245ba5f5cd2d133a369c5d88bc71961349624e8ea8965741b48038b2b179936ce69c85ca948b2e0c5c58cb496b32dcc33b8e02a0d722c48355177a2ee2d625f3cbe716b12bee57d8b589cf739ec5ac50a3a1462d6286dd0db16b142fe85f8b58a187430c5ac50b5a16a2d626c6cd8d16b132b66568b589b07360c5ac5005a00a2d626e0cdc116b135160448d4496f331a45bc846b1f99399e6148a9b1f6d411631490450fd2399a874c60121d132f6341855d197a2b12874cc3521d130ce5808f10957b34b438089c71f2636b465d8abc96b31b045ac4b5d942a2a5c5ae4fab86122f72674ca3711d2392a7e2c93d1f89287650e8ce922aa3eaa671c0771f3929ae5358fb6a05f3c04806902e94d729ac7d74bdb99c62f6a6bac4cb1d11459e4e38ae91a162cd455ece131c0136467c98cbb1c872e5472150c7946a07547254dc5946e09646e24fb198ca2bfc5b9917319b1386e696899d1c352a46696815515223ec28b1cd2d133a2a4c61389411dd22b347db4b5b98c2046c7364d7f9a5a05545488b5c95eb2c445878c4095f32be457a8f10a00f2a9c5da8b4d169e401c6bf5177994a0aec5f34b719eda08a415d8c2f17f204926d1c8111c05427e84f8d409df72b6c56e8ecea13f38846934f099852009c556513d96ea1f547ef913c969f2d3c865caa717692f9e5fc8be69fbf31bc2358fde95832a9c5da4a0d941a3e4c65d8acea0af271c5888b0f20ad3ffe7c98d071ffd43665da8b4f1afe2d3457d8cf9179a43646d34bb59ea62ed45ac907d15822b0c5c38b8d219535ee3578f5316b241f45c38b8d154e2bec5da517d9a5a26748be4c019802311c6bd8edca1bf0fdc7014d2d9a5a37bc50c90df1eda0f246998d391e12370c84f8efb1b462dc470191771776427c77d8d2d1bde28646d18b711c06437c78489c71eda0f246998cab1a2e3e8c5ad8ec51bfa35245488c2b22c635448638d91132a3e1a8bbd17722062ba436f85d521e1427e86f8f09138e3db41e48d331956345c7d18d391b862a3459c8b371c02440c61590c71c26427c6814da397762d646d190df1e123db41e48d331a72370c6968def143237f477d8abd22ce35d45dd8b591b463bec55e916709e232b461990df1e12271c5fb8a3b18062d6c7628d2d1aa63db41e48d331bfa352461591631aa2291460d8c6d18d636cc6ad8d15029e27ec6928beb1fad291655e8bbb1a5a37bc50c8dfd1cda1b7483e8b6f213135d68818ae91aea1b747368c6b20f9459e86f8f09138e2fdc51d8f6d079234cc69c8dc316b63b145dd8d2d1bde28646fe8d4918aa31848bb8d0d22c6459c6a88c83001e0dbc6ad8d150b262dbc7d08a449df7437c78489c717ee28ec7b683c91a6634e46e18bbb1a5a28646fe8d490b163bec62a8c6122ee34348b38c8306de34545b78f9c9df7226c69a82ef19fe437c78489c717ee2eec7b683c91a6632ac68b8d391b862d6c6968a191bfa35245748efb220632545488c2b22c62a946a88dcd024a) (ReplayFast.packedGroup 6 0x345a7cfcf6d1c7a366c6be913f19ba345a71ecd7d22b92b86744916f15c23522848d0bf212137d643d8df49b37271c6cd4d8d9d122ec46c68e8917622b1c71e90da9b1b36345c38d489e8b3d1467f833d166e312c6538b731f3a3e7c2c5914d16c643ec33b816d1da631445748c431f4d3f3e6378f9b06363f3a5cbca4f14aa3fe2561c81115862d3467c8e89224241b487090071b4e32cc6538b6f169a321c5e68a45172e32c47cd82ed1b3a188c69b4d9d982618e41d08dd89e13304c61a8f089f9733c45798e2c9a232cdc19e8b7718920bbc2c58cff1f4e314462a8f51135e3e72737cc131bb239bc64a8c1b1a21407e5db8d02969b2d347d54c8b97762fdc6454c779eda28cc4bb8bfb18ed399e85f84d71ccd3c7655390d89c7b2e346a44fc59602311c7e24e0590662f0a619cc651fba2dcc6194ced97fe33b268ecec91ed937c663586af17812b865068da697df1b746798dd6941b29146584ecd9ad2363c690905e9b07271c6c88d8f1a7d304e1b28f6c9433248c7b64d538c2a3db2567c2911ed937063b78f6c9bdf114c7b64f4981ba3db285fc99d1ed938be33c8f6c98fb1f647b6515f82aa3db25ddc2291ed937f63808f6c9a5b3e4c6c88fff19763d9c7004f6d9eda0f246998d390b96363c6968dfd177635242788b7322be0bbc63e8e2f217e3e1c7a48def1b822b3c6a98a19182638ac5cf8d829aa73db41e48d331a72172c6c78d211f2a3afc6a98ecd141a3db41e48d331a72172c6c78d2d176d28365068f01159e3d246f78dfd1776352485f8f871eda0f246998d390b96363c6968c7d1c5e457c4bc82ef16e63e4c6c88cbb17de35f46e18d5115c238ac5e88b9f1892134c6c18df11a3a38147008aff1c7a3c7463c8cf1203e29fc7e54bef9a5a4572702ce051536407a567c4f11e9237bc6e08ca71bfa2eec6a490bf1f0e3db41e48d3302a219dc567867702a213c47a48def1b82329c6fe8bbb1a9242fc7c38f6d079234cc69c85cb1b1e34847ca8ebf1afa370c6a88bef074218e42908d9d138e333c82b4acfa1a633747008d171c0a2b3c601903d1e9237bc6fe8bbb1a9242fc7c3852117dd40f66a88d0f186230a454d903d1f6d3d267448dfd1776352485f8f871eda0f246998d390b96363c6968c7d1c5e457c1778b731a423e5475f8d531d9a3d247568dfd1776352485f8f8718fa3db41e48d331d0e28646a34ead9c063ab42ea83f7176e342c5e88a0d1b2233747808d7d1aa214845f7903720921b7c76a90f1130637c285fcf6d079234cc69c85cb1b1e34b463e8e2f22be0bbc5b990bf0faa380c7438bd098fb31f48b64a19943234b46fe8bbb1a922fbc0d38f5f1a293d268af82ef16e62b840a88e02a07b12cc81e901f1e9140f625981491a5a3b3481e515f9eda0f246998d390b96363c696915f176e36428afd15f1bfa2eec554907ca2bf271c7b683c91a6634b48af8f6d079234cc69c85cb1b1e34b465d8bb71f25457e8af91511956342a8afcdfd1776352468a8c4b22be271c6638f6d079234cc69c85cb1b1e380457f8b390cee3d9c5c08b3915fe33fc5b98e8722fe2ba25c0cb81142a34fc8818d071afa3e1c78d8d5097033db41e48d331bfa2eec6a48d0f1956354468b8d071f0e3c6e2078f1aa2db3db41e48d331a72172c6c78d2d1a162f4450a8caa9e37148478d8947065245b472a515f9a5a3db41e48d331a72172c6c7915f19762edc7c94a15942a35d28afccc722be34b40a88b731eda0f246998d390b96363c7008aff1672173c714915d170231946e18b5d2185457e69689c71eda0f246998d0b22a232aa861cf6d079234cc69c85cb1b1e34b45e88c491ea1407e51d8d531d9a407c861915f128615347f78bfb1c0e3bb404e8f551ded3fbe7f78f330c52120472691391f69457e8618c311476300c6968ecd22be3ed47db8481181a3b944bb8eeb1dde3f8c5454fef8292044477bce4d15b23ed2772ca3b180634b46a98ecd203e3ccc7728fef1ded2fbe2788bef1b813eae5538bb4969f30bc04780fd05b52e062418bb720693a267448b81169e0f246998d39138e3eac6e18cab1f2e35fc7de4e899d122fd45c08b4f079234cc69c8b85171637c40aa8229211a35646e18c2b128241047d58963145240ba7d5ce8917ea28e45c28b8b1be23b744a0878f1dd135d66128a9719f92e067448b81149235d45a783c91a6634e42e58d8f1a423e5475f8b85171637c47d58b81169e0f246998d390b96363c6a58dfb176e390a7d5d057176e2b7a6a5cb3517022bfc5c28b8b1be23a246a28d4b17ea28f44e3823f1dba1e3c8758c791f561b5c4ff80131e7633046af8f8d1afa45725c0ce89170242d46a54b819d122fd45c08ec5149235d45a783c91a6634e45c28b8b1be22dfc51e8cad1956370c5d58fa31a2e423476e8ec9205238046d68c831aa2356c59a8483214e0eec2a38fed13fd32b65fa8b85171637c44ce8cac9f1b3b147448b4f079234cc5c28b8b1be23b248148f8d1aa132b64a08c271526458c6a18cac97032e145c58df1133a35f46878b8121a625046138a931bbe2fd46a18a3922c632b285acb85171635146f84e899d12345c5a783c91a6632ac7448d1719ba35f47628b4f079234cc69c85cb1b1e2edc6ba8d21170a2e2c6f88b7f1c3642d47ea8bd51ff2352c84e90291c0241441848d511ab6)) (q (ReplayFast.packedGroup 6 0x370c8818d7f22b92c465ae8b0715ee2c446c889c71f2632ec6758e011ffe2f6c7648d5097b72bfc6c88483160e2bdc52f8add15b640442e78be919221b5c4ff8f3b1982413c82d911f21f2356c1e48bcd11ae37f47054ceb9b22271c5ae8b0719d62bda588cd91138e22dc68e8d50a1bf36444e38b0715ee2fec51c8a5f184e416c54991631a862b82717d0e9178e009c8b78d489813009c57050538d420b2c7514f9f969a33e25aecdad1a72172c6c78b5d1f2e32ac70d8bd096bb34e45ae8dc31afe4572657cf931b5a32ec6c889c71c022af465790531f3d2b2e6168c291f3d308e6118429006e376472e8acb181238bc5704f9b96de0bbc86f8f9aa1bb43745888b0f17b5437686e8b0b16122f6a60ec8f11bb134b67c98cbb1c022bfc696516197de1bb43f784a7151a45845f78c1d1a4235046938bf10a0e307c5484c1d96721bb42538c950fda307437684a70faa1fb46c190291aad30765bc8c1d1aae003c8aa8bbb179930766d08d50a2c3271c6c891611b1e2fc45d085cb183a34e469b8d331aae2f0c4fb9070a2c3458469f4e6d9a6e172a8aacbff22a92fbe5f786ed0fde129c64a8aa918d62d2c3ea8b730fda3b146308e6d16b6328c86c913d1fa62de459c8b371e6a3ce46648f3d19e63e846e5854b16d2360c6998d57178640a44e38baf15ea3f0c71380431d4e32643688c929f7f172c6c78d20a07f309481f4d839a7235442e58da1175e360c7b687e301ba055435e85791f7e3f045468c19216e32547974bef8dda129c64a8c6b0faa2dcc3f68ec5169a1b74003852b035e3de45f78cf31f423d2c7ef8f4111622a3459c8b371b96320c3b18ba706363aa463c9063138e35c481489c69ae335c46ab8d391aa2172c2e38edb03e239246c78fff0af234fa831caf520c63a4a8aac4331b493b1627b902297c71c843cc90d8987b2d3452a8cf9200630f26bdc4f72032162c6bd4e4ba0da271c4748a95146728cc4688e4a9e932ffc61c8e5e998b2efc6624dfd9022408a869c33d2045287e3c69086a19700ac865514b938e2fec54a914aa0932ed482490069443271c6208a21143e134c69b85cb1aa234cc1e48d8f1a4208fc70090d3172e370c6b48a93184e386c7fc91631282350c5704c41938e28ec6204bf59c02386c7fc4c41938e2fdc76e4d7b96e605446bd8e02975f271c0318baf188128f670d8fd5147a2fd48b14e89a00e2fac0138a44999f386c87789411ff12eee5cb8d531c012d3e5dd8b4e9aeb457c6ba4a35a2be28d25b3cb671ed939ee73d8f6c9b63457c6d850bfa17e333a89ad0bf22692fae7448beaa08b28648224a6d943229b2535d0bf14d545166fe91449b8b37f46e24b9b97363db28b3cdfd22cd35166a28f6c99d337f46744c1398263d245f1505da17e417256fcadf1ed937ae6f58ec496a742fc5a94bc7a17e2f1a61ed0bf187932de65b8f6c959f35f45ab8f6c945f28bc7b650e19d124382879d0f31ed94476567911c9fb33f647b64ec99d923db267dd0bf19f53dde7448f7699d733ac7b65009a0123db2829d0531ed93d1e85f8f46a297452c7b65161a2be4582840d0811ed941366fe904c9c2737f47094d1b9bfa346a89fd13f1ed9354e8a78f6ca287450c7b64edb9bfa3b6a593d0bf164d400e74490029b4342747b65071977641c2680d0bf1a01429685f90a4a0cf419c7b650879bfa421a892d1251ed936f66de8f6ca23f447c7b651219d124482849cbbb21253b0e7618f6ca137426c7b650efa17e43ba87cd0f91ed932d67448cb49dbb3b747b65029a0523db2815d02b1ed93ba67748f6c9ae335c47624d5b9ab63b126a1d0bf1a853b5e7448ed69e833a247a04f159d123c526dcce891b712d7e7448b5e9c43457c7104e2f9c5e36826a8cd511af9369e7448da6a0872eec8214dcd97763732809ca1920253c0e7818f6c9deb3bd47b64bb19d122ec267ed15f19f92ab66098aac9bb7457c6ed4da5959e36926b9ca191ae5324e6a98c929d6f2b3c75b4c7d98fa008a50ecbbb12c537d68af8fc09f5b457c7df4fb9a17e3ee27dbd0bf1f6d3ed685f8fb49d2f37f474b4fb3a2be3eca7d7d0bf1f5d37be6f784d89bb3304c6ec4d3d977604926e0cbbb05b5399650c8e649cc728647314e5f959e397a711cacf1c4539766098e5c9cb33d2472c4e579e92395a72acf491ca9394e7a48e529ca337047284e4f9432393a725cdfd1c9539267a48e489c6f370471b4e359b8238d25bacb75204529665cb8a58a0472a9c5da50e99d123db46528beb148a009c8744bdd98f22f72622cfdd188938f60158fcb15d20be462a8f9c9b3733446af8fcb89a63f2a6cccacf181e30346cc4f9f9b86440a687cceb1ed93b167628d7d9afa434c6878f9f1c01343e6878d7d1b3638f421784a3204538f661390bf1eda38f454990d31a7a28ec6cd8c791f5a350c6fa8bfb196e3ba47c3860115c1366e6878d7d180242fc71e8a931b3628748aa8f9f1c0235f48a690230906297c5fb8aff1476312459a823f1d3a27fc8bd8bd91d1232d466e916322152f665ec8b6d19ba314468b8dd120b606047454bd99d123db485f8aff166a120c11f8e9d1baa16ac624917b0dae309c52f8bd91a92337468b8af720b632dc8758fb71f0e325c65383091a493cc60098cd118922dcc5e48f3122e545366be8e3d160e343c70d8dad19ba) (ReplayFast.packedGroup 6 0x3514836515d879234cc69c4c9b9a423e526d9cdb31a4132be6918e0099eb3b145b98cf51cd60fdc2958f9d2045345e68b8d909b6736cc6c74edd9aae35425bbcaff0cee3d9a889cb77222536466c889c717ee28ec76e8caf1b22271c64d8da11a6e45748088f771b22271c0078d571a660f241b78bb5177e1e3c6418a3b17ee416c6138a1d1dd2340c53890d31f723d14594515d9b864572808cc9b1b22271c6578da11a6e172c6c790111b8635d45e85011a2ba326e64d8f771a660f248088bb51b220dbc4e35011a0223ddc69983c91ad2437c65790451a6e370c61d906d1f2632ec6c889c71afe440c64d8e1320222d3467c8d911a0e3822709ce011c26288c8a58d02993736444e38bf714763b72704c23f166a44843b58b6f21a63822822cd911b42271a61dd0111eee34cc1e48d6921be32bc6c889c71b4234dc6e18c3b20223ddc69983c91ad23e4c6a28d0301fa41146c68cbb21be32bc6c889c71b4234dc6e18cdd1936392c7008af71892318c59a8aa7176a276c8b38c330dbd30ee6bf9102995f3ddc69983c9195e408a88ed11d1aad2aee55d8c3b0cc63c0a822cb4d190e023c57088f1208932be7bb8caf15be34cc1e48d0720da36442e78c79202235a44e384bb1b7a340c57b8b1f16362fdc5ae8d57001e447425281091b1a36646c58dc10d1e38125aecb77177e42645ae4dbd97f636f256fcd91138e2b7c7bb8caf1f0e3e4c65d8e0114922bdc58f8b1b1b22271c808909b159e2d746ab4f879b223e1c52f8abc9f0f340c52e8f86995f054465790351eee32146c89029138d32166ab88111b2229746818c85160e2af44988d910b9e44647164c859a66321409387b517722f0c05688a7010238dc2cd8e50995f40d47bb8caf223239cc4f981d51602188c5bb90111a660f246b48b4d19f23e4c65d8d91138e354c7008df119da355c623893d177e3f145828f6f1ee6414c5b54e738c46297468190111a660f246b48d911ce632544088e2d190a049c3da8bb91786020471a8ab31066324a71ac081192a394471a8a6f14d2243c6498e65016e41b42538d8c9ce7188c7398d909be3188c3578df11c5a07245788ea299db363415d8ceca23336444e382f92232426c6ab4caf960e3ddc7c98cbb1b22271c26985cf205238046578d57177e35f47b6893d188e29746818d91138e404484e914f16ae34dc6419156a06b364481a8b2f1baa2fa47c34e7390222baa5f4c5cf09062fa2597caf7206a3ddc69983c91f2632ec6c88b2f206a297c6c889c715be204481a8e7301ae41cc0098d5f1b22173c446829b138e2bdc5fd8f771a660f24808862317c2413c5758bcd1aae3254139800f1b492cbe4ff8b2f18ee38042e7848309763a8a597d0351b223e1c2e7848301ae3a8e7518b2f1d3d3e1e6c889c7206a297c56f4e739eee34cc1e48af71a8a41b263bd06d18ee271a5aecbbf1262455a7bbd0111eee35a41e48b5d1f2632ec6c889c715ba2b6c6d08d5109a639cc7c388b7228636444e38f931b4235447bb8e731f0e22dc5ae8d3919762c1c580913f18ca36442698d07166a2bf45b689fea27f380455e913ea28740d457b91431c023ffc59a8aff09062b1464886d713fe004c79d8cc116da33448278c5115d2356c64e802b1fb23452739cb5d1b22271c7c98da11aa2134c5fb90111eee35a469c85cb197639cc6d6903501fa31945808e291b22271c843913e9c53380425d8e2918a6315460c8c5f1a1a0f2464a89d5021237ac6ad87b5054224f473a8d4f22ad34366e0851d1a1a33bc6e18e1b1a1544fe8048dc322b93dde6c889c71eee36444e38d391f2632ec89f8b5d1b22134c8a888b71a7231d46838b3515fe34b436b89ff0026375479d8cc119a2357c854904f16da31447678ae9193a432c1e48d5b10ea341c45b8d8d17b6370c8ae8d0d0576308a89fce01227e40246e1915c9eef36846a84b6d966a134c6248b6d1eed421e6c889c7147631dc4748a1f1a0545468a88e731b5a36444e38a3b1f2632ec8438b5d1ce640d45808c651b5a34e42e58d91138e2fdc6d08d511c52317c6318d8d169e14746778d0d1a16437c6e150879c021e3447490871a1640246554e2989762cd411f8c491c522bc45778fa90dbe0d8c67f8fdd16da10f47888b770d0e3fdc6dc4e2989762cd411f8c491c5242bc4ff81c91ffa20045b68b5e9ce72c1c6a28af6a2a32d748a88cab1ce62bcc6858abd1b212bce81a8b351b2208fc4e38da11aa22bcc5778f7d189230ca7bec6df1efa33c2579cb3518923ec27bec02b204d39ce7398d91166a08fc4e38da11aa22b1425d801319a232f48134e7394be364456f89c6997b2ddc6e6c6231c7945465ae9151192a37328a8cc491f2632ec6c889c721be45446d08e011aa21a0c59a84bb0aba32f425d8fb118662bc417c8e72997b40d45628cbd00262bcc7be50dfa1be386c6d6505b90c6416a6e6cc271b22271c5fb8dcd20b6410a5aecd91138e2d745838a5f15ee28e45fd8f9719d632546c889c716ba2c1c57b8bfb14be34e46158d3d20b6370c6004f979f2e32ac76e878f20b63ba2675cd91138e2d745838af719d634746a84ceb96ba33ac58884bb1b22173c24189c7160e2bdc5fd8a391dba320c3c78ee918f22fa40098d5f15d63514408902699d73e4c65d8e0116ba2c1c57b8d912286271a588cd391622))) (q (q (ReplayFast.packedGroup 6 0x3e7c8709007214641b46438ae1191a2d4c6c88f9f169a438480390a320da321c5228c8d17d62edc6c785cb194e399c6b48ae122422f348328d3702a237f46b64b5396a605ac6804c8d9f3e43848038d69169a428c8368c8715c22f3464690231a2e36445d09121176e388469f8b371892419466e8dc31a6e05446fe8b7518ce428c8368ac31ea235b451f8a1f1916388e6a28fd4991b345c6c88b4d21c2401c851906d190e29146538cdd191a23a47118d171b22419466e8c9d21a637f469b85cb1b862b2c6c790a51a7e13fc54b8dd915ae4242711d1210a9a219c7118d9121c2401c5ba912118ce428c8368ca720ca30a45f58bb71b1e172c69b8d9d186229ec54b8d011dea29ac51782431fce43247ea4d9d96a6312459b902317c22b0c31186df1ea238f457f91349c472e846e18bb71ada38845a94d6da0ca34dc7ca8ebf16ea319c6248b3720462f8456186230dbe3d4471e8aff1ad944866908d41178e2e826b6cd6d21b9428e85191211f3d4196832840f20da388c8518d9c9c47388c7628c091b4239ea711ce23186a363c2e58d3920ca07c45dc840f20da32347578b730b16388c6718ac09d5f3abc3b1902315522dbc5df80770a8e3eec86c4ce3977e338a711d065081e41b461a8d8f0b9634e46ab8e231b3a30246588ac91e3a2afc6798b78957f30d46c785cb1a72355c7118cb1157e32945648f1d169630d46c785cb1a72355c63c8a3b1c4630247628d9d1d964194207906d191a2e845648ad51e3a45845468b26a2c3380c6798b78969730247628d9d1d964194207906d191a2d2c701902308d6458473f4cb1986a363c2e58d391aae388c7cf8da7147630247628d9d1d9635a483281f11772103c8368ae119622b343b18dca9477364461a8d8f0b9634e46ab8e2318123b146ce8ecb1ad24194207906d191a2d2c5d090f3179a28ec5708b7918f233cc6808e031d762a348ae4a3b986a363c2e58d391aae43cc832840f20da32345a58ecb1b3a30245e68ec5194a11ac5bc8e7f19e6380c8b090229c4741942318aa3153e39ec7118a3b17fe2e6a652cc09194a2f347659065081e41b437c846b1655419661a8ba11b1e172c69c90651ad241645638ae11fbe36648328c09158e2f346348ec51b3a3b2c3178fcd1726408a6cccd57122a15542528d991c4635cc7318a6d148e090c56c80f31f5e323c5438a850a5237bc5188a5a958f41648328c091d8a367461a8d8f0b9634e456390f31e3a355c629902320ca302461a8d8f0b9634e482c90f31aae31b45638f1d1d8a3b2c7bc8ba698a741b455d8663176a314c5c986dc98a72e8403b8b93053622346298c9502d6393a629cc6d1cd6373c62988811ac13de62c580771f3941668328c091d8a3b2c7cf8c351742400c8368fdf158e3c7482c8c6b174e162c56680771f392e9e6048c6b1d8a36747658b4b1b962e9c5d18dd722c2373c36e8f7920d63e82566cc351b1e172c69c8d5718122b1c78e8ec51b3a34cc44d8d35159a32540c28dcf11022f0a566cc351b1e172c69c8d57122a2b345fc8da49fbf41b48328c09179a31a46b48ae11d8a36747658c3516962e8482c87d51fbe11ac89e86f90a562a348b08e7f1cd631e460c8d42981335a461a8ba1200e30248038c35174239641fd8f089cb335a480383a115c20bb41fd8dd8981306246044d9d9ad23e7c5a68ca721c24484803906d190e2b841768d9ca0cb368473dcc3516962e847fa8d751a4d2d2e8118b4b200e2aa48698c351b1e172c69c8ba1185239ec6ab9065074218e423c8e59156a3762832d06d20ca235c4a490d8a0cb2cdc684cb6f177e01dc6848dd6969730d45d089db18d6318c5548b4b166e2f8c51a9065206e3e6c67a8f4d192a31ec5f7906d081e404c7cf90031caa1e3c0b58e4e9cab39545578e52946b31ac67f8f9a986b36446d08d211f2a3afc4e38d6d149a3c043f18c35192a28d461a8c951b4234848498c13204636c44ed8b371a4236847fa8f9f21c231ac7cd8cff20ca3d3461a89c717de31ea849d09320d928d669f85791cb130d66c88da11a423fd46d8902318d63e7c61a8db1204631ac6908da11fea3e5475f89c71ada29347808f9f146a1af42bc8c191f5a2a3460e4c359a7e318c59b8c1c98272d2c7d54c1da1c233d2849cf951d7e271c6b68a4d1e0235147ea80fd212536c66d08d91200e0e846908f951d7e2d344e38ff51ada35a45268f011b6234fc60e8d211fea3e7c89090071f2a3afc4e38d6d149a3c043f18ac1067a2cdc1fd8c2f227a304c61a8bcc983b41b431c8c8715c20bb460e4a4d949a294c7ea4e599cb2118c72b4c138742304c4f98e589d332e9474c4ed195b62b747684ee99dd23afc7ca8ba11a413ba67748d3307922d345278cf9193632d44a090f89937326c7748d3307922d345278cf91b4e2e0c6588a7f18dd326e64d8ee91a660f245ba8b4d149e33e48908db70b163f7c7a94db799363ba469983c9169a293c67c91211b4e2e0c6588b751d7e3e546908d8f0b9629746db8af5138e2fec8408dd71b9635045468b37193e0454693850718f931be61389411a8542066fe90811a6d2bd6890846b16ea2bd47e68c6f15813ba67748ebe9e072a4c5db4ee99a72172c6c78d211f293ed67db8fb5181e303408a8ae1017a3ba45448f02a2bb04547da4c9b9d7e326c6c785cb22ba) (ReplayFast.packedGroup 6 0x3a2485f50a59b2230f480390cb214a30a46168ba11a7d429685290230c4637f40a88b73187a428c80381fb192a306c7ce858b1c062a347d94c95987a401c0fd8c951cba2adc6fa50a59b22432c69f90a520da30f48038ba119f63aea5e1cce31aad42966c88c3d200e432c8528d910776137464a8c3d200e432c6998d57178630e45f380b7185e2ab472e81fb1a7e35fc0138ba0a14b34e42e58d8f1a7e38845db4d7f9ad230f48038ae103122e82617cc3d185e401a61ecd91187a2e845db90cb1afe34fa61ecd912196419461e90a5169a129c76e8a4d142234dc2e58d8f1a4234fc7ca8ebf207d2d3668b90a515262d3461e87d51d8a2dcc8519065204631ac5bc8d9116e6432c83290991a6e172c6c78d3f184a33f25bcc5ab0dba2de47358dcf1dae31845d28ba31d02372c63c858b22fa40647368ceea07f40fc8148f00a14b35d48524edd8dda129c76e50a59b22432c75d4c3d987a432c6938c25152e33f261ed06d1d8a2dcc8519065187a271c85286e3184e2e5c59c8b590b162fdc7058b3921463b145ac82ef198e2ddc2c590031f3e2c9482f8c331896408a705ce0b0b9e34f46a881091aae338c8114b97a0da42948018f9f172e1b8c7008a9b19d142968368c2702d6364485190cb20ca3edc8528a8d0b9634dc6bd9022987b36447ca8ebf14a241b485190cb20ca29647cf8d69200630f46a28bd517663404570906720562aec60790dd176a429459c8d7b1cd934066c890cb1a023aea61eca591f3e400c6b48a93187a2f541218fb49ac7386c5b790ee9da3358c76850cb9a2e41948658d3719ba370c7e790e91a2e2cdc86990a31546375c7e7889b1a6a0bbc67f8cf320ca432c69b85cb1b1e348466e8dc31aa2318c5bc90371cd629643768bcd1aae40a451e50e9a1d228d45549022a1d3345c66e9065219634dc6e1900718522a4c2e58d8f1a4229647cf8e8921d229ac5ea4fcf9b2241948658d370b96363c5db50cba1963f3c8518aa3116e432c6248b4d197a2dcc59b8dd705de162c6798f431e963d345318f4f0b562a9c5aa8bb50c463e7489e8c5518ae313c78a8fa517323d4457c8c7b1d260ec47868ea917522c0c74c4a1f8a922f5265ecb37154622dc65e90229547345c6c8906d1892337483290a321a62a8c5b98b37143e2cdc8698aa3214641946c78ba10b9634dc7fa8d41204635ec67d9006943f34845db8fcf143e345c7ca8ebf14a22cdc8328f471fea34dc2e58cef18be2ba482690dc943f370c69b90fb02a2162c44d8d5f143e2ba47e58c511889287e7ca8ebf14a2437454a8a3711d2287c5198e229f9f2cdc5b990a319fe0bbc7018fcf20453fd67fa90a321f60bbc59b8b4d1a92400c5538bb5146a35ec89a90069feb35a452c8ff5146a0dbc5dd4aa39a2e36445518b352146312466e9065169a2dcc5ac8b9905de31446328ae91f4e298c3418d370b96370c6c78ecd1a422edc6a49137200643ba551cb35214633fc17790d316b139ae7358c6b20452e6657f86771ea22e6254fca9f15462ffc0078eb699f711e467d4b6f92822f5251acbb5214628d45da8b6f1f36428c824833d1769412659b904908f234248365049966e30a48518fb71a1205ac8364a35a00e276c59b8a35206d2dbe59b8bb516de41948248cff1b9a271c0078c409b9b355c6a881511b993e6e68b8bb519ba41947cd8a131a2e2dbc8518b630b160bbc5468fdd067a188c6bd8cc517c238f47ce90071e9e298c62a8fa70d0632bc8bb8bcd21e6009c6cb8ba11a4634847008b710e5e0aec7618f02995f355c69c8cab0b962a6c6574a139a6e370c5498d9120ca34dc2e58d8f176d3c0e3198bd49f372ed45468b6f067a3e6c781858b1136312c509816d1e22444a781cd171b22428c66e906521f634dc2e58dc31b1e3c0a7cdcbb51f9f0bbc5b7833d21463f3c3ea8f9b1f0643ec8368c6b200e3d248928bcc9fbb2dbc19e8c4b0dbe33fc1778b631fba3e6c0b68f1198ae3c42824c9c7176a2dbc85182ef16c60cf483287d51f0643ec1fb906d1aa244748244a4b99ba345a508cfd51a660f248328e6d14213f565088d390b9528465288d8f1a4129465288a1114963f527c8cee91f21293652685cb201a34cc1e490651a6d29365268d8f1a4140368068cde949b283c52650a3994e428c8368c8d15462a7c52a8be315523eaa52ad00714aa428c8368ca719662e8467d8bbe94ab3d2452a8aa9204529565da8a551aae30e44378e5f181a2ab252acd171b222dbc6fe8a55149e34e465585cb1852399c6c781510c46348452c8b971c022ce42e78aff1bb6407c69f8a931b363edc0098bdc9bb730a454b81fb1bb62adc7374f49953e2a8c8328d511a6e355c2e5886f1e92363c6908ff4977f35048328cb31b1e172c69b8dfd1a72428c8368ca71742399c6468b971c022ce457f902316e6312c5df8f8322be319c7a8515fa2be28645b988110c463e742c581511782031c69983c915522d3465390d912922e7c3cc906d1c56401c59c8b37190e427c5e68a4f14aa2f547fc8c891c0223a45504cb39b222edc6c88c8d1a422e5c52c8cb3214641947258e011c4234fc5108afb21a6312459c8c8d14b2319c5ba867715fe44b45998aef090633c477d8c330dbd2bee57d8b9f21a62ce45a68b730cee2bfc7158f3105de336467f8aef19e132366c88d69169a)) (q (ReplayFast.packedGroup 5 0x3e4486e8d511b42348c85f8ca708f2009c506916f1b3e2cdc6e2900d16ce2b845e490651a1234526d0d0dd1aa236844e350dd9a72172c86e8fd5178e34e42e589c719fe363c6908ccea1bb348c85f8ca71b1e437285fcfd51a72172c85f8d8f1a4133fe653802715c233fc68a4a0d941a369a6bacd391b86292a67fc4d319fd3f567ea8d39149635d46e14fd59faa2b6c69c8a4b1b86329c6d98d639a72172c6c78d211ac52b6e7ea8ca71a72172c56d8add1942363c6558c63166a08fc5db905d19de317c0c08fa90dbe3344787801309063362631cc631a72172c6c789c717ee2eda631cadd15b6329c69c85cb18c632ac6c790e1166a08fc5db905d19de06047d486df19a23c3c009848319b1438665589c721c21fb46cf8cb71a6641347004ccf999e40247004ca19a72172c6c78d3e9fab34e47ea8a4b1b8634e42e58d8f1a42328488a8db296df218c5b75115a22a29645498c271c3643bc6a18bd521f235146548f270bbd367e6cf8aa9204d445670d8b6e9a473e4469c85cb1c02348c8ad9114a1bb3e4469c8a4b1b86348486e8a371aa243ec1778a63143d28de86e82591b8a28dc8a2900d1a1e2f527eacfd51a72172c5d88cd51a72172c6c78d3e97632ec46c78b871a7e3634554907c9b1b363468a833d16b308fc59a8d1116b133564e38cd51b42354266acb3518c6335443a84831da22ba27eacd390b963f546c78bb717ee271a67fcd1121f52fde6558bf7201238027eacfd519fe40ec6a84cff9b42271a81dc87518c640ec67f82ef21f540ee59b8ae897ef2a4c69c85cb1b1e34845fb903b18de28e48b190049fab34e42e58d8f1a7d36ce69c85cb1b1e2eda699cd331b6640ea86ecfd521b932ae6998cab1a2d41968328d5a9a7334cc69c4d3f9a7e36426a8cd331aa140368068fd51e0133be6778d16976f2edc6c84a1f9a42287c6c88fd5201a2edc54a8d21146e3e4474b8d1b16a1287e3198a1e970f2e1c5c690da9fab34cc7ea500da01a34ce69990658792364483290cb1bfa34dc2e58d8f187a34fa6fecdfd204530f66c88c3d200e38845db4dfd9b2237f40a88b73187a428c80390a51b2230f480390cb185230b45d08d3ea14b429471081fb19fa37d454686bd1b460bbc2c5906919c640a46ab8d390b96363c5db50a59b22188c8528dfd02a22dcc85190cb1a7e349c6c785cb1a72380c6c890cb1a7e363c2e58d391a4e188c8528dfd02a22dcc61e90070b16226c6718be11abe355c5758a59179a2e8415d8f089c07380c59c8ba11d763e544e38aeb05f22f0c61e900718722a7c7cf8d6917d63a24879906e9f2b3e5475f8a51187a401c52c90dd1f3e) (q (ReplayFast.packedGroup 3 0x172c7ea8d8f1a7d3f567ea8a4b1a72172c6c78bb71a4208fc59a8c4916023ec4619867715de27fc36f8f671f5231e462f917d19dd34864e38d390b96363c6909009176d297652e8d391f7e2f52804ca4b14ba40245fa4a4b9a72370c5254a5d94ba3f566d98fd51c422a9c6ba8aff1f2236ca57fcd390b96363c69f4f919a72172c6c78d211f222cd457f8d63194e3f545e38027141a11e46cf8b6f1c362f5488f90651a1238bc68a4d09867a342257fcf911faa2f1c57f8a93194e009c506916f15c234545e48b58952708fc59a8a931faa30a469c85cb20ba3edc6778c7918be06046e88fa909063b427c8cfd5178e) (ReplayFast.packedGroup 1 0xc251a7233f469c8a971495309669c8c25149534e65258d391b66386c52e4d399a72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002001040040040100000000040480000020040400000402000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002001040040040100000000040480000020040400000402000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ _s 11 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,25,34,58,66,77,103,106,114,152,162,174,186,192,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b57,b76,b81,b87,b93,b96,b102,b120]) rfl
