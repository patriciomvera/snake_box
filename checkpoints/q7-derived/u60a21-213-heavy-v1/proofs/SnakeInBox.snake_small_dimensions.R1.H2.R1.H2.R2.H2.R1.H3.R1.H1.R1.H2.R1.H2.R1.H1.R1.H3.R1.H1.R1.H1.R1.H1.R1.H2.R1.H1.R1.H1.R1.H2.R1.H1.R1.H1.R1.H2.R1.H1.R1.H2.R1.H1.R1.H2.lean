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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 67626072694811)) (leaf 4489643)) (.fork (leaf 4243837) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4260113)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136901614297269) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 97318389293101)) (leaf 461765157637)) (.fork (leaf 66526426865689) (leaf 4440549))) (.fork (.fork (leaf 4538779) (leaf 4489627)) (.fork (leaf 86322065793051) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 673482905652448238364382052364)) (leaf 114912455172233)) (.fork (leaf 57662313) (leaf 4456897))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4555257)) (leaf 41877512257)) (.fork (leaf 138003407855771) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 99509896421429)) (leaf 139105067163771)) (.fork (leaf 448207512287) (leaf 43354087511))) (.fork (.fork (leaf 136905372803241) (leaf 475322802985)) (.fork (leaf 4407759) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4440571)) (leaf 66526426865737)) (.fork (leaf 444985893593) (leaf 4407751))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53975463)) (leaf 125909315919971)) (.fork (leaf 48856629288) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4366867)) (leaf 134705544077493)) (.fork (leaf 1005271995260933923337441165334) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 577)) (leaf 130304007577645)) (.fork (leaf 4555179) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 54352341) (leaf 476799378221)) (.fork (leaf 131407143526567) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1158785629363652716749034913876)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 132506252353681))) (.fork (.fork (leaf 67626206978075) (leaf 4473289)) (.fork (leaf 4407731) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 127008827564131)) (leaf 55253571)) (.fork (leaf 53205321) (leaf 4227345))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 7129)) (leaf 67626341195803)) (.fork (leaf 583) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 121510330736797)) (leaf 140204578889919)) (.fork (leaf 443643552467) (leaf 53328528777233))) (.fork (.fork (leaf 4342099) (leaf 172)) (.fork (leaf 4227449) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4342041)) (leaf 120407194820635)) (.fork (leaf 990414902064898750246514917392) (leaf 4456873))) (.fork (.fork (leaf 57285435) (leaf 119311441764553)) (.fork (leaf 665) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 47380054034)) (leaf 18144022437905)) (.fork (leaf 4424133) (leaf 38521659407))) (.fork (.fork (leaf 66527500754985) (leaf 43085619283)) (.fork (leaf 645) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53328528744465)) (leaf 58006419)) (.fork (leaf 457201197817) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489665)) (leaf 58384669)) (.fork (leaf 140204713140347) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 643)) (leaf 990414901474535384244131266576)) (.fork (leaf 57613155) (leaf 476665144109))) (.fork (.fork (leaf 138003407790235) (leaf 467805692693)) (.fork (leaf 66526426767385) (leaf 4407723))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 990414902064898750246649167888)) (leaf 110512261111943)) (.fork (leaf 53332689936415) (leaf 132506252353743))) (.fork (.fork (leaf 43756789853) (leaf 827006209390692394298373619726)) (.fork (leaf 68727329169461) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 57432909)) (leaf 473980461859)) (.fork (leaf 931005867408065628105368862776) (leaf 128108474425541))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1158778375661147563935220793428)) (.fork (leaf 46732801122309) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 123709622460617)) (leaf 57731273482279)) (.fork (leaf 42334217707533) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4538837) (leaf 54499815)) (leaf 53582199)) (.fork (leaf 56628540153895) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 134705544192197)) (leaf 445254361817)) (.fork (leaf 4325729) (leaf 4555189))) (.fork (.fork (leaf 55530505183301) (leaf 990414902064898750246649135120)) (.fork (leaf 80814775779332) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53331750395921)) (leaf 53332555767885)) (.fork (leaf 464852542219) (leaf 451160662759))) (.fork (.fork (leaf 42145980485) (leaf 121510062301261)) (.fork (leaf 4432411) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140203907735783)) (leaf 452368769771)) (.fork (leaf 58384693) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 131406606491791) (leaf 57731139051561)) (.fork (leaf 141304358985975) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 42334217674757)) (leaf 45501833335)) (.fork (leaf 141304358985951) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4292893) (leaf 138003542139035)) (leaf 54680061)) (.fork (leaf 4424105) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 58039191)) (leaf 56892171)) (.fork (leaf 128106594902153) (leaf 54319569))) (.fork (.fork (leaf 4506083) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 56875785)) (leaf 51944013910)) (.fork (leaf 4522451) (leaf 4342033))) (.fork (.fork (leaf 70927023808577) (leaf 55827081)) (.fork (leaf 123710025162959) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 112713163448397)) (leaf 871577492225609516479488393296)) (.fork (leaf 18143888236565) (leaf 4243797))) (.fork (.fork (leaf 130307497500845) (leaf 133606032564323)) (.fork (leaf 52229017165851) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4227369)) (leaf 52822711)) (.fork (leaf 4210971) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 53598585) (leaf 136904835899561)) (leaf 69826438291503)) (.fork (leaf 88521223397517) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473303)) (leaf 101717107974313)) (.fork (leaf 4489725) (leaf 141304224751857))) (.fork (.fork (leaf 4571561) (leaf 4538835)) (.fork (leaf 138004481663099) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 649)) (leaf 4588001)) (.fork (leaf 1247920940039705221736103870584) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 16079800114231795843) (leaf 673482905652448238364382052360)) (.fork (leaf 1059748007188411278803332268172) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 132506252353737)) (leaf 4424093)) (.fork (leaf 631) (leaf 140203907735759))) (.fork (.fork (leaf 140202833862871) (leaf 138005152948451)) (.fork (leaf 4506061) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4292891)) (leaf 693292364427837485998026178568)) (.fork (leaf 53795217) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4456849)) (leaf 4211047)) (.fork (leaf 4506001) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 69827109511223)) (leaf 58384743)) (.fork (leaf 120406926319643) (leaf 54628696190))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4456919)) (.fork (leaf 139100905971885) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 58384737)) (leaf 141304224555201)) (.fork (leaf 112707257344069) (leaf 4227453))) (.fork (.fork (leaf 139104664330421) (leaf 38655893521)) (.fork (leaf 80823433846787) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 4309321)) (leaf 4473301)) (.fork (leaf 70927023611969) (leaf 123709890863261))) (.fork (.fork (leaf 4276601) (leaf 53401953)) (.fork (leaf 132505178546321) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 107212249784323)) (leaf 70926889607285)) (.fork (leaf 51407077454) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4506029) (leaf 1188490447982663666200514658400)) (leaf 123710025162911)) (.fork (leaf 112711552868493) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 125908377215173)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4407767) (leaf 55417431))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 57731139264581)) (.fork (leaf 4309265) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 985462537371051437238592258062)) (leaf 123705863954577)) (.fork (leaf 4530727) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 55450203) (leaf 110510650499207)) (.fork (leaf 37934560485379) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 18144022454287)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 29140078338053))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4235779)) (.fork (leaf 99517413531813) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4292989)) (leaf 56171187)) (.fork (leaf 44535388905489) (leaf 55990941))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 473711993635)) (leaf 4522465)) (.fork (leaf 55073325) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 113810124972175)) (leaf 4596271)) (.fork (leaf 641) (leaf 5014111))) (.fork (.fork (leaf 49796268086) (leaf 5021748)) (.fork (leaf 615) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 112706183602251)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140204578660475) (leaf 139104127590573))) (.fork (.fork (leaf 476933612333) (leaf 4325657)) (.fork (leaf 455456154355) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 633)) (leaf 132506789159081)) (.fork (leaf 4292913) (leaf 226))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 46732801155093)) (.fork (leaf 99509627953173) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4538849)) (leaf 53332690001951)) (.fork (leaf 141304224751841) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70926889590881)) (leaf 136903762026697)) (.fork (leaf 83022322917507) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53332287234073)) (leaf 136905372803301)) (.fork (leaf 136905775308983) (leaf 57252663))) (.fork (.fork (leaf 58384741) (leaf 4325717)) (.fork (leaf 58384647) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 136904835915945)) (leaf 4407743)) (.fork (leaf 137997233119323) (leaf 437737251523))) (.fork (.fork (leaf 4325659) (leaf 812149115899509319876720771140)) (.fork (leaf 141302345244833) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 54843921)) (leaf 112707257376845)) (.fork (leaf 52212482138) (leaf 4505987))) (.fork (.fork (leaf 17043571204103) (leaf 53746059)) (.fork (leaf 53778831) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 105014032031887)) (leaf 4440573)) (.fork (leaf 647) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 55531042086981)) (leaf 4407803)) (.fork (leaf 55530505150469) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 53762445)) (leaf 4456953)) (.fork (leaf 4432411) (leaf 4260121))) (.fork (.fork (leaf 112706183635021) (leaf 141304358969537)) (.fork (leaf 68726792233005) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1247920940039705221737177874552)) (leaf 822024830477183337389646970892)) (.fork (leaf 53008689) (leaf 58384657))) (.fork (.fork (leaf 53926305) (leaf 4522419)) (.fork (leaf 57449295) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 99517815234611)) (leaf 4440493)) (.fork (leaf 53332287348809) (leaf 452637237995))) (.fork (.fork (leaf 54663675) (leaf 42414448713)) (.fork (leaf 54876693) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 87421577420827)) (leaf 134705812644067)) (.fork (leaf 623) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 123709085573321)) (leaf 470758843163)) (.fork (leaf 473577759523) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440501)) (leaf 931005867666333555936184696888)) (.fork (leaf 69823216672815) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1247920940039705221737177612408)) (.fork (leaf 54532587) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 140204578889967)) (leaf 955748349207967563039883952259)) (.fork (leaf 48051224604) (leaf 139105066262651))) (.fork (.fork (leaf 114912723574861) (leaf 39033669476355)) (.fork (leaf 136905372803273) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 464584073995)) (leaf 4358453)) (.fork (leaf 1158785629363652716749034520660) (leaf 123708011454621))) (.fork (.fork (leaf 4424109) (leaf 55777923)) (.fork (leaf 136905372803303) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 767577834835439091427274276902)) (leaf 443509318355)) (.fork (leaf 1124119076801860423673539772486) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 112705378295877)) (leaf 132505178595473)) (.fork (leaf 130) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4555261)) (leaf 1109271653573455062324326301760)) (.fork (leaf 69827109511271) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 134702591025205) (leaf 18143888220177)) (.fork (leaf 114912724033613) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 46734412161093)) (leaf 629)) (.fork (leaf 50601672770) (leaf 4505999))) (.fork (.fork (leaf 4571543) (leaf 85221614641283)) (.fork (leaf 437603017411) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4292941)) (leaf 53331750412365)) (.fork (leaf 1188499817268455153417153937504) (leaf 4473299))) (.fork (.fork (leaf 56548065) (leaf 132505178579089)) (.fork (leaf 1015176725534081272640691126410) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4325753)) (leaf 57088803)) (.fork (leaf 461496689413) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4506097) (leaf 657)) (leaf 87421577486363)) (.fork (leaf 30238247673863) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 812149115899509319876720754696)) (leaf 53942691)) (.fork (leaf 127007083520135) (leaf 4587991))) (.fork (.fork (leaf 139105067229307) (leaf 125907840344261)) (.fork (leaf 56631493189671) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 30239724216359)) (leaf 4276521)) (.fork (leaf 58384725) (leaf 470624609051))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 54335955)) (.fork (leaf 66527500755017) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 836910939368709853920291733522)) (leaf 53332287332425)) (.fork (leaf 121509793800269) (leaf 133606166782051))) (.fork (.fork (leaf 4424177) (leaf 99513654485043)) (.fork (leaf 138005018599603) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53332287299657)) (leaf 639)) (.fork (leaf 4587981) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 140204577906811)) (leaf 4506085)) (.fork (leaf 593) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 57629541)) (leaf 1054795642494563965795006758954)) (.fork (leaf 29138736029701) (leaf 55810695))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 460288582399)) (.fork (leaf 5014110) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4342101)) (leaf 123709622509769)) (.fork (leaf 57105189) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 99513654485029) (leaf 4538755)) (.fork (leaf 4391241) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 87421711769627)) (leaf 455590388467)) (.fork (leaf 16079734143533146123) (leaf 53328528793617))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 66528306044981)) (.fork (leaf 1247920940039705215139034103928) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4374835)) (leaf 140204578857083)) (.fork (leaf 4276503) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1105924)) (leaf 31339772813337)) (.fork (leaf 655) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 48934106112023)) (leaf 673482905652376172523805573128)) (.fork (leaf 141304358969569) (leaf 4440469))) (.fork (.fork (leaf 17044108140551) (leaf 1109271653573446052925511303232)) (.fork (leaf 56531679) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140200686117047)) (leaf 4530727)) (.fork (leaf 575) (leaf 4243813))) (.fork (.fork (.fork (leaf 4588005) (leaf 4473257)) (leaf 1178595087991454503742496538716)) (.fork (leaf 91818818592899) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4465183)) (leaf 95115071070253)) (.fork (leaf 4358441) (leaf 440556167885))) (.fork (.fork (leaf 136901614280873) (leaf 4522493)) (.fork (leaf 53331750395977) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4358445)) (leaf 123710025179351)) (.fork (leaf 4489679) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 1030033818471898054197563752480)) (leaf 46440415236)) (.fork (leaf 46734143692805) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 46173003905)) (leaf 99513654485013)) (.fork (leaf 25840603750407) (leaf 56335047))) (.fork (.fork (leaf 4571585) (leaf 69825498701855)) (.fork (leaf 4522421) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4563499)) (leaf 4522491)) (.fork (leaf 4276565) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 100616656707719) (leaf 141304358985919)) (.fork (leaf 100615985488007) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 70927023824991)) (leaf 85218258313243)) (.fork (leaf 141303956250817) (leaf 58384719))) (.fork (.fork (leaf 107211712913411) (leaf 56711925)) (.fork (leaf 68725718556749) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 46574649350)) (leaf 134702322458677)) (.fork (leaf 21441483431939) (leaf 133))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 53332287348761)) (leaf 4358451)) (.fork (leaf 101716972740661) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 53025075)) (leaf 85214231765019)) (.fork (leaf 1143928535577249675705230868558) (leaf 4334095))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4571563)) (.fork (leaf 1044890913106887354177939357734) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 15971647750865510403)) (leaf 45631544647683)) (.fork (leaf 4292907) (leaf 58384765))) (.fork (.fork (leaf 141304224686273) (leaf 4243739)) (.fork (leaf 56628003266567) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 125909316690019)) (leaf 112713566560333)) (.fork (leaf 4391271) (leaf 99513654517813))) (.fork (.fork (leaf 55614063) (leaf 66524279119913)) (.fork (leaf 4505993) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 130306155323469)) (leaf 4555181)) (.fork (leaf 4522423) (leaf 57826173))) (.fork (.fork (.fork (leaf 4260137) (leaf 49259331630)) (leaf 72018749874179)) (.fork (leaf 4555201) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 66524279119897)) (leaf 55056939)) (.fork (leaf 132503030833297) (leaf 141304358985967))) (.fork (.fork (leaf 109411004637315) (leaf 66526963769417)) (.fork (leaf 141304358772929) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 55040553)) (leaf 436126442177)) (.fork (leaf 139103322218653) (leaf 4260217))) (.fork (.fork (leaf 94018647187587) (leaf 136905641074869)) (.fork (leaf 1228113899115955198964373258352) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 141303419248833)) (leaf 74225826193411)) (.fork (leaf 58399683) (leaf 116008879808643))) (.fork (.fork (leaf 4489697) (leaf 70927023825007)) (.fork (leaf 129208120270947) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4211019)) (leaf 44535388905541)) (.fork (leaf 4571573) (leaf 4276553))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 732911281978543932467369508872)) (leaf 4456945)) (.fork (leaf 4211023) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 117110136348821)) (leaf 114912858317001)) (.fork (leaf 45636067449) (leaf 41743278143))) (.fork (.fork (leaf 129207851573347) (leaf 55024167)) (.fork (leaf 4424161) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 58219437)) (leaf 136904298930377)) (.fork (leaf 99515801968661) (leaf 95110776053773))) (.fork (.fork (leaf 435992208065) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 120406926254107)) (leaf 599)) (.fork (leaf 130303739076653) (leaf 139104933028021))) (.fork (.fork (leaf 44535523156041) (leaf 1005262323854377006304043515926)) (.fork (leaf 54494462076) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 625)) (leaf 87420906365063)) (.fork (leaf 4276505) (leaf 44025258081))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 109410601984131)) (leaf 732911280207620468745741565960)) (.fork (leaf 58384761) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4268551)) (leaf 30238650343447)) (.fork (leaf 123709890896077) (leaf 4456911))) (.fork (.fork (leaf 4538769) (leaf 53002939)) (.fork (leaf 434515632827) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1109271653573455062323789299776)) (leaf 47833655336967)) (.fork (leaf 117111747322053) (leaf 4456929))) (.fork (.fork (leaf 128108608430249) (leaf 43488321625)) (.fork (leaf 970605443289509498214958530568) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 66528305913909)) (leaf 671)) (.fork (leaf 4260169) (leaf 140204578791547))) (.fork (.fork (leaf 120407060602907) (leaf 4374825)) (.fork (leaf 4587977) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 123709085556937)) (leaf 4522397)) (.fork (leaf 812149115309177476872504115208) (leaf 4522487))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 871577492225609516479219892256)) (leaf 139104127393965)) (.fork (leaf 56908557) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 86322064891931)) (leaf 653)) (.fork (leaf 693292364427837485998026178580) (leaf 26941055115281))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 18144022437911)) (.fork (leaf 940910596906454227163330347068) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 85221748859011)) (leaf 448073278175)) (.fork (leaf 1049843277800734667185862017064) (leaf 4571551))) (.fork (.fork (leaf 56367819) (leaf 106115691372703)) (.fork (leaf 4424149) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 137997098901595)) (leaf 4227333)) (.fork (leaf 437334549187) (leaf 4407707))) (.fork (.fork (leaf 53565813) (leaf 68725987057741)) (.fork (leaf 66528440279095) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 16084304263614980227)) (leaf 43432789811215)) (.fork (leaf 55528894341157) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4489723) (leaf 95115071037483)) (leaf 56630151028807)) (.fork (leaf 101716973494325) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 138005287166179)) (leaf 250)) (.fork (leaf 464449839883) (leaf 132506789404873))) (.fork (.fork (leaf 57056031) (leaf 698225385127853240133640929290)) (.fork (leaf 124801482793059) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 72018481422339)) (leaf 752720740753933180650568089616)) (.fork (leaf 4571549) (leaf 4260119))) (.fork (.fork (leaf 123708011454609) (leaf 99513654550581)) (.fork (leaf 1129071441495703231432567619656) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 132507057823917)) (leaf 57731273269289)) (.fork (leaf 85214097530891) (leaf 432904823479))) (.fork (.fork (leaf 58384665) (leaf 130305886822477)) (.fork (leaf 48934106603603) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4243741)) (leaf 124808194449539)) (.fork (leaf 4473317) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424189) (leaf 4407695)) (leaf 970605442699177659059233914888)) (.fork (leaf 53959077) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 65427854876743)) (leaf 1188499817268446144018875940960)) (.fork (leaf 56187573) (leaf 24740957921293))) (.fork (.fork (leaf 48453926946) (leaf 48185458718)) (.fork (leaf 1104319288879598739917588643902) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 445120127705)) (leaf 106114751766673)) (.fork (leaf 4440475) (leaf 4424081))) (.fork (.fork (leaf 42334217805837) (leaf 435857973953)) (.fork (leaf 48934106505241) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4506057)) (leaf 4571537)) (.fork (leaf 4473255) (leaf 4538829))) (.fork (.fork (leaf 44964896879) (leaf 693292364427729395758477246472)) (.fork (leaf 58186665) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4555237)) (leaf 4260193)) (.fork (leaf 58203051) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 103916265447477)) (leaf 4571535)) (.fork (leaf 4497955) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 443777786579)) (leaf 4571547)) (.fork (leaf 31339638497305) (leaf 113810124955783))) (.fork (.fork (leaf 55531042021381) (leaf 65424633258007)) (.fork (leaf 767577834835439090877182820374) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4522395)) (leaf 121510330736837)) (.fork (leaf 95115071037453) (leaf 463107498759))) (.fork (.fork (leaf 140204578889951) (leaf 15976151900248694787)) (.fork (leaf 635) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 437468783299)) (leaf 56138415)) (.fork (leaf 76425118900227) (leaf 4506027))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 47245819920)) (.fork (leaf 1168690358493065901385463300184) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 447939044063)) (leaf 139103322218701)) (.fork (leaf 123709622509781) (leaf 54483429))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 85218258296859)) (leaf 1129071441495734758279361364040)) (.fork (leaf 1223161534422098876556561989742) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 141304358904033)) (leaf 55958169)) (.fork (leaf 58022805) (leaf 12645390409731))) (.fork (.fork (leaf 122) (leaf 742796666782183246296282071052)) (.fork (leaf 72019286728707) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 457335431929)) (leaf 46843117578)) (.fork (leaf 4243795) (leaf 64328208916533))) (.fork (.fork (leaf 119310502109321) (leaf 56351433)) (.fork (leaf 473846227747) (leaf 4358503)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 737863646672391243276268879882)) (leaf 4456943)) (.fork (leaf 95117218521101) (leaf 17044242358287))) (.fork (.fork (leaf 31339772813353) (leaf 4424141)) (.fork (leaf 29140078370853) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 141304224686305)) (leaf 4587989)) (.fork (leaf 4571529) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 58384681) (leaf 4407779)) (leaf 4268551)) (.fork (leaf 4473315) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4440525)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4456905) (leaf 66527500509225))) (.fork (.fork (leaf 4407791) (leaf 26941189365777)) (.fork (leaf 812149115899509316028228730888) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1049843277800703140339202981928)) (leaf 122608365592731)) (.fork (leaf 112713566101581) (leaf 4243757))) (.fork (.fork (leaf 25841275035655) (leaf 68725718491165)) (.fork (leaf 123709622493385) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 1129071441495734758279226654792)) (leaf 846815668756404478836625424406)) (.fork (leaf 140204578824383) (leaf 134702322327605))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 110512261177481)) (.fork (leaf 4210987) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 14844950634499)) (leaf 98416693764227)) (.fork (leaf 92918464454791) (leaf 56498907))) (.fork (.fork (.fork (leaf 455724622579) (leaf 931005867666333557036501762104)) (leaf 106114751766697)) (.fork (leaf 99517816021045) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 5021876)) (leaf 58383297)) (.fork (leaf 113809185431687) (leaf 53188935))) (.fork (.fork (leaf 450892194535) (leaf 58384727)) (.fork (leaf 732911281978543928618877485064) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 70927023808609)) (leaf 4325661)) (.fork (leaf 127008828317795) (leaf 4522489))) (.fork (.fork (leaf 122606218076303) (leaf 141304224751809)) (.fork (leaf 871577492225609516479488393248) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 29139004465157)) (leaf 123709890928845)) (.fork (leaf 70927023825015) (leaf 51132995575837))) (.fork (.fork (leaf 4440533) (leaf 106115691389111)) (.fork (leaf 457066963705) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53221707)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4473239) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4563499) (leaf 56924943)) (leaf 4301323)) (.fork (leaf 4555177) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 693292363247137775041065943048)) (leaf 42336097181701)) (.fork (leaf 4588017) (leaf 125906229502117))) (.fork (.fork (leaf 40132468775) (leaf 88521357615255)) (.fork (leaf 122606352326811) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 133606435217507)) (leaf 4210999)) (.fork (leaf 1079557465668652625655670014100) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 106115288719541) (leaf 440690401997)) (.fork (leaf 121509793341517) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 1228113899115955198962762645616)) (leaf 140204444672231)) (.fork (leaf 132505178595533) (leaf 124808731320451))) (.fork (.fork (leaf 4374801) (leaf 58384695)) (.fork (leaf 464718308107) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 72019286745091)) (leaf 4309253)) (.fork (leaf 673482905652448238364382035976) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 33538661785629)) (leaf 463241732871)) (.fork (leaf 4424129) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 106115557138605)) (leaf 56628003282983)) (.fork (leaf 53823291506) (leaf 120406925860891))) (.fork (.fork (leaf 95111044505613) (leaf 452771472107)) (.fork (leaf 55401045) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 139104664461493)) (leaf 114912724066449)) (.fork (leaf 44) (leaf 136904298930389))) (.fork (.fork (leaf 141302345441441) (leaf 4506063)) (.fork (leaf 52883652708) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4571559)) (leaf 4210991)) (.fork (leaf 68727597867061) (leaf 54893079))) (.fork (.fork (leaf 57465681) (leaf 4440451)) (.fork (leaf 57645927) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 461630923525)) (leaf 140202833862815)) (.fork (leaf 136905641205941) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 841863304062557166928214392852)) (leaf 55433817)) (.fork (leaf 4276533) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53332555702301)) (leaf 841863303177095435342177665044)) (.fork (leaf 129207986053219) (leaf 4473271))) (.fork (.fork (leaf 66526426882073) (leaf 681)) (.fork (leaf 54303183) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 138005018534011)) (leaf 138004616012003)) (.fork (leaf 4374789) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4571523) (leaf 52228882915351)) (.fork (leaf 132507057627309) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 56515293)) (leaf 25839664226311)) (.fork (leaf 132506789388457) (leaf 112706183602245))) (.fork (.fork (leaf 4292909) (leaf 4243789)) (.fork (leaf 98) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97a58dcad90d8a097a4cbc99715b12c6656c824b15ad2c5e1f88ad8962b030456c4b13919e2b62588c5e515b12c3e15e8ad8961b1d0456c4b0b8c2606f2571cae302312c26394826c95fb0e6c1e54acb959613c414f4b0794ea1fc42f184a9160a29dc28683df160e2b2c53b8a6b15ee0b541f7829f063613c4120812102a22bf2583c29706ae0a7a57ec5b115f92c16535854b16012c0e11a86c114ae296c3ec4b018e062bf64de835e95ef2b1c48889d713aa089c0b2861d159d2bfe576898112fe25e457f897f12f22bdc1268a1514322bf42c34aff91a2285c50e824d0b0e18bc0564afd95e618bc1088afb916a2be628488e695ef2bb418380ad0d8618bc284858711ce287c1088af295eb21842bc825095e7224c5798945128e204c22b807f08312bce56287cd01ca1bec03f88131296115a56dcac71222089c0b2861d15a52bc65748aed15e2127445a85090f1e02b456a88e7042201fc56d845712e628641264adb8baa127445a8509015a1e3c56d4af195da2ba43c7849d015a25dc4be8aef849a28542c34ae98baa2bb60ed875f0422224c5758aed128e252c5744aed95da09d4347875f05b60844468807f13da115a576c0e508321f3456289451026279c4f4845711a216ac16d868e95d725244a68ae992062b144098ae78df61f32572c29706ae0f7a571c3d5060e03f435489090a52031c43980db0f792b861ea8a2114362484019856f15bf161c4b9824c95bb0eac22b4adb8b0e2b5450f88e708ae084403f4ad7911e2b5a56cc5a515af1a941de4ad595aa25cc4bd824d142e234256ac587142a2874126897511a12b4e54f8aa515a30f2c4e986b8959f0f2c54e86b8959b0a7c53987f0959722a4564c84b158f24441794ac58c26148a561c61f09752b0617b84ba957f1e0425d4abd892212ea55dc16709752ae642684ba956f158c25d4ab5845212ea559c6b309752ac61e484ba955f07f425d4aad89760e640cb4aab897621fc0cb4aa9897609940cb4aa789761bac0cb4aa58976100c0cb4aa389761ecc0cb4aa1897613040cb4a9f897606740cb4a9d89760cc40cb4a9b89760f743724a99897602cc3724a97897622ec3724a95897617643724a938a361642548c1e90b212a3e3328590951b0dfc2c84a8b80aa1642544c8fb0b212a1e372860d09752a16372876d09752a0e372847f09752a061b086e494ff22243724a7d8de21b9253dc40d0dc929e632286e494ef1b943d283fe94eb1b940c583fe94e71b9443783fe94e31b9412783fe94df1b9436e83fe94db1b941f983fe94d71b9446983fe94d31b942f483fe94cf1b9415f83fe94cb1b943a283fe94c712ec0d880d094c312ec1a080d094bf12ec00c80d094bb12ec49480d094b71b94377832c94b31b94203832c94af1b9406b832c94ab1b943dc832c94a7227c2c84a5185661642527c7390b21293622385909497048c2c84a498ffe1642523c50f0b2129161ac85909487164401c825e94831644165825e947f1644230825e947b164409c825e94771644034825e947311dc0684a37829e034251ac83501a128ce1d780d09463020c0684a2f8b5e0342516c63b01a128ae18c80d094531e6c0684a2787da0342512c0d111961eba511c0d105721eba510c0d108a21eba50fc0d1101a1eba50ec0d10a3a1eba50dc0d103d61eba50cc0d107021eba50bc0d100ae1eba50ac0d111fa1eba509c0d10de60cb2508c0d1081e0cb2507c0d101b20cb2506c0d10f820cb2505c62d0b2128261828590940f1e342c84a05865a05cc0684a03865a216c0684a01865a15b406849ff81c60cb24fec1b3065927ee1a1832c93f324ac19649f78c720cb24fac315065927ce3cc832c93e30cb4402800093df0cb40f1800093db0cb41bc800093d70cb4028800093d30cb4303800093cf0cb4173800093cb00ec0cb49e391c6065a4f0c5f3032d277e167819693bb10140cb49db832e24f425d49d9832e193425d49d7832e095425d49d5832e236c25d49d3832e1d3425d49d1876a097a4e7c08f04bd27361ce83fe939701c41ff49c9910e0ffa4e3c40907fd27163dd83fe938716141ff49c187fe204437249bf87fe148437249bd87fe0eec37249bb832e04943d749b9832e20043d749b7832e14443d749b5832e07843d749b3923e097a4d8c69b04bd26be2db825e935b1c2c12f49ab84be01b42c849a984be22042c849a78b2e097a4d2c25f04ce16424d1c25f098616424d0c25f033e16424cfc25f001216424cec25f127616424cdc25f0c9616424ccc25f019216424cbc3d704bd26562bf87ae93271b5c3d7499187d21eba4c7c8c50f5d263617487ae93171ebc34f80d093131ebc04680d0930f1ebc44d80d0930b16ec3d749838f5e1c3406849818f5e03d4068497f8f5e138c068497d8f5e0d2c068497b8f5e009406849798f5e245c06849778f5e0bec06849758f5e1e0c06849738f5e124c06849718f5e114c000496f8f5e04ac000496d8f5e203c000496b84be0b5c2c84969828e097a4b3c82904bd2596104825e92c71a1c12f49618742097a4afc0010b421eba4aec54d0001256e109800092b31a5c0004957868a00024aac01d0001254e00087e70659254600084f30659253e000874f06592536000881f0659252e00085330659252600083970659251e000806706592516000887b0659) (q (ReplayFast.packedGroup 6 0x188c6144caf853a014a656c4f9064e02ba655c925154e32a621886b9194f1df41e34ad3891e089c14b863306ae10c414f83c70ac21df45694c93883a2b342a5835f14ce29a46494c3b899230ea61cc18f187130de40b8c3695972b2c00d4ae984422ba256dcadb04912b3656685b0994b178419381f2959f123c5674c8d991a1f92651c8bd124a0a7a650ca6b14ea29dc1af87f1053e03b44928695117a197264fc26d193b13f43424c9b952a2a641664c99864e13e264bc443000532565de862913c60712649c29f0fe232461ab8c72991f1e241e74c6f98de1a02646c6b90efa1ac2645c0bb025e0cba644cbb1188d321e19385e0990b10c4567c3c70ac21df45674c83848a170a614cb5d18512eae5d5866298fb221463e4c77864e22625e8cbd1053e2a7c619850d18ee0f2a640c2910c5d31265558c49053d31fe240842498fb2d745c88787185131ee390866a98af189462b4c79848a231a63bc56107be10c43194c758cba1a52639c3df0a193036606887298e32e0c3f54c6f8e42142a636c349050931ae148813118d301842ae4c6782623196030884695b32e7c56c4ad7919a23fa56cc3a70d1a2b640938ad695b724bc565c27d159b05445668241006e2b2c56d829698a7028c3c48c530fb9318e31286bc98c30f541838291189b31342ae4c5f8c4a31761c18c5b8aae109262cc625069a315a580cb010f3a00f262bc23100e52b261ab8ac901413156431873498a7155c41f842502821894628823104d601ca628c8e116e217c2627c6df0e8d313603087bd02621bd425983f498970fd4098806098932a8c55683cb15cb1fc45638ae50a19311e5098a5b14c22a640d04c4581da21a2621c87318831aa40638529121130fe38184a8959b077c0908acd07bd30a603a88f718521a0261eca6b04da061c27e8685182d30ee2c58c3991aa07d461bc617077e2ba261ac903102530ce53987f098632f2c21686a9121214a4063887301b61a140e984fd0a7e104437a832509661b7c1fa874702620e3403081610aba229c14880330c5e0f5445a81190a122b544178aeb11a2239c1088c0304d930be0a08073107e0f3c616c7dd0f1130ae2528198938f242c4e3852a98531c8415b4c27975212bc29d86a0984b0c9c3fe4c2388860472602ca09180930865ad8192983f1a240978108983b1ef40d286f50f51305e60b894510261064578842d0d52242429480c710e6036c3de4c1b93b20e6a60ccb5d14d60c7c32082b511861cec27a8b4f1402281452249f7896e27dc12d498f82ba263c10f4c17958a1f340728af1085a1aa44848529018e21cc06d87bc982b2f644684c138d521ef448480db0a5221cc0634c1193ce115a607c5090d860932606c0db0f792f8e5f189429817047c05a8a2698030cbc600818c98132ff43fe4c0790c61b1a56ec333025e2052575c94f15ba2baa56ac3070bf20db428488b50d8618bc56a4c058bda0632601c9eb13de2bca600c86303552ffe5048a93082e0b143994bf397e61cca4cfcb13133e25a44d989870a62019407c81e50dfe2c2a5fec32712852fee39088b697f30474221852497ef0d241e04bf590c60cca5f9c8b70e4224e25f8c4a5098d2fbe2f6873297db0adc5f5c721039d2fa60e7872109692f9e33588151186218c3e8833303722d9c2c14be58bc22f8e193801097c30ce4221800a97bf0c9c4984afb92e625d42c388d10c5e2bea5eec8b50a112f6e576849d085a061a5ecc8e704212ba60c387e102ea2ba2580c54b16012b363f88a7315422a9c5668bcd0d72274c5eb4acd844e0a5c1ab8acc97af0f2c14f8ac717ab0a5c1ab4bd3979a1ae25e8c227052e0d5c1ef83750a1a22f43f8892515422f3e218856107952f36488861c958f2b1c0b24ac9959202725e5c78f15d12bb60568aec9793026c4514bc78b7e0a2a5e2c71308512f0e07d87de978313ac0e34bbf86a200ba5dec91d0c552eee181878a9773126c0b84bb790b215aa5dac2350d812ece1e880a8976322c42e84baf854a1cba5d6c43d02292eae1b38042975323942fa4ba785b21d6a5d2c46d02912e8e4158540974308343454b9f874a01ea5cec0df0f8d2e6e26581ae97330cf400a4b9786221e4a5cac8610af12e4e12186d09723128456b4b8f82f22b5a5c6c85f15ad2e2e2b98ad6971308fc56b4b878d962b5a5c2c6130cf92e0e56b83b90b212e0656b80970b21294e5298ad696ff070c56b4b7d80562b5a5bdc62715ad2de61808ad696ef126456b4b7582de2b5a5b9c26f15ad2dc656b86f715b12dbe56b841315b12db656b80dd15b12dae56b87c515b12da656b81ad15b12d9e56b833b15b12d9656b801315b12d8e56b892715b12d8656b863515b12d7e56b830f15b12d7656b86af0b212d6e56b83c50b212d66309807696af222c56b4b558c261fea5a9c6130a0d2d46309836a969f184c226832c969b195c56c4b4b86e22b625a4c04915b12d1e4758ad8968b17f456c4b4385be2b625a0cad90062097a4d9c9b315b12cfe4598ad8967b174c56c4b3b854e2b6259cc7f715b12cde2818ad8966b075c56c4b3395ae18dc56c4b3195ae0c4c56c4b2f8f2a2b62596cad909462b5a595cad902fa2b5a594cad90af62b5a593cad90da62b5a592cad707ca2b62591cad911822b5a590cad90bba2b5a58fcad911ea2b5a58ecad90476) (ReplayFast.packedGroup 6 0x300c4f889ef179a1df42b081fb10f20f2c2ed84e1122a1ef40508a4f16fa34cc2c18b99016a061c6308c310232161c68985e7109203c458881c5132a171a57ec6b913a6213c17c83cb014215845be8d33149e123c2c1844910f22e6405a818718c2046468985e7109203c464a4d3595f21a1402085cd092e139c04a860f14362f2c16a82bb14ea1fc4563829719ae1e7401e84a9119a23fc35187dd0f12028c10e8869194210c453b8aaf0a6a0ad41ad85d71a6a2bf40e9853f194210c450a8c0313e227bc4e983cb0f7a15842478879030e318461881190b0e344c2d18d370bce281c5f74afd8d722f3457e856113a20f2a5f7ca5914aa2fba699ca5b14aa05045ab8b8b08c92bf61e38a5b14aa2f343be85610ca60f2c5a08c1b16662d2c0a08b5708c934e65e48af90d0a01042e6849709ce02543078a1b17960b5415d8a750fe22b1c14b8cd70f3a00f425488cd11fe1a8c3ee878901460f3c10e8869194217042188a77155e14d415a835b0e7a28544f889ef1a722f2457c86850082173424b84e7012a183c50d8bcb05aa0aec53a87f1158e0a5c66b879d007a12a446688ff0d461f743c483cf014608744348ca10b8210c41e38a77155e14d415a873d142a2ee4448814115fa328421889f113de274c1e587bd0ac2123c43c81871862161c2d18bb9179215246998bb701ce0d3a57ec6b9179a1df42b0865307962d045a589d115f934e669a8d3915f21a1402085cd092e139c04a860f14362f2c16a82bb10d229d43f88ac7052e32842188bcd0ac20f2c66b83c70efa194c3ce85c113a22b7a69cc6b913a60f2c3de8561091e21e40c38c310b0e168c0738bc914b62954016834f175e2edc6998c51028134de37e8849005934d657c86850082173424b84e7012a183c50d8bcb05aa0aec53a87f1158e0a5c66b879d007a12a446688ff0d461f743c480a303a614fc10e8869194210c453b8aaf0a6a0ad41ad84d9170228544c38c0314b629544f889ef0bb61d8422483cb028215846288b57091e2f345db88790d721ef40c38c61186204642c38d130b46246c5cc86fd0372281c2f34d339792295c52a8d3309ba1f5c03980a10126145a699c0e7069d2f2e50a89d507962be434280410b9a125c27380950c1e275c3de86b917962f344348561086232825e5ca1b1432285c39f82bb11fe0b54351897f030e1f742c38789014630c256fcbc916820b8c47980a1007a2d0c2ed8c1a98df167c1924d0f93ae27546874aed95da0932648c135192231bc17049c5978e12344e2861897b7061c5108a1b085a2f6c5e58ade9873036c61c4d31978e2cb4592890e988f2ec43da8c469a5f28245468a510bda06341708d2d98aa06aa695c98703c934a652e8a630e65349e47385469a4b206c64886810e421674691c2b713f134864558677134d347e297845c9a3b1cfc47f4d1b8d461f72684c99703ed2b26564829e985b028c3518c2c95ff178c1c18557084a189435e8aa912a209b408781870a7e305c34284fd01461e243ee86a311fe233416a8aff1a121ef268ccbad14ae29641494d1788722c942e34bef951a2fba68ac97712fa2bbc07e86a9121214a4063887301b61ef2689c04508e6052c575836d11a1301e5228733180e10ca582c54b083a0c6c05f81ed02b60a1c01485690fea1ca435e826d0c4a2c1421284a90aae178c1c14d1181ca10643e68813128a2b12687cbd11a1b33645e94d0b8d260e12567c9090d512bde21889b5137227544eb8af7159e170412e80a1168e066a684c6f50522341e2598c4b989615724fccba911ee27e428b4aef860e22d4361862f15dd271e5ce8997138d34165ce899703a22cf40fb4c9196ba167403a4cd799ae32445824d0394a62e8c3d04d0194b2295454985a90e652f5657b8bd5053d2be64f58c17030d2bee5298ba3023e21aa56aca251446288450d830715aa2bec417824d15d61b0c57c88d099ff018c593877895a32aa45518ac7844e2b1c5e68ad099fb2e5408886fd0edd310e06d8c42987730ec3de4cfb88860ce267cc9630b5a1dba67bc3fd16d221d267ac7230b36042a679c089151a2e544f789eb063e002c15a8245120e0ce408e887111de2e4c36c884497c72d6c3d68be315e933c65d98a5b14aa31444828c7b98f6073a5cdcb9b072533be5ca89af09fe0572676c2270b8133ae0b5877b10ed33a65298583025a1e82673ca5514ae079a672cb83082e2a4c3f54ce382d6338615a893714f1337e52983b30ee2061266ec161114d336e5d18a530f420d542564c5f864e1eaa584c2d515b607b40ad8287005215a43fa8b090d7a2c1c62f4cd9953a2a945538ae587962b9414f4c25984a1eaa66bca77053d33561fa845a99a7308c0054cd1885a2f2c2c34c1f983e2dca667c0270b3a23da649c9bd192530ce61989d317a133362978262995f05ac6574c49955a1fc4555850d18920f7a633c3f518ce0c82665c349014931265548c4913a61ae414f8bcd19930d5c1138296998f2d2c49f4cc588620f1c2b0877d15a132864de8ca099871a8c07b4cc18fa612a2655ca5514ae1982619cad307be0dd428688bd18661fc4655829e985316746144cbf976624fa65ec4a5034532ee58284a899732f143564cb78aae1c3c1024c7398e61fc265ac7bd0dea12ca659c0a107962b1c2e04cb180be0d544824c299712))) (q (q (ReplayFast.packedGroup 6 0x381e4128c1a9c0b19e460d4e038ca6306a700c2d31b0537fe25c8d829bfb0b245974dfb83fe269a6fcc1291a5537de2278d2a9beb14c46954df3907226126f8c155130925461ca89509bdf1c145854ded89b62c2a6f5c065161537a609d8aae9bcf118c5574de58f7e29e26f1c3a316e537863f48a449bbf06045134ddd90ce289a6edc57d169d37663c888bc9baf23c434a4dd5837621a26e9c789014537463e184b29b9f0f5408c4dcd8dbe0b02574c90915d12b162398ac49b9720bc562c3ab1589307e5d98c1f0279341e5ce8d0699e32ef46784ccf9752333a613c1cb184d2b865a38ae098532ea44df8a91185133e65ca8cf8931f2e544c74cb1977a32c2663cbb3198d37265da84f69b8f2ecc0024dc5976e0f9a6e1cbc311dd37065e186589b7f2f0c1b94dbd977a017a6ddcbbd05d92eb65d6842e9b732eb438c4db7972a12c26dacb9510e136ce5ca85889b632e543d34daf935211ea5cfcb9f022536b64c487629b572e543b74da9973e14026d3cbc7091936965d984649b472e040dc4da197661d4a6cfcbb3027936765d982cc9b372ef430a4d99977a1dca6cbcbbd090d36565de89049b272ed43ec4d91976a03ca6c7cba906f536365d488f69b172ea40f34d899752014a6c3cba90a2d36165e3890e9b07270433f4d81978e16326bfcbc7019935f65cc89229af72ef448d4d79977a07126bbcbbd09d135d65de834e9ae72ecc0cd4d71978e0bc26b7cbc70c3135b65d480909ad72ea41db4d69975222726b3cba9043535965de86289ac72ef40164d61972a087a6afcba90aa935765d486a09ab726fc3d14d59972a21024a8c9510ec9355e5ca84829aab2e542ac4d53972a05726a8cbad0ae1353e5d686c89a9b2d7403a4d4b975219826a4cbc30095351e5ca818c9a8b280c5c9877495fb294c57e4afb949a2bea6a1c9b1138d34ae4d98d2a95ef2ecc57b4d09973a3422655cba91955339e5d48ce699d32e8c6744c9b9766326a628cbb318a133de5e38cf696b328345ac4b0b96362c2a60dcb41183533fe5e38cfe9a0b26b424f8d049a6b34d41c44d41976626d44dc8323162e12fa69fcbc305c131ae6358b6f19c9341e4cb8b3b121531ae5c18a7513de296452a8a9317fe0b145048417047a301c26289990b2612f2641c141107e1f72672c9d914b229545ff8ce519060f6256ac4430abd2b865d9886d084224fa577caeb0a122bbc1488186997329dc5388cb895cf2e7c3964cd794a217b45048af498172944498858113e227bc52982e318162bf256fcadf064a1b7c3a3838d02c2061c4538aeb0a12288450d897712fa093466b85869887310c34287bd03a613f429f8ae715c21bd4108811909662b541fa8c6b030d2f7e5ef87aa95c31ef457086f51a0e1c5a69ec3270d7d34ee23487dd0cce1a8a688c0e701e2042a4a5cb4f06921cea502c64712720d2439087b109ea29145028999097925ae5d680fe933732445278a53026a1e1c5e1859d15222d74533899b12d6252c04482e1055e131438f85931a21252e5298a4f129625ac4cd8a9116ba29a45338aaf0a6a118c1a48443039a1b9c688ca45186b281425e494b92d6266c5488b5d14ce289452e8a631a52301c11e84c50b2612f2648ca4f0f0e2f0c54889bf171a054c6484c118b5609d420c8c111296251c61a4c119822344266ec6df0e8e0e3466e4c3180520a1c568c15b192707b456dcadb017e0c6c649829715a21074618854a95bf2f342cf87bc9a6f0c6c1f74c438f7a310c5ed4c618c1e2c2604a8b0589ce30ee24b85cd193b32741cf8c3a979b05145e68b051a1e2c22618cd0f05a92f366248b04993b010434283651939305e60b868509fa27c41364af1830e27a45784c17830e27a460b4c9d95f209b2573cc0304d9254e4a98c9d15cd254e4f7826c97b3061c4f38af19a2210b45784ae7830e279c60b4ac595ce2b1268acd131a2a1422689cd1317b2254c4a38d329a27253c69a88d09a67240c5794d359a6a34cc068883b065934ce69987af0f0a0342699c00110a60cb269acd351a6600042b3832c9a671ebc17e80d09a6b03440ac832c9a732e7c146882c966b26b45ce899710ba2cd42954cd780661b0a563cbc704b12bae601821113e227bc2fc88e7105e2bac4684bcb94ea29dc50d8aaf0a6a208415a88c30e862f2c3668ba3063e2e0450a88f3149e2bf443585cf17420e1a650c9eb1a222bc42168186979729dc5c08a7514362abc29a82b5063e1fc457c86850082173424b84e7012a183c5e582d5057621a46508431158e170414b8cd70952233447f86a30fba1e2405181d30f3a00f469c8d35145a34cc5dc853f078e28544f58d1115e227c44f78d13014627c44f7848f179a21e435c87bd030e30c42c38a4f18c1344e2b083cb13a61ae43de877d0dea07ec0c3842d18621aa42c389090a52031c3d48a4f17462bf443585cf16fa069405080e70956021c68b4c618b462bf45be80a101ce021c1a74afd9746160a699cd3309c2245457e4d33879615845e686b9109e0be457ec0a1149e2df42c14d359a6a34e457c86850082173424b84e7012a183c50d8bcb05aa0aec53a87f1158e0a5c66b879d007a12a446688ff0d461f743c480a303a614fc10e8869194217042188a77155e14d415a835b063e2e0460189f113de2bf40e9853f194210c41e38b81142a) (ReplayFast.packedGroup 6 0x1dec4fd8939002238545fe8bf314fa3a725f9cb9514c629745488a09058a2fcc3d34f23991e346c2f18ad70706310c62d8c569e432584496898e9e3f32045764f1d899e206c1358d8b18a21c946444c2f9d1e334450a8aec993b327400684af185d3c6e6518c749b8f2d2c6e34f198b4635d278bc1771d4d37465ee8dd118963c5450a8c809e2b3a446074f139d12303a788cb7f13ed3c3e6688e8f12e62bb2786cdcf12423a244b98e8c9e1725244a68f0992063a62630cd1d18c2346c783cdd318852d365a68ecc9e0b259c58b8dea998b123c6624f03937a30ea6e3cdc7198e0fec5d84f01981a310277fc9bd15993bf66e98eee9df331d477c4efb937a30fa77cc9bd1889364e3928d929baf3bd44eb89d51bae31d47458aa1154e323277bca6914e631d46224ef5990a275c4ea8dd919462a7c5528c8c9de72e4403784cf1b3d3bc64bf8cd112f228547478aec9ddf074c64f853f1ddb31347704eeb95d63852774c97915da3ba44bf8e89181e2bac6318c810a7e3132773cc4b18c63b9a4f6c9d713aa33b46598a9d17a52f8e5f18c80982330444f685e70bf2052a4f6c9e913da2bca774cc6f19b93b9e29f8cb49dcb299c5488a049dc72dec74f4ee192fe25e45774be39d2228546074c8593ae27542478c8497cf2f9c4c0897f12f23a446408a1f143a28546998c0f18292f9e4c0897917ba2bb450c8a17182a34ca562c05d08ae204c46885e704721cc432a8ac497472e8c5298be6973b29245ce8be29a4b2a444df8d2498fb26fc5448c7c9b97017422b881311a20db46e54edf80ba115c40985e7008a2b12657c471175232ba638c9d9025e22b46384edd950e110c3738c349db72c7c06188030c053b6658f88a10a26180a6d1c987098a09ec6d14ed795360d241f080b69dab2c7c2e2804f0c05356e4cc85c507ee235a58ecb1d0a6e190c6ad4ed393b21c8421a8c709da32a1c39080d318693b3e4c387210fa2368a766cb1d032a356a765c99904a6235a764c9d9020e31c2763c9d9053231c2762c9d9013e31c2761c9d90b8631c2760ca9b0aea02da75fca87080230d275ec98709b2368a75dc9870e02368a75cc98701d6368a75bc9870836368a600ca49173a2dfc5048b5b172a17dc22f87db1802096a675cb5b173a11c46754cdf97461cdc66f4a0f941e2e5c1504eb5941e2e5c2e54eb3974e295c1164eb1932e2e741c74eaf932e2e743374bab93762eaa756cbb914ba150a755cb9712da1eda754c997173a242a753c997173a14aa752cba314a612b2751cba314a621aa5d0cba1070d2f065e08a85062d3a865c98a0310893a7e5ad8b9d0f5930865ce8c2093ef2e745ad89f69d3b2e745ad825a9d372e745ad84b6980b29445ca8c0497632ec44b888dc9d33017422b88130bf2372a5accb190e421a0c5ac4b85974a29545c24d4d937e04bc4138d4c9d2f26fc221853d1a993a564df8327040e3532574c9bf0e421a046a64dcd937e050c6a64bcd8f7a06945e6859f0c9130e63de8c39034931be3de8bcd18dd319649983211b9a319266ac933064233545744c69926637346344acf926633545674c379266031c61b4c4f8642313c1c684889d270c8457480c70a5132060c38c810b0d3346668818699bb33740c34e91830e0a441834e8f830e10b424e4e8d849a15bc08c4cc999920a7a745c29f061a0ac2566c35f007a1c0c3ce4d3786be0b545668d3698770d7c01e8acd0c7930fe61f835e988b31141af4b0985aa11a458488cd00b12b2e16a803d15960fba649c2d5083a34da56bcad705a9318663082bb05a92c16582821d028131fe0a08c9318fd2b4656885bd0409330e1028cc3187530c613680731862215c0874c6384da318c0874e898066161a743c3cb0142158438e4c8d991a0f2a653c0a10d72329c38e4ced99da028256dcadb0a3e11a2742c66708d1323e0398c8f193931d663a87f09d071fc402680849d0300f420e863c9cff00f43e9879c96171a4c20f8b0a9cfb1a4c47c4e7b8d261d22597c52f067e2cba73cc52f01de2c2a73bc52f03f139d6297860a9ce714bc1154e718a5e080a557c12f0ea22aba522c12f08662912737c12f128129e622181a914f139b6221810514892d3e22186d5169d39ae22180e89cd3110c3364e6788860f4a732c44307b1398e193833714f12dce193807916e5398619380b9169d397e19387969cbb0c9c3764e5b864e08ba72cc3270155395e06187c9165d3956061827f1615394e06185ea9ca3030c0f74d8391421d5c6c14e4f9142133459749a79142208c4d34e4d91420b0a725c4c504162dca724c4c50e3e29126d6c4c50cb636b2513c4c5094e289a723c4c502fe2d3a722c4c511bd390e262871a9c8313140b64e3f898a149a71ec4c5046d38ee1a48535155d38e61a486db144d38de1a481b69c6b0d2406a4e3386921882718c34908a938be1a489069c5b171429c8d82930b171410c89849c5717141854e298b8a202a713c5c508dd38962e284de9c4714dc00b8b2e9c4314dc2a98984983714dc1008c1a9a5714dc4038d2a9c3f14dc3ea8b0a9c3b14dc3744e1b8a6e095a70cc5370bfd349e46885e706da052a608c8d10bce349c6084e178e4220845574e158e42003c53c4e138e4222345b94e118e4213d45224e0f8e42091c5134e0d8e42177c5a74e0b8e421d72704c7551835)) (q (ReplayFast.packedGroup 6 0x343c6248ad69ed731bc66e4a2b94563dac7c08c4a95bf31a44b28a409f03074c29f8cb4945728ac7c08bb714b629546e98d1b15be3dac7c08a771e8e3be46518c4b1f0a31b47ac8c6f0cea3e1c7c189af18d13e1e7c08a771e8e3be45158ca318963e146e98c6d1eb232ec6248b070706316c33a8aeb181e3e1c7a8889518ae3e247c54adf8bc62b7c1c1898b1a1e316c7748a2f14661cdc77f80f1112a244c7a68c571d0a2c0c04585b919ce2fac2a48c5095bf374c68d8a771e8e3be45158f8119463dac6258f850cea2bac56b8a2115be31bc66e89211aae31bc66e8a771e8e3be47c08ca318963e1433a89731d12373c7ac8f83135e31a26abcc0f1d1a3a247ac897b1aae07c44b08a4118d13e2e6aa8c6f19ba3a240888c689f132c1c1c18d1b176e296c52a8a2f146603c44898c831d0a2c0c04585b919ce2fac2a48c509f0f35546378cdd0e6e3a240888c6898db28ac6378cdd1242373c74689731d121cdc7a88b0d1edd355e6258f850cea07546aacd551342355a7c2cf471df229d45698ef518e632d465d853f03a6374c68d8ad715462aa46624f6b94ee3d1c77c8a2b1f02328c5db8aeb14ea3b847488f151dda373c5108a31145e28cc7ac89631ed628ac7768aeb1e2a2edc7c28b0d1edd3dae2478ad318e632ec56b8d1b1ba61cdc77f8b0d1226021c7b58b0919da2ee45818b7d1a561a744808cbd1f0626a41718ea49f0b3e1439b8f509f0b288453b8a7514b6295439b8eff1efe3de46398bb90d9e2f5c5468f4d171e054c6288c991d8d3e0e4b18d609f033e0453a8c7318922c1c1c18d0f145629dc7c18bd71f0a312c65a853f03a6374c68d8ad702f63d440788c831412374c68d8b070706316c5db89f114b627bc52a85a918a21fb421b835b1cca289c6368d01145e28cc22f8b0318ae0bd47424f85823e3bb27c1ca7714ea3e046398cc915a631246878a2b13a62f4c7c18c4b15d63de478a4f83960e0e0c5db8a7713e227bc65a853f023e05ec0e98ddf1ba639bc68d8ad71ea203c4489808719063a145648b8b0fc62df42da8ac69ecb2c1c1c18c5b176e29dc4f889ef196a14fc08f817b03a637746e98c791a362b5c7a88895010e315c7b28ac89ef315dc7bf4f819f0232ec2f1838318b628ac7bc8a5d023e3ba47768ad71896346c6e981d30a7e32d27c0c17b1dfd2d2e1f18b4b1c053dfe58689691be93df652d8a55001619047368beb16da2dbc6d04f69967604dc4d689c69c832c3c0f84f65869a3d927bcccbb0bc62edc52d8a551ef2074c6e98d1b1c8228845178a3301e2244c7a68f691d0939067bc81d31ba6346c65d8a2b0bc60e0c62d8ee915ae2aa452f8a771e8e3be46518bb714b629544f58e411ef2074c6e98a2b13a63ad2720cbd301e2244c0438c831d0a39046764eb59a3632ec2f1838318b63ba456b8aa314be29dc7a38ef919462edc52d8a5513d603c4489808719063a146598e4198a210dc1ad8e4118da364458182951d693de665d8a2b0a7e3de468d8dd3197628ac5db89f114b627bc52a8c43023e03c47a68c51144e10da7bdcf7317ad3bb65758f7717b93de67bc8a211dda2b5a7bccaeb17ba32d46258f77990225cc78a4f75996633b47b9c9d317a53dc64b98e889a0f26b46834f6f92d222fc6fa4f6d97a62f3a7b5caf91dde310c5db8a5b14aa03c44898f4d16123da66288b0318da0d6a7b3ca5914aa2a343994f6594ae29546c784411b0d3d8e5f68d8a9ec325944c74f5f99163a72616c53f15ae30b40e94f5d98963a427adca5914aa2a343a587329eb327c460189eb1dbf349c4a4894d129e3b7a7abc00d1e093d564b2897d12f619d46ab81d503e22ad65878f409daf206c6734f539d2232d46254a2b945628a451686cd016a3d3c6508a1b1a1e3d4c7a88ad71a36374c0e9853f196a261c6258aef1d22373c53a8c7315a619d460189f112f6349c76b8ace9ea729d46398a1b160e2edc53b8a5b14aa2254489808715923d4c6288b8b0fda2ad47428d1b191e04d46734f5394ea31cc0788ad30cea286c5838383130e32844f88c031906374c0e9853f196a312c7488aef1b9e25ec6938ed7159d3d2e7a58c509ea329ac7814ce798f2399c52b8a5513d6339c6c382a916a93d3e50d8cbb1dfe3d3c53b8f471df2328c50d8b07176e2be452d8a5518a23d447778dd31226021c68d89ed1e963a127a8cbb714aa296c62887ed14362b5c68d8895191e399452c8a55151a04d43994f4f81e23d36583838315f22c146418efd9dfa2b5a7a5cb8b15693b5e4d781111aa929064d781111ab12ad61ad8c6d021239bc64c8437170227c45be8ab5052a1f8c5e5854f1d8e290476b4ab596fa36445638ab51e93153c5e54eff8a963d1c5358efe9e8f2be468e8c611a363bf2724ce491e8b266454384c50b2630d27a1ca5b14aa2e3c6d24f41895e37aa76bce4b163e3b5a77cca7514d63be279fc9bd187d3cf6548806f1d2d364652d8a571b213cee50f8a1d1c193ce658887229e6f33642a54f359a1e152a799c90300ba34d47234f3196fe3a6a797ca19142e2d3a796ca691e4d3cae4bc897f19022bb255fcab3157e36ea55bcac3156e36ea794ca211c752bc65518ddc97b332845ec8af11c1930966bf8c251a7d3c9e2f189bd1a6e30fc624854a9e4b0ab45e94bf3841e29241628a09155a2aac6018b9d15ea) (ReplayFast.packedGroup 6 0x240402d8e511ce6026468b8995030635e40f88b0f0dfe387a7d3cca114822b3a56fc95f14663d647d18e6f1ed63d1c77c8aeb14ee346c7d08c4b19463e1433a88791d6a2b5c50d8c0f18de2b7c7444eb5936e26d46bc4fa39cde3dac7a38ef915d629dc7d18e6f1ed63d1c77c8aeb14ee3e047d08eff1896328c3668f85181e19d40fd8eb51d113e8e68d8dd303a614fc7d18eff19461b3478a8c0f18963a247c28fa58cea07ec75a4fa39cde29d46398ad30cea07ec65a8c4b1d6a2bba7d0caeb1dc23c5450d8ad69f2b3e047ca8cb494673dac4908dcf1d1a3a4450d8a1518963a247a5c97f1f1528ae59d810a92bf257c5158cbb14ea31cc56981b51efd2b165868f6e92bf28ac4af8a75197631cc5698ac5161a3dba562cac50e6e3d424afca2b12e632ec7b58f591b9e3a2439b895f1ea12b164b98cbb14ea31cc569867518de2bac5ee8c811f0626bc6344f9f89ca315a4afca7518e62b4c5868f6e9f3b32f47524a2b9cde3dac4908aeb14563d447ce8a151e2a3a347ac884912bd3e765158f511ed624845758f9d14563d447cf8849145228b47378f6b1eb2373c7448cbb1eb2373c7488c4b196a14fc0e98c49160e0e0c62d83c318ae32ec7ac8dcf1d22312c65a853f03a6374c68d897d12f629d46398ad303f631245838f6b124229dc4f889eb1a2e060c3cf8ac51d0a2c3c4b3810b1bd62cfc0068ac90c0a3d2a7cfca29145a28ac7a88cbb14ea31cc569867518de39bc7b58f9f1b9e3a447448adf1976312c65a853f03a6374c6248b070706316c53a8c7315a63e6462b8a2f12fa25ec53a8cbb18e62b4c43c81fb1ed6248453b89f113d6345c4ca81830f3e35e45628449161e3d2c5194f9f9eb232ec53a8c7315a619d463789651f3e35844d78c689f3f29d46398ad303f619d47378eb515dd3e766078e8d1eb221247b58e891dda29d465d8c7315a619d46378ade92bf32ec53a8c7315a631bc4af8c689ebf1394655cf5f19553e6e59e8ea89917322c6a54a339466042a517cd1b14ea32ec6398ad310f229dc6648c49160e28ba7ccc97d12f607ec7b5892113e227ac4b68ac516072c3c636c9671e8125b60c18d1692bf26bc0fd867513e227ac6aa8d611a2e257c27f896112da372a519cb3f15913e4e4b281fb0cea27c44f58d551a2e257c4b68959156a372a517ca2f0b4610545e98e8519b218142ed8ac9122a3592517ca75197631cc569887918922c1c1c18a77199235e46bd85db089233646418bd30a2a213c5644eb59aaa264c68b4a2b94ea32ec6398ad303f619d46378e6f1ed6248457589f113d61cdc3668eed181e3a347448f5912f625f468b89930306372c4b08dab135e31a26abc18303e13e365e985db19b139be737811f1f1a05ec7374f8d94ee3d1c77c8ca31f1a261c7768c4b1f0a355c5158f8d130e25e46e98d1b15ae3e0452e8eff1ef23ad26abc1d30a7e32d2515ca2b1f1a39bc65d817b1ea2029c53a8c731efe2b4a737cf8d12f228ac7378d57145e312c7cb8c4b12e625d47b589f118063a246e78d271f26074c29f8cb4945f355c7378f8d130e25e45158baf176e3a447768dcf144228bc5198c6d1dfe20f44898f231612339c0458b029f2f28847c5cad7196a3e5668d8f950a7d3e4e6e98d1b1f02212477f4c6d961a25d460189f11a4e258c53a8c7315a637d45dc8c6c9aaf39bc53b8f471df2328c7c6898712e625d44bc8a2b175e2edc7b589f114b6295460187371dda3a246258dcf1f0a349c4b18d5718862b5c5868df5177208947918ce70fda31443678b049f2b374c0e94e6f9f1a25cc4ba8a2b175e2edc65d8c49160e0e0c62d8e6f197631247c6898712e628ac7b58f95189632d429f873703a63a247c58f929f2b3e344c387371dd939be7a8883d1cde312c65a853f03a6374c62b8d1b1f2a28bc5198ce701162c0c4898e849f2b3dac4f88c031d12373c4248d269cdf28ac7c6897513e2300c7488dcf1092349a7c9cdcf1eb13d965dc84cf1bea2c545824f5d9b9e32d47ae4f879772133c6fa8b1519053e367b589211f1a3a347c38f651976178c1c18c5b1f2228ac7c68f6b12423a347c38aeb1e2a312c7b28f931f1a3dac4908e8d02f63e1a7c9ceff1f2620f47b28cbb1e46178c1c18a771e8e3be46518bb714b6295456b8a2114ba2aa46218dd31d6a03c404389d319062f4c6288ced02122df41718b8b1cde0d346bf4f939a36374c0e9853f19693e4608f8ee89ecb2bac78a8c4b14ea343c6248f6518e53e3e5fd866a9f1b3e3405a8f86995b32b46284f8985022b227c6cdcf1d22312c5db8a7714ea286c50a8a2d145231bc66e86cd1d1225fc65a853f03a6374c68d8ad719763d4463980f11226021c7a58ac89f0f2bac5158f591f0e3c547c68f8919763e1c5db8d5710923bfa7c6c1d30a7e32d46254d579ba6346c2f1838318b62ebc39b83551dd22b5c52e8a5f1b7a149467382251e453e265758f871e2a312c6878c49196a14fc0e98dd31a362b5c7c588491ea13e2e583838318b62ebc5db89f113de1cdc6ee8ce7044a315a7c3cf87145a286c3668c6c9f0f1b344248efe9e97286c583838314b6295468d8c831e963a12636ca7518e6343c5d78bb714ee295c52d8a55044a21247a88f811e46339c3f6864f18a22c14140877f15922c245be82e3069a361c67b8d7f056e1f8c5c38e169f03)))) (q (q (ReplayFast.packedGroup 6 0x3f2e6e98c5b026a0bbc62b8cb709ba09c46bc4fc99d12373a701c5db13a224547014f8794b629545ab8b8b1b412bbe7c68a75197631cc56986751d22373c7ac8aef12ca21245204f8d94ea32ec6398a771ea23ef47c64e039686380a7ddcbf108b131ee5c78c709f1b29d465d8c7315a63e3463d8fa918922c1c1c18ca11f763e1c5db8f511f1a29d465d8c7315a607ec53b865f1f622b227ddcc831ba6074c29f8cb5159d31ee7c38f511f1a29d465d8c7315a629dc63d8a5118d63de45eb4f8f94121d2c5f78f8f1b7531ee53a8cbb18e62b4c7c68fa90cea3124583838318f62edc7c68f51197629d46398ad303f629dc32f8fb1159131ee6418dd303a614fc7ae8f83036a3dfa7d8cb0d1f613e1e7a8874b1f1a32ec6508f871ba6074c29f8cb5159e32ec7a88f8d14ea31cc5698a7718f629446358f7917ad31ee7a8874b1f1a25dc4ba8a75197631cc569867512d23e1c6e981d30a7e3d747ac8f83036a37d458981f1135e13fc6d54f8794ea31cc5698fa912d2312458383831dfa296c52a8f8718f6320a7decfbd199131ee6cb8c7b18a13ea64b48fa89f073d644d78f831eb13e367a88cbb14ee29d46398f8d1f763ecc7e44fbd906e225c7bd4ddf97363a6a7e4ccbb15d63c546258cb50a7e074c6e98c49160e0e0c62d8a7518e62b4c0678a7719923bf452886e114122a347e48bb71bbe31ac5eb89d317a61dc4751800b19f639946118cd71b6a2fbc69f88a5099e2efc3048cb71f7a320a6efca8d14121b845288cbb189229dc4f88a7513de296452a89eb1bba377c67d8e65184639a46da8bff1b863a8436c8aae9f932a3450486e114a229dc53a8cbb18e633247e486e114a232ec62489f113de27ac6ee8a2719f6308c73484591b6a370c7e28d989f9331ac5eb89d317a610fc7e3c7711b322b747514fc583923a827e1c2811622042a7e0cbe11d453efe7db823c9f2721b46634ac798be2b1a4cfca51140e2e0437c8a8d133e3e4c5f74fbd98ae072c4368d689f773e345038b811ea23bf452c8a5514a21b8437c8a8d133e1ccc7c9cb6d1f73392411e4fab9746365a7c6cf511f1a3dac4908aeb1f56303c74688f31eb232ec65a853f03a6374c6248b070706316c53a8c7315a607ec77e8a770e963ee468d8c49160e0e0c53a8c7315a63bf47b582251f263d545db8707068e3a246418e85099e14146784fb998ae293c7dc8bb706ee112c6418ac916223ec27dcccbb189227c44f78ed71bba3b5c00585251d4628e46cc4fb39f6633227dbccbd1b463ed65b38afc9f670ecc23c8f7a9f632cfc0854faf92ca08946b04fad9dae14946cb4fab97023bf450586f9151a1d2c4cf8f6716da08f45278e48933f282c37c8f5b1957399475b4f8d9976312c7488dcf1f1a3d6256fc3b308f22f2a7c6cc4b15d63e3478a495f96f62bf27c6cc4b15d62f7450a8c8114ea31cc5698675194225945678e6f935e2e5e0888daa9b53345c5cb8da89dfb3bf45868e6f14ee3d1c77c8ca31f0a3e347ca895f1ede05ec77f4e6f9dfa257c4c38c4b023e3bb2783ccc3196e3c1a7c6cf8d14ea32ec6398ad31dfa2c347b74f8d92be05ec7a84efd95d63bf478a8c6f18d231bc7b58aeb1dfa303c4af8f8d023e3a242f1838318b63ba45268f15189629dc7a38ef919463e1409b8e6f1ed2313c5bd8fa31e460fe456f8caa92b302240a982e31ee9355e4be897b1456345c5878d569ebf0fe45268b7b1ebd3e8e4be897b03f625b458181f09ebf17dc7af4efd816a257a661c5e307062be46618cb71df932ae2fb8caa9f1b2bac7c68fa31e2a32ec6258cb50a7e074c6e98baf18922c1c1c18c5b14ea31cc569813712be256427683c3196e315c08f8a5118de27c44f78ddd1bbe308c546899f15be31a24cfca7714ea352469f86d902a62aba4acc95f02f63d4256fcbbf09ca341c6274fa3816a257a7c6c95f023e29d465d8c7315a621e40fd8a77199231244af8e6f1ed62bac4f889ef016a05ec78a8c0f1bbe3d446258e891f1a32d429f81d31ba63e8c5e48a7714ea32ec6398bb90bb62b7c5eb8b71151631c27d1cd79132a345a56fcbc919763124583838314ee29d463985db08922f5c6418b8f1e8604245458c709f1b35ec6b285a31f19257e4af8a7515be25e47d18a2115ae346c6e981d30a7e3d747ac873712b2212477f8c7315a606d47bf495995be25e44af8fa314422b5c68d8dd303a614fc7ae8f59196a2c3439b89691cde328453a895915a631cc77f88bf1a5624047c189af159d25664bb89750cea07ec7c18d551a2e267c4ac4fa9962a1b3c6fa4fa395be25cc7b58f471df22bac5ee8a771d1232046e78c4b1eb2328c7c28fa3036a3dfa7d1c97315d62f746408c4b14ee3d1c77c8ca31f0a07ec33a896912ee25d47378b0d1efe1bfc68b8d551bd6256267cc4ff19f125664ac81f095bf257c7a38ef915d629dc5198f5912ca2b7c50a8c6f1e2a312c6518f951f0a19d439b8eff109235844d78c689f4f112465f4adf92be28cc7ac89651cde3dac7a38ef915d629dc56f8fa7109225947378a750d9a3bfc6398f8115a6346c0fd8dd303a614fc65a8c4b15de25ec4be8fa29f4f3c546078c4b1d1225ec4be8ca31f0a07ec7d1cd17030607c4587892d1bd53d2e50d8f4a95bf2b7c6e981d30a7e32d44af8a331eb23e8c4b28e6f18962bbc4bd897d1f4e) (q (ReplayFast.packedGroup 6 0x28547ae8f5912ca19d47eb8f8b1faa35827ebca150cea32846258fc5159d3f5663789af18d1334e6698d3e9eab260c7cb4fb595de3dac5758bdd1f6a19d45778f711eb23d547768aef1ee23d644b28c6f1cde31a27dace891902312c7ca8eff1f96303c0da8f7e9eab259457786751cde3e1a64acb7b0cea2bbc77e8a4f151a325457e800b184634fc7aa84e515f13d864d88f60992b2bbc1778c9498b329dc7a38ef918b2328a64accc30876355262ccfcb1dda312c7c28fcb18de3bb433a8c6915de3dc47ac8f6b15d63e0c6078e8912ca29027e5ca4f1dfa3d6e50586f91f6e08f47ad4fc992fa25ec4368b110e0e387c4b681f09ee33dac6e78f7114653e0e7b589731f923e0a58acaef1772133c6958b151e993f361578d3e975b297452f8dba9c1327447044d2d99ae34b469f4a2f92ca35824c0c9811f2d3f4e7b48c4e9f1728847c54cf1858a288453b8a7514b6296452a8c5119e21fb464c843f1cca2ffc6f44bf997f234fa56ac6cf162a34aa734c897106e3312616cc6f14422bbc6168c691f173b847c54c2d959e32827aecf6b12423a347ae897918593f165758e911e2a373c7c14f6594ba2b5c7b24c5594122944546874b13d63d6c7c7823d0d8e2fc471f8c551b6a3f146e14d9186ee33c27c3cc6f142a2bac5ee8ca1159e31a47e7cf4b19013d0e5ab88911957282c6558bee95f3178c1c18c5b15f2315c7778f229fa33d347e88ac89f1b33240a980891ef52bbe53a8cbb18e629dc5778f8d1e8e3be46518ad302a625647018bd69e9316d47a44e5982a602245e54aef95de31bc6348f8d1cb232ec53a8f430ec231cc5698aeb1efe3c527a1ccbb14ea3e345468c7315a63bf453b8a0b149e3d0c6798afd16ce2da45be8ac91c062f5c1d48fce9e872bbc7c68e59109231bc7ac8dcf18d23a4272ccaef18de31a472c8f4315de3e1a679c00b1cca293450a8a09178633ca7c3cc6f18d228545758bdd190232847c381d30a7e32d45674f4395de3e3453a8cbb18e62b4c6378aeb18d23d0c65d8ca115de2b3c65a853f03a6374c5468f8d18922c1c1c18a7518e62b4c77e8a771416293c6c88cbb19422bbc5678cb518de31a45758bdd142a32045278a0b0a7e074c6e98a8d1f1a3124583838318b629d46398ad310f23bf44f58b7d15fa002c3208e65184639a456a8fd31a8a28bc5d68fcd196e320c1388fcb1af234fc44a8c589b232b247018d9117ae2ee42248fb719293d0e78a88bf1efd32567628b8f19053efe7468f589cb329d465d8c7315a63e345758f15161a3dba605c5a91d8d3f365058a5b14aa22447db843718a1343648a884f1a192bbe7c68a75197631cc5698aef161a3dba680cb8f1a0216a47328ec299b32a2c5b8cb871da52bbe65d8a751f1a2bbc6248b070706316c6398ad3026e31bc53b8efd15d62dc478a8c4b196a14fc0e98cd90786315c7af8c4f1f9a34145644cd999762bac5b88f15189632d429f81d31ba629d47c68aef14a23124583838314ee31cc6648ad31dfa336465d8aef14a2312477e8b7d15fa302c0058e5919f6308c7df4cd99592380c66c8bd717a62a2c64a8bb90892320c5c78c711d8a042465e8fb51e853f365288b7d15fa302c0058e5919f6308c7df4c959f1a32ec53a8c7315a621e40438c949f7f29444f58a8d0bda335c69f834d03822d425b8ccbb14ea3e345e18aef14a229dc6398ad31dfa281c5b88baf1f7e281c50a8a5116fa2bf40058e651f993efe5648e0317ae0ea47df8bee96e32bbc5038cbb14ea3e345288c7315a63bf453b8b7115de281c50a8bc314a23bf45be8afd001639946794b719592380c5eb8a8b1b222ee45b88fb71d8a19047cccb6915f936467c68a7714ea32ec6398cc915a6380c66c8bd310f2021c64a4cf38bda3f365f78cf31f992dc65dc85db1d9e2f5c5b88a8b1da5346659a8c1c9fa72ee42248ecf16ae320a7c3cefd1976312458383831f1a374c7c38a7518e62b4c43c8a7719923f4c2f68dd31a36281c7c68cbb18922c1c1c18a7518e62b4c43c8a7719923bf45178fd1190603c46bc8bbb082a09c47428cb71b2234627e9cac91c0633645e9884f0b46358a7c3ca07177211245f78c83047a2d5c6d14d19992a2f4a6c8c7e31b221b640458ad51a313f465ab88911fa23e1a7e7cc711d753f466d18436945f374c7c68cbb18922c1c1c18c5b14ea31cc5698bb7145e3e8c62b4aef997629d47c68c7315a62bbc5868f6e95df32ec5778c4b1f1a29d46398ad30cea3dac4908fd1151a32ec65a853f03a63e3453a8c7315a63bf453b8a0b149e3f3c5278a151ba63e3453a8cbb18e62b4c33a8c49160e0e0c77e89eb16fa2bf400586411cca39a456a8beb1a8a3f4c5d68cb709da3e644b289af1ab13e665db8a151ba63e3465d8c49160e0e0c62d8a7518e62b4c7b58f591b9e3a245178f9918ad3f4e6118dd31f1a32ec6248b07070629d46398ad30cea3e1c6418fd312ca26bc4248d609fa73e342248a15151a29d465d8c7315a621e46248b0707063dac7ac8dcf1d123f4c7b58a151eb2373c7448f8d19763124583838318b629d46398ad3069a315c26e8f989fa734fc5d78fca9f9f2b247018bd707523edc7628b6916e23f3c57e4fd19d1a3d644b289af109235827e7cbf51d7535663958d58975b282c5468a5714b229541778bad0e661b647e6c3a91795) (ReplayFast.packedGroup 6 0x31ac5678cc5179e26b43b88577161a2cec7518d2b001604cc6118d90962b39b476ec9991db936467548bbf1a7d3d9e5758cab142a312c78a8c5514423d845268a771e8e3be46518aef1dfa29d44b48f6715a631cc77f88f3151a31ac6628771087e3a8c7c78d91001632f42678b151e0e308c22c8f4d05d634fc6cc886d177e2edc0e58d689ecf2bac6558a1518963c5462a8f61149a294c6508f7f17722b3c5048f6918ce2a347b38b5b1f71340653b8a7518e62f5c5468f8d1a012ffe44a8bfe98ab17b47b04cc3997a3b12655cf6114ee3d1c77c8ca315de32ac6618eed18de312c7ca8f8518aa3bfc1e18af91ebe313c7b48c6898ab330c62a8f60998732ac53b8f471df2328c5778aeb17ba330c1e18af91f0e3e146258c8112f625f47204f8795de32ac66183c315f231bc7b08baf1dfa2bac5ee8f5f1f0e33cc5d18f4b1fa63202661cf6114ea330c7b08aef1f42312c7ca8fc51dfd3e867b0898715de2bac5ee8c811f42346c6e981d30a7e34647b08efd14ea267c77f8c731fa23e8a661cad318e63f1477f4d1995de2be47a581371dfa32847af8c6719e639645268aef1dfa32846208afd1f0e2dd468c4cab94ee3d1c77c8ca315d62f746558f8518963bb4640897b12fa330c7208aef15f23d8477e8cf3112a25ec4be8a771e8e3be46518f85091e3d845268efd194239d47a48b7b19da319c35b8d5714b22ffa720cf6114ee3d1c77c8ca31f0a3bf46508f5f18ce33cc7a38ef91dea2bbc50d8ad71a36374c0e9853f14ee328c2478f61149a3bf46508c411cea3d245ba8ced183a021c72088511c9a2cd47c34bcb8bb62d0c48a8c1a94b339f42b24f499dfa2df47a48afc97ff35a46b684af0eb207c2661ccab14ee3d1c77c8ca31f0a312c7768a7515a631cc77f8fc51ec132ae6558cc31ed62bac5ff8f6115de32ac7768c6f198631a452c8f6917952ffe7448c0f117e3dfa5e5caf91ebe313a684c9ad09f634225d1cf6115de3e1c5758bdd1942312c6408ba31ed2319a5d1ca07149a294c77e8a7516b62dec5d18ce915ea2f2c5498a0497472bbc2fb8a5915f132ae7b08a07149a294c77e8e5919e62a342f68ea315fa2d945b38e4919560abc1d48dc315822f2a720cd17166e0c74720810a94b322547d14cc39ec22bbc6618eed18963e5477f8c5595de178c1c18c5b1dd23bb46258efd11e6315452e8ad71a36374c0e9853f1969330e7b08aef1986312c7ca8eff15be281c4c381fb149a3bf452c8a5513d60b1437c8fab1f6e2e8c6dd8bb7047a108c5ff8bcb156e2aec751864112623b3c72d8d3d16ce2c645af8a0f02162e7c59b8bcc9f8b3bf44cf4cc3930e2bbc5758bdd19023e8468d8dd303a614fc6614fd1976e3d845038a1b15de3bf453b83b10e0e3f42661caef1e9604dc7b08a4d1dfa32846208e591f0e33cc57e8b7b16ea319c59a8c1c9a0f32847af8d0718cd3d865778f711ec2330c4248f589ee3373c5198f711d2225e47cb8c4a9ebb021c0854cc395de330c5108a151eba3d647b08a771e8e3be46518aeb12ca3f1433a89011f0a312c78a88bf161a34aa7e2caef19863f147c58a21142a31bc6348aef1eba3d644d78a2e9f8b330c50a8ca118963f145674e75949e2bf467481531989296e5858df69f070c7c6814cc395de3dc47b08a771e8e3be46518aeb17ba29d46618aef1ee23d644b28a771e8e3be46518f8315de3dc452d8f589f073bb47c18c6f18d1330e2478ad31f0a31cc6258eed19023d644b28aef1dfa328452b8a5513d6293c5468e59198619a47268e7515f204d470c8c6713623e6c69f82af0ffa38f46438b551a9538665278b7b09ca334c57e4e759ca2026402d8e751ce6240470c86111c5225f45058a1b12ca2ef45778f4f00b639cc4808a1b15de2d5c7e48f4c9e9f3d3c5dc83a911222f3c7a689d110da137423a8d671af2046c5d54f4f9dfa3284767864115fa2dec7a78d5718cd330e5778a411f0d3c1e2f183831e0d3ed609a84e51a7d296e4b2867515de3e1c4d78d609f072bbc7b88f591ed62bac7768c4b1f0a19d47c18a411e253e6e6508bbf09ca0d346338f9b19d93d865778f6114b6288450a8f5d1eb23ed45778a5b144228547ae8f591ec223cc6614fb59dfe29d46398a771f1a330a52dca7514b63bfc6398ad31ec229dc7c68fb494b729dc7a38ef91946296c7c28c4b1dda2b7c7e54a5b9ec223cc7da4f619ec229dc7a38ef9194629d452d8fd71ec1296e5698c731dfe296c1d9847919893d865778f711eb22bac5ee8ca114ee29d47b088f318b13d8677f8c731f2a2b4c625867519023d846338f8d14ea31cc5698c491929330e5d78a1514422bbc5758a7512ca06d4112810115f2330c7ea8a2114ee3d1c77c8ca31dfa295c52c811715aa045c50a8a211dfa3b845278d911ec92b565278a8d1b222bf47518b69146a1dc46dc8cc517ee3b227eaceff18e63e545698c4b1efe3c52764c4171d9136465468a7714ea002c3208cbd184611646e18dbb0db2105c70b4f6598de3bf457e8b7b189e3da46344ee195de3bf45758ee11e2a3d947d48d911e99296e5778a21142a3d747ac8aeb1f0a312c78a8963091e3bf452d8a551faa240402d8b1515aa39cc7a68fb118a204245f5866b1b2e366c419843f18f633127eaca151f0a312c6508fc5159d3ec65db865f1f6233b27ebcaef1442))) (q (q (ReplayFast.packedGroup 6 0x3c8459d86691c9a350a790cdab1e42264c5858565115d2b5664f8ea69fab327c6064c958ca22ff464b8efd185a385c5498e1118b3266475f4ebb94162a4c1d48f651d762dbc6384f6594162e041d48f651dba3ada7ebcfd71a1e312456b8d1b1ba6327c6068c36988f24e45f586471c6a36946238d9e97a32c3c4b385ad1bd61bfc6fa4f2193623c827ebcd0f18922b5c68d8dd3182e254c7eb8aa7193e34546068c411d1e2f747858d3315e631cc5698b031f963c8c6088a090a8a117c5e8842b1efe3a4c5248d4703562fd462c4bd19a1e312456b8d1b1ba6254c60b8c9f181a31047478bdd1e1634cc5538c7315a62c0c5e88f229faf343c6248ad71a36374c60b89531fae32546628c9f1a2a30346208e8f17ba3c2c6998af316063f2c7918c111412151422f8fd508563dfc7498a491a8e00445fe8b7b09ca27da7eacd1b1ba6254c60b8e8f17ba3c2c5798c9f1a2a34cc7e58c110a8a28246698aed149a02d4783893917463c145824c9586ea18cc6398a7319453166524811f16f633a25d5cb7b13ed3dfe64f8c0d188228547448a09161e259c09b8b351bd630e437f8f7f173236dc0d58a4d16ea156c5fa8d0297a3346c6e98953182e3a3c5ee8f0b15e6327c68a8d331f9630442a28a0919a62bb452680b51e0e24e45d18f0516093f2e587867512ca26bc7e54fd79a1e312456b8d1b1ba6305c4a98aa117062a7c4ec8a93193e34546068c411d1e2f747858d3315e6259c5878fd7182228245e885ed14a22c0c7918545175610ac602801117e228146438b5d1bca0a7435d8bbd1a953f5e5878967135e2f4433a8fcb9bd6355c4968cd11ac228542d68e889757254c60b8e8f17ba3c2c579854514122a4c5c18aa119a62bb41d48a4d016a3c1c6bcc939140a2db47674bf98ece2fe46de4fc98a1634fa7a7c17709f63aba5b8c41716e12ef65d28dea95df26bc5d7848b15dd38a624f84fb1d5d3c4e07380811e253ce63838f389a831c1c6a04f91816a3e425aacb3f1f37042c44188ae945f2aa45518cc51a3a39fc5568aab194631d2653cef5194e3bdc7454e55962e3952507c5e30706316c5af8ad7144628946998f0b1a7a318c29f4f0b9e16253c60a4b5f97ce312c65a8c630a7d34f65ee8e5b12f225cc65a8ad7189628846404e87937a3112653c48f13ae27546538a9d1d0d396e72d8ad712fe32d46258be29cb7286c6268f14995f2c3c4d68b3b0216214472689c69e572aec7958a1f143a32ba55dca19142e32be7858af29dd72ab45558a6114ba2fac70a806f18a1333e2388ccf195e3baa72ac3231a8239540354ab7975e1ddc5774be397c62f7252ccb3b135a04dc4e34dd79dea3bdc6eb4c1394662b5c6098bda9aaf26bc4b0811109a236aa5cbc9af12c22e5a7e2cb7b1f893d265db8d8a97cb282422f85450e4a36d45f28d8a97a3123c5e84fa3923227dc7e8cc2b1b9930ce2478c329e2f26b459d8f169f8b3f147714d199d3e3f161548e9a9f43302474d4b7396e63ae27e9c45f16f617dc5ce4ae7960a3c761bb8f1c9d57042c45788831d55363e59d8d4296c32e9456b8bb716c22edc5d28c61034e03c43bf8acd1612009c3928d8e96c32c146cf8c5116c232243f98ae69e972cdc25588ae9747282c5ab88911d9d390659d8b350956393442888ae9f0f3aa4457810b177e1e7c5db8d899b121c945844fb9826e3aa2678c00b1a053de65e7802319d93c1e22f8af499a725cc64f8cd29ecb282c1d48a93148a3aea616ca951536378a7daca8d1f693c067808e889d4f2f747808e8e99a7304c6684bff981a3a4a77eca871506384262ac9031b953efe54682ef1a7d3d6e0b48ca89bd337a477bc9bd1ded2b7e09b8deb1d522e945df8d8c9ecf105c7624d9b9b320aac6cd4cc795a609743198cbf198e2d1c6598a9f15913a267478aec9e173c2c60a4f6b993e34546088bdd181a31047474c119e163042519cc131de1303e64f8c0c945732ac5158c4b181e261c5198cbb19563dac7448cbb1956039c7b38f509d133a246e78f5910623d9c7a84a3394663e547ac88311dfe2b7c7ad4c0f99563dac5758c0f19563dac490897309a23efa607ce891b9e303c75ac5ad1eb13d9e53a8a7718e63ecc7ad4f05801a3c127afce1918cd3d6e5278cab17323d6a515ccab15d62f747488c811b9e13447ac4aef996e3d1e3958d529d9b273c7664f6188b236ea655ccab18de3d8453b8f471df2328c5778a2b1f0a3e2c7af8aef195628ac7a38ef914ee328c7c288791ece0f0c44a8eb51f2d3d7e57c8f5f189e3da46344a2b95d632ac50a8c4b1e2a3d9c4c48f6115de328445f896914563d9c5758cab142a312c78a88bf1efd28ae5468b0d1a5604cc35a867b159e28ac45f8969161a34ac35a842705d625dc4ba8c551ec2293453b8f471df2328c77e83c3112a2ffc0858d65177e2cc45e48cd31ce928ae57c8f5f18ce26b459d8a2b166a3a9c457891302ee3aaa7b3ccab1ec229dc7a38ef919462bbc7b38f951f0a3e2c77f8c2d11e628245468c6f1ec229345298f651ed2002c6278b5b16293d9e62a8cab142a3d845268a771e8e3be46518aef1dfa2bac6508a7518963c544b48f6715f23c1c5778f6715f232ac5108c4b15d6285478a8c551ec23bf47d48f4d14123de47bf8d0117723bfc1bb8cf09e0f123c5698c731dfe3d7c4798c67151a) (ReplayFast.packedGroup 6 0x2dec5f94fbb96ee3eec6584da39b463a7c4fd8db098ef31dc0084d79940e2e046bc8b769aef083c2a28c671a9a315a5b1c9b5136e374c4b38c5b149a2d8c62b8fb1112a0f0c1448d771caa2f246418b571d7535362578b0f12ce26b459d8e1f1a992d8e2a28aa1016a29345038b811e0e0ea45498d78995f251c7b28dd31a36178c1c18c5b18c614fc69e8ce3195e2d8c29f8ef1196a2b3a5b1cad717b632d45674ce38bc60e0c62d8abb1dd22b5c5118a251a533c2c5794fb1961e259c7d84d119676214472689c69b272edc4898e850fe6364a657c5e30706316c7708f911dc23d946e98d1b0bc60e0c62d8c630a7e2b5c50d8aed196a312c6408dd31a36178c1c18c5b18c614fc56b8cb517b632bc6338dd31a362b5c5cc817b145e374c68d8a0915ae29241078a5316b62f6c62085e30706316c631853f1a222cdc60e81631dc619445fe8c59151a3842688cdd31a36282456b8aab155a29241078e9f0bda351c4fe89fb1dc619441948c2b17f60fac5878d1b15ae259c2f183831a22320c6948ce29d0f375c5338e86988b2d6c56b8a6314ba347449c801117f62ff46228ee515222d8c3998a7d13ed31165878967188a0cd45854ce39e4612bc44a8b0b0aca042a694caad155609ac6948d4b1522338a74fcb7b14a62d6c32380111dca2ff4670877b1d3d32be6e98d1b15ae2a3459d8dd31a36298452e8a091732178c1c18c5b14a629340bd8a2f1a22320c6578c5708be09ac694823d015e392464c8b6d16de3692657c895195d3d967b28c9f18f534465878d111b2e1ad278dce7f1b123c6a502ca051271398e5bd8e62940b3bf45024ebf8ca22ff475f8e109b1329a45804e3194ce2c027e9ca07016a3f4a7b2cf651886327c4a98c17192a3c2c5798ee11e02281c5c08b99149a38c47808b0f1466259c4d68ba11e4612bc70f81331fb138c65ff820f16f638c46d14b7794122bd268cc16316ee3462718c16313f638c46d84ba1974226b45268b990a8a2cec5038b0f15ae117c783893900222e8c6438b051b2e04cc35a8ea919ea2efc5db877f1b113d965878c43193e28cc56b8953182e32547858af312ce3b847808b81140e31c479184af1c3e1ad452680b51eca2c3c4b384af1c3e04cc4d68fd89ecb2ffc1078da302c627ec61c8db1166e24e40858ba30e0e2c126d1cb7b16b629347718b9d17fa20cc62c8de098e3327c7808c431466281c05a8fd317fe3e1e4d68ba1016a29342a28a07161e2b5c59d845f1e0e24e40088ba3190e2c146cb81330d6a3e1a5d0ccd1181a31027e9ca4d0a8a2dec7e98f0702c638c632381ab1c622fd45d08d029dc33b846388ee10bc60e0c62d8c631b463d9475e8dd29ecb14fc65a8973159e33426d1ccd31dc131c66698dd3141e346a75ec9771a36178c1c18c5b18c614fc69e8c11135e16b452d4faf895e3ebc73c805a9a9b04cc4e34a5b962625a452d8d611202387c37f8d2a9fa3387c0994a5b962625a40da892d14b53b867708dd31a36283c7708dd31a36178c1c18c5b128e318c29f8d3d18223f442f1838318b635347744fd19dc2374c68d85e30706316c6318ad7154633146e98d1b15ae286c576853f196a312c6408aad1556328c63a8bdb159e251c6e98d1b0a7e34f460884d1161e2b5c5128a231e162bcc65a8bdb1882259c68e85e30706316c4d78d570cd2240402d8e4d1b2e387c7398c83174a12bc19a8f4b18ae311460e8b9116ea3f646338a47004e3f444fb4b239b2e04cc6a149a79362259c4a386110cd224046ad8e4d134e387c5928d42934f39344b38b1b04f22c8c4d34d8f9c9237326a6c5e30706316c631853f196a3bc45678b0f1ba6346c68e8ef51dee178c1c18c5b18c614fc65a8dd71de2275c4ea89bb136a25fc4c58967135e35346c785e30706259c7a38cb7128e346c62d8c630a7e34f455d8d1d1baa3af46388d1b1a3a20c473f8b99135e2c3c4b38da31c3e04cc7ec4c719676259c4d78b0f128a35844968e1f02661ad433d8eaa9d7b319c75e88311cfe24346384ebd8bc60e0c4b389af128e346c62d8c630a7e34f455d8d1d1baa35845d7884918e239fa6c7cc57044a12bc7d78e1f1cf22c2c5cc8831026623b42ca8e7f08ea350450586f9139e363c6418c4518ce2d5c5338b5d148e3af47b28e3a98e31b346388c8d1d1623cc70c8a831d0531c65238b7b154211e4675800b15f9368e68d8d1d174a003419a8c83188a2d5c1bb80e114ce2e446cf84370212368c5578a4308f231c2755cb351d55353658789671ba6346c68e8dd518b619a44808e4d1b2e387c6418ba5095e0cd45ab8c57188a299c5c88fd91d06319c7458027191a01f45478d4d0b3204246444fd195223f427eccb3b138d3b864a98c17192a3c2c7708d3296472c8c4e34ceb992e33ac4fb802714f1398e681800b1262325c67589f7004e398a63dcc0d186d365e4b3800d162e387a7a3c9af02023d1a7eac9f7004e2c0264acc9f1d4d3b867708c9f15aa28cc4a38c1112a6305c7858af3192a327c7ea8c0d18813f566688b3b1aae19a47268d42992b32547ea8c40992b310c56b8b0f193e259c6688e8917fe355c2688b8114162d6c480805b1c3e39cc5238b7b095e00347a58f23160a30e42388b5702c632547714fb1895e2c2a770cc9f181a30da644cd9f1b4a15446444f2193622cec587896709a2)) (q (ReplayFast.packedGroup 6 0x316c631853f196a3f5c50f8a1d1a7a3c2c5798f9918ce2dec523847112ce26dc4dd8acf174e26bc4eb8bd313aa347470c8967173228c439b8e510cea37644968d609ca32dec52389b5136e3bd47438ef71cba33ac424800b1ac23a947288bc90132358a70cce190cea3c146ec8f4715de320c5d2892d196e35844188d951faa2eb43284e1996f6275c4ea8e189b2b133c1bb81171b1632946ca4f998a7e32d47788acf135e26247388d1b1a3a26bc59d8e2b12ce3ae47a38cb7022e2bbc4eb89d51baa1cdc7cc89af026e3f627cccef51d0e3e6477b8e83147e3a2c6468479082e36ec3358ed3171e2d8a7ccc9d713aa375477a8e871dee3a0c7458a8d191a11e420b8dbb08b23e643354ba7974e04346a88cb69f3332f47cc8ed29d7319a472689c6975b2eb45808bcf152216740138b8d15d12d8e5918c8296131d2c69f4e2b9cba3bd409b89c69aa304043958f471aa238ac3084e71961e259c41888491ce2016c6b049fd993e27f463d4be59626259c78e80811ce639e40858f9b174a2edc5f28b0893fb338c64f8c0d13fa287c50e8ad51e162bcc5b189ad1f763a4a5b1c9fd19c6327c6068a1f143a2b547858af316c627f46718c9f1d72287c50e8ad51e162bcc2158a331fae3114791854508be3dfc08f8a4d1412304c519854508be3c1c3238939002206ac71a8c8717ea2f8461c8beb162610ac6308967166a3f4468f8ae71e3a047c5268a211b1238c478d8e17152631c45b28e7496c73a4c7ddc20f14922d6c2158a8d18e132162158a49041e2d6c5468c70975b38c478d4c459626259c2578def1c9a38a25f0c11f0ab62f8278ec081117e37e272ece3118ea39fa75ccce3193e28547448c0d188131c65048a53023e28146d84ae7895e00345738f229bd328547448c0d188127f664f89fd18f537665878dea93fb27f47b54faf92ce3eba70cca47151a04d42728e1913ee054c6158bfd191a0abc6ec8d49150a37a262cc9cd1ab92e7e54b8a9b173d27f64d78ce3193e285456f8bed181a31025f6c5ad1d112b7e50a8a5b1d12303c6204ce399c632565078d1b1ba6254c60b8d33192a3c2a657ca471cc52f865268b7517c22bd2671cce3195e178c1c18c5b18c614fc56f8ad717b632d45674adf8a7e3bc465a8ace9ecb246442a8e149dd32bb46268c80945f26bc5cb8a5b1e3d338e6578c13193e374c4a385e30706316c631853f1a7a338c5178ebd1dd228bc6578ebd1826327c4a385e30706316c631853f1a7a338c52e8a631606315c7b28b9908be28242a28b0f12ce2934783893917f637ac5d28a8d0e653d962f1838318b632bc6098c9f145e2c0c62b845f128e318c29f8d3d19c6151465a8bdb155a2aac5308a5d1eca316c5818c57161e259c0fd89ad16763c140858bb718a62fb456f4f659d3e319a774cad71de23ba465a8d77140e2c0c62b80b51eca319c5248f0712722e8c7828c829ecb117c5878a0712ce04dc4d68b3b1d523c146f58bbf19062e945d18939056e3d946db4e9f96b6117c504854514a6293474f8d4713fa27ec771832918562ff41f58c591bc22a442fd8ce102d6352a75ecc13193e374c2f1838318b6318c29f8d3d128e19d46088ebd18e226bc6098c9f1ba6251c2f1838318b6318c29f8d3d19c634744b381370cea3f5c50d8ad71de232d45878b031eae315c6418deb16ae282c448892d1ac22e644188ba31d72194415b8e5d19323f646338a4708e22dec78e8fd498e32bb465a8c4b1aae32026acc9af02023562657cd1b1ba6327c63d8d1b1ba62b545178947195e30446698c9f146628bc5818f2312a6305c56a8f0b15e63c046218fd317fe2e846384ee199a6327c05a8f00995f346c6e98c9f18f6346c6e98c9f0cea355c6688c0d188128be51785e30706316c4a38c630a7e32bc7708cd31ba6346c69e8ce2945f283c68d8dd312a6305c64a8eab9e1634ca6d1ca4d14a6368a770ccaf0bc60e0c62d8c630a7e25cc6688ee11d56334c65a8acf12f22b5c2f1838318b6318c29f8cb51aee28bc50485e30706316c4bc8ad718c614fc65a8d7715562ab45518cc5194631d4589897312ce020445f8df91bee39c47d88c6718ae2d6c524845f188a294c6a389fb1dc62ff462c8a8d1bc128be517817b058a29345bb8bf108b223cc5d64eab995e346c6e98cd29ce3347c7398e71128a2cec7554be197c2340a5f9ca4d14121514783893903562fd45468d0316ca38427b2c9fd1a9532be2f1838318b6318c29f8caf1eca3bc465a8ace9ecb3d946e98d1b195e178c1c18c5b18c614fc56b8bdb196a2b3a6d1ca091b453f467e88b34995f32bc4a38f651ba6346c2f1838318b6318c29f8d3d19c63b845f98caf128e3d946e98d1b0bc60e0c62d8c630a7e34f46718d1d1baa3b847eb89d513ae3bc477a8c851dd23a1c65a8e831dee3a2c6468fbb0bc60e0c5b14fbb9e3609cc6bb8a93058a29446bc4bf395ae286c5768cb5189632042f1838318b6374c68d8ad717b6318c29f8cb51aee297c52e8d3d13d23c2c5f98a4d14a6178c1c18c5b1ba6346c56b8bdb18c614fc65a8d77155a2aac5048fbb01ce178c1c18c5b1ba6346c56b8bdb196a35dc5878c4114c2297c4d68b3b1a9a344472085ed18ae33d460e8b7718ee364a7ddcda318cd2fce5178bf3149a2c3c4d68b3b1a9a344462b8cf501962edc7dd4bf398ce) (ReplayFast.packedGroup 6 0x288466e8a1b1e1931864908cdd98de337268ecd1d1a36374c6308eef146525364a689491206253c74c4bf392a6305c7554d77967e33d2774cb3f115d304e74a80ae9cdb2d745488e6c9dcf25dc4be8ee717c53d865f88f6096bf25a45898f409eb710fc6cd4b4b93a22d2a7bcc48f1ef233b454e8f5a9b47282422282c51b693e465c58c249e5735b42058d6a95bb047c5498047198a1dc41d9843f15ba2bea7ebc8e91c21260e4d88fd89cb71c246624add95ba36ea57fcc0d186d27f62f1838318b627f45548aff15ae3bc4631853f196a2b3c57f89fd0bc60e0c62d8aa915ae25e4631853f1cb6260c7eb8c11196a312c7958ef1154a2a9c7c88da315fe27f42f1838318b62aa456b8b5f12f2318c29f8e5b13063f5c6088c131dd21dc47c88cb518963cac64f8ef11aee353462b8a4d14a610ac5468bf3147631c26d1cc67041e368a7ebc9fd15522bfc56b85e30706316c631853f196a3bc45678ee90bc60e0c62d89fd15522bfc56b8b5f18c614fc65a8c4b130625e472d8f2b1826327c7788fd71d7a26ec6338ee913fa2aa457f8ad71306178c1c18c5b16be25e4631853f1cb632d46258f2b1826327c5538d1d1baa3a0c5528771195e2dec5238c5719d208940058641192e27dc5df8f65095e259c5878ab51c3e329c17583b11ad126ee68e83830ee226bc6e98967137625fc4db8c5b1ce22cec6a68d971c563ae462b8c83087e2adc26783771e8e2e9c1358cb1196e11643538d9513ea36b275ec9af1dd2178c1c18c5b13fa2aa457f8ad716be318c29f8cb51de234747eb8ebd18ce2e642f1838318b627f45548aff15ae2d7c631853f196a312c4c189791cb63cac6098c9f16f62c3c7d78ab318ad3af64d7897f0e6e39c459d8e2a9dd32bfc2f1838318b627f45548ad718c614fc65a8ef11dd22b3a6cbcd9702663f62774caff0bc60e0c62d89fd15522b5c631853f12fe25e47748ebd13fa2aa457f8ad71306178c1c18c5b16be25e4631853f1cb632d46258f2b1826327c6e98aa71de235dc6eb8d411bae178c1c18c5b13fa2bfc6098aa915ae2d7c64f898312f2318c29f8e5b196a312c7958ef11aee281c5c08a4d1e0e06ac5fa8ce9151a2d945024d4198ae3ec46a6859518ce35045248c8311222a342f68d789baf178c1c18c5b13fa2aa457f8f9115ad3af64fe8aa915fe2b5c2f1838318b6318c29f8cb51de22b3c2f1838318b627f45548aff15ae2d7c4bc8c630a7e396c4c18c1112fe3ba468e8ebd1bae27f45548aff15ae3bc42f1838318b62d7c631853f196a34746098c9f130625e472d8c4b1e5639fc6338b5b135e2c3c5c08a4716f6282c5598c571f5e2e646748a8d162a002a73fc9af1ba6259c4bf8c5b1ce22cec6a68e7f1d72315c7a38cb7121a1fe41d986cd0df236ec3358ba31646320a57fc9fd15fe346c6e98953182e32544c48d151a36374c64f8adf18f534566998f0b193e240c68a8dd112ea2b8c6e54de98b3a1cca56fcd1b1ba62b544a38adf1822254c60b8f0b15e6327c64a8de91ce627f468d8c951ba62b544a38adf182237a408f877112a6305c7858af3193e2a945538fd70a9632bc6078b3b0a8a047c5268a53161e10ac5198c6112ce2aa4504845f17ca3c1c5f08647127200440d58c391c6a2fac6438bf51fa233a419a8ae716ca3b945664e73991e39cc4d68c449bd3374c64f8de89ce73eec6074adf95be3252559ca8d026a139452589f718560abc7da8ab31a91303e6068e9295bf26bc68d8dd3142a2b7c5f68c0f1881371e1f18dc6992b346c6e98c9f18f632544fe8d1b1ba62b544a38e7318223e1c6478d1b1ba6327c4a98c1715aa3c2c5798aa5154e3b845ff84af12ce2c3c70f8133135a38a25ffcbff041e368a7c3cd1b1ba6325456a89471ce630444a98c1713fa2b547858af3193e2a945538f8712a6305c4fe8c9515aa3c2c5798cd3193e3c045198aa917413e1e74f8bfe97432e847c34e73992a346c7398c8f095e374c64f8967161e3ec470f890118f632546698c9f146625244a38d571be139ce68d8dd3193e39cc6068c409ce732545878d1b1ba6254c60b89fd15aa3c2c5798cd3193e3c045198967154a2a9c5548fd70a9633442688c0d186e355c334890100b639346cb8e1f1ce62c147a58b57112230e44218b751cc626bc7ec4e6397fe11c452381631cc633ac77186cd0466002c13487ed18563a941f58ab116c236a24fec9fd19c6374c5078d1a99c7338c50e8a1f13fa34cc7858c9f1d4d27f62f1838319c6316c63189fd1ba6346c5108ad7143e287429f8d3d1e162bcc4a38f9918223a1c778853f196a2b3c52c8c8518cd3a1e4eb89d51ba6346c68e8dd51dea3a1c77b8e831d163234215853f196a316c4d58ef10a7e32d4215854508be39746338a93170628245678c411ba62c3c08f8db7188e14fc4b3800d1fa22f8460e4c47990609ac2d48b8f188e2db45268a049357315c7788acf1aee353463385ed1cbb2a4c5c18a0916b629245028d469f33178c1c18c5b13fa3e6462b8ce318c614fc5108dd31a362b5c65a8ef1159e3f5c2578225135e3bc44eb89d5137626d468d8d1d1baa259c5878d4d156a3ec47d78e7918ce3bd47438595173220c44768a4716f63bdc7418d411cba11d47458c8311e626ac64685a9171e330c57e4f9999c628844fe8dd31a362b5c77885e30706))))) (q (q (q (ReplayFast.packedGroup 6 0x31245db8d95196a14fc55589fd19463af419581370a9607447928ba71d02304c75e896718c62cb45a38f4118fe0ddc6184c139ae2272c7584c43989e26ec6088f6118863a045968b47174e31fc792835d1862154456d88311f35310e77c8c49176e2aac4fe8ca31d7a0cac2a58f611d022e9c4e24e9f920634cc7858edf1376313c4d88caf967a3af409b89c69ec3318c75e8f6116063af27b0cc3106ee30167ab8c7e9e4b3af41958aa915463c926cac9f51d7a04dc5ed8c4b18ce26ec59e8d43182127d677c8aab13fa328c75e832b17b62aa455189f5176e36546258a51180a3dd47b08aab144a365462589bb129a288c60a8af3155a3a7c6574f6198ce2cf40e885ed1e4a3be475e8c491556328c5db8a25137625345118c151a66282459e8af303f6152c5e48ba71d023d845cc8b0f02153c964e28cff16863c92657cc4913fa32bc77dc54b05fe3bea657cc4913fa152c6578a89137a30fa657cc4913fa152c6578ef9144a365462589bb129a288c60a8d33161e2aa45518aab194630147ba8b3f15e6083c5e18a5113ea2edc5ca8ebd065609743718c4317b617b45678b0318ae304c5048b5b14c629745b48b6b14fe27dc75f8999180d304e6098ba500de31fc5a38cbf138a06d443283e317922f3c6978bd317260a3c28c89e31a9e2b42657c9bd187d30164fe89f51b2a312c5ed8c0518ce32bc624854b137a30fc5c48495151236f42f6806f182532be51289bb129a288c60a8d33176e3af40fd8c490a96288450d844b1d022c3c59d810b19ea32ba602cc4913fa152c4de8c3f092a28946ca8c4b137625345118c1515e629445bf89f717fa004461582af155227041948e37041e2a2452885ed180a35241478bc09d9b2734758494b961e37aa7d3c17b15f937561568cfe9b2b3be465a853f13ea2aac62489fd1946152c5548aa3144a288c6ca8e61015e17b45468dd51f4e3a044a5865f1d9a3dd24a5c9fd1892152c7d38e81141217b45118a251b2a39840578a8d1baa252c1688e0d0a1624e45288cb50a7e318c4fa8ebd18fe29f45d28a51137e273c5a68b85177e055c69f815f15e929f661f8a7d11e634fa7d3cef9144628946ca8e61015e17b45468dd5174a38342858a51196a14fc63189f5176e2aac6518ebd065609745548aa31f4e3be45468cb50a7e318c62d83831556328c5e38bf912b234fa7d3cf75174e3b3463f8b471f4e2c944e24ecd974a27d462489fd0a9601bc09f8c3f1d9a30c26caccb50a7e318c4fa8bb71d7a033c4818d95175e0fe42968c3115a212bc29d8d669b2b32d429f8c6318b60e0c4c58f2713fa312465a853f18c6316c1c1854b1b2a3a046568bf9151a240c75e8b89182601bc7828c7e9827304c6ea4cad9df22a344818c5b070627d45db8aab19463af4195825d15522a8c7ba8dad174e380c63f8bcf17a632b45c8806f1baa0ab40578cff177e3a52656c98b1e4d2fe64c58bf89b2b2944504817b11e63d825fcc4951e4d3d8652f8a5d1ec2329a4fac5ed18de27d45fc8c691b2a32b46deca25137625345118c151a663af46218f05160631fc62b4bf99df22aa45518aab189227f46518a510a9626f461f8bf91eea365475e81371a0a23cc5448a5114be29746de8525184634fc17f8e8297f32a2452f8a5d092a2fe26cac9fd1892152c4de8c3f0f0e2a245318a5d144a288c504859d0e6608f40578e47190e27e24facef913fa31242a589bd187e2a245288aab1946289451189f5178e12546ca89fd1892152c4de8c3f13ea32b46cb8e2b18fd365e6218d9712062c0c75e4d979b2e315a6cace0d0a16256469f49f59df227f4624854b1d0226f461f89f5195a2aac6518ebd065609746218aa915463dd47018bcf17a60ab46ca89031b5a31fc7d78bbf0f0e33fc2d98c569f5f3be46248cad1d7a09744fe854b1d022aa45518aab19463dd44de8c3f13ea380c5e78bd3055a36544818dad18fe2a247d78bfb1bd2365458789029bd3259c75e8c4314c629747a08c57141237a27d7c903056e2c3c48189671d7a310c6f58f41174a27e462b4dad962e00347d34d9598de29446568ebd065628945118e0d15e6194478589bb189632d429f8c6318fe1f5c5a389c519fe2cc459e8bbf06ba313c7388c3093eb3be45448a51155631244fe8ca30a962aa45518a5f14ba28945118bc913ea3be45e48a8914a232b45558c4913fa328c2a58aa9154638ac63f8d9512062a245288ebd1886297c52e8dbd0a4a308c69f8787156d36567408ba71eea12545c48d9493eb3834335850b1b7a34fc7408495174e3dd26cacb7d18492e9e75e8aa91546213c7018f6c956f2c0c62b4e2b92063c1475e4fa7968e1f5c7d34d978a8a30a2738c5f71d3926de2a28b76994f36d44f98af49d9b3af45a287271d9932b64de8cac956b06247664cad989227f42a58c3f0bda298452e806f152232b46ea4f259e4a2f3a657c0811e3d3a0e6378ebd17b628945118c4f18ce26ec65a894d182a14fc6998b03186137565318a5d14121cca4ddcbdd1442286c7bb4ebd9df22aac5548aa3198a328a7b1ca6114ba3d8c6284e9996fa180457e4c119a2630424a7cc9318e6152a777ca69137a30ea780ccd3193e3c0263ac953182e2bcc7858c9f1d4d33065028db49df30dd42a589bd1a3a3be44fe8cc114ce30fa660cd1d1df227f463a8cc09467) (q (ReplayFast.packedGroup 6 0x3bec1bb85511d022b6c7898b0f16a93bee4fa8f611e4a3af44b38efb189227f46318ebd13ea3d847928f0518fe3afc2a58a6114ba2e9419a8c51187e1fb40138b911e793bee5878dea9d3f2c0c6184aad97223cf2519cc4918c63af44fa8f611e4a3c1463f8967144a28cc51189491a4e2bcc75f89fd0a962ab45558a6114ba2dfc74f8efb16063af277dcc310a2a1f6c5878deb174a0cd46288c3f0fda33ac51f8e96984314ec1ae8d6c9f472dfc5c48fa29ec327f4624854b1ec23a044188c4913fa152c7b08e8118423af433a896510923582610cc6f184226bc6344f619d7e31244fe88f31ec226a477d8a8d0e962dec69f8ccf0ff93d8675f8a4b11e63d845bd8ccf0ffa29fc7da8c3096132a345844a7f844a3af433a89651ac1333e62489fd1d7e3bec5258a2514462ff44fb8e609ec32e6452f8a5d0e962a347b08c4913fa3afc77d8a4b184623cc69f4f618a4a23cc6dd4c2197b631246108bb713fa152c51289bb129a288c60a8d331ec23a044248a25137625345118c151a663af45108a1b17a23e9478f4c219d7e28944dd894d144630546998af31d7a308451289bb129a288c60a8d3318c63af45308a5d0ca22fac66783ad18a23c1463f4ccf93fa31242a58ccf192e14943a58a7e999f3a044248c2b055e0fac3288aab151a3afc77d8a4b144a26ec4a68a23182a34cc5798c631d7a19d45568a211436333c6a48c3116be35547828aed18fe3204775843b017a2b42610cc2108e23652610cc4913fa3afc77d8a4b144a26ec4a68a23182a34cc4b08af318c63af461089ff160637647ab8c31174a31fc09a8f6297b7288450d84d10b5a3c7a75fcef915522a8c5558ca31d7e3dd45ed8caf18ce32d429f8c6318b60e0c5d3898b17f2270c60289a916fa25647cd8f26980b31bc6578c4f13762f6c6338cb50a7e27d46088c0518de3be44e189fd15522a8c5558ca31d7e3dd45ed8caf18ce32d429f8c6318b60e0c5fc8a25189e26ec4a68a23182a34cc4fa8c1112c22bcc5d38e9f17be304c75e86ab04462fac6438d9d177a27e2609cc131316298c52f810d1b7227cc6148f26982704045684c059862301460949c398de3be45548aa3155627f46518ebf1eea28946578c4f137625345118c151a6627d4608896117b6319c65a853f18c62e9c75e80cf026a0bbc5be895918622b444e18c2697bf3be45548aa31556328c7ba8c5b07062fe451289bb129a288c60a8d3312c23af433a8e9f1ac22e645be8959149e35fc5ef8afc9d7f31bc5128caf189e26ec4a68a23182a34cc5ed8c67196a14fc6318ebd019e3afc6038c3106ba309c1778ad0980f31bc75f89fd1892152c4de8c3f17b632bc6338cb50a7e318c62d8383189e2e9c5308a5d10363a046038c7f1722221462887ed18862682603ca25137625345118c151a663af412e8dac9d7f31bc4fe8c490a9632bc75f8e81180e313c4dd89f518223af40fd8b3f10623d72603cc6f144a32bc62789bb129a288c60a8b0f1a653afe6378caf189e2e9c53f8ebf144a26ec4a68a23182a2c3c6994ebf98de28946578c4f137625345118c151a6627d460889611d7a37ac5d28c6f144a32bc62789bb129a288c60a8d3317b6319c65a853f18c62e9c75e8a6114ba19ac5f58c511e0a31fa53fca5f14ba32c2602cc6f144a32bc62789bb129a288c60a84af1a65304e51289bb129a288c60a8d3312c2376475e4caf9df22aac6518aa9154632bc5d38c1313ea3af409b89831e4932be7ba8c6f13ea32bc4d889ad182231a44dd4c4393161e1c7934c1385c6304a7c8c9671e822cb455a49c3977e3af4624854b1d3e35fc32784b517d636746f58ba5138630fc4d0ca891d2d36765308a5d16322c5c6ce8c7e9d3f3af4624854b17162e2463f8c3f162e069c6f54c13982627d46088ebd026e260a609cebd1376312c65a853f182626ec6258cb50a7e318c62d83831d7a2c3c74f89a1135237ac0068bf9151a04d45be8f9118fd304e5818c309f372e245448c249d3f2cec75e8137138d2e9e5d38b3b1df231bc5548aa31556328c74f8f7517b6319c6278cb50a7e28944dd894d144630546998c631d7a3e6c51289bb129a288c60a8d331eae3af27cdcc7f0a2a2c0c6184ba79df22aa45518aab19463a7c7ba8ba71f3627d46098f25188626ec6258cb50a7e318c75e8f0518fe14545818c309f373be46378ba715522a8c5558c4913fa328c74f8f75176e27d475e80cf0a962f6c5128a2318ce313c65a89bb0a7e253460a8c1118c634cc7b08e8110923e6c61885151809304e75e813713623aa2621cebd026e30444d88ea89f3712bc6b44ba798de27d45d38ef915522a8c5558c4913fa328c74f8f750a963e6c740844b13ea13ec618853f196a312c4dd8c4318212e9e62789bb188630427cdcef918de33745548aa31556328c74f8f7513ea3af40fd8a2114363e6c6218c6f1d7a04dc62789b1138d3e6e60889bb1896313c65a853f18c6316c79284fb186214543028c7f15b62c5c7898f9a9e4b28cc5128a231206350e76f8d3298873be451289bb129a288c60a8d3315522a8c5558ca31d3e3dd475e8bdb18863af409b8d429887319c65a853f18c63c1463f85151b2b2c0c6184e9f98de27d45198a2514463a7c59f8ef918de31245db8d95196a14fc6318c5b13ea2aac4fe8ca31d7a07ec2a58c431df2) (ReplayFast.packedGroup 6 0x3dde7bb8bdc9e4f324c793854b1e5a299c57249ef93e23a2465a8c6693e325cc65a8c6719a127f651589fc995724c462f8d7e94930d4c7164a77948636d2515ca2b14ee29246558b9913e227bc7768a77145629246558b9919e639644af4eed9dda29dc5bd8a53151a3ad45158a0914922d6c6558b9919e2294c5468a2b141229dc5248b5b140933c66788db49ddb3bb45758c4b1a3a23cc4af8e0f0c813e4e1f18f929d6b17b4515ca2b18963ad2515ca2b180634765358d1c94572a3453b8a4b14562d6c6558b9914e21d2c52988f312be002c5fa8c231cd62c5440a8dc306de36ec55f81171781347668e8f511f2933c658a8a3519e12bae6558f1315d5343e43681cb1abd29de53b8d0f19763f3c66b8f711eb226c44e38d0f19762cec7e74a7799ae29dc65181371f0a312c75a4d0f99ae28ac6878f9719ae29d46018f509f2f3e5c6258eb4980728ac50a8cab13e2300c4f5898c94eb29d46398a771f7a335c76b8af91cce30cc1958a7518e62c1c1c18a77194232d429f81d31ba6346c7d68bb708960ddc23e8ac919063a1459e8b47016235c27d6caf919ae3eb276bcc6f1d693eb65158cab173229dc53a881b1f5a3b5c20b85251eb6379a650ce6719423afc5674af99cce2be4583838318b6328462b81d30a7e32d46338ebf159d399e57c8cd7160e0e0c62d8e6719ae2b5c6e981d30a7e32d46258eb49ccf315c0e9853f196a312c75a4ad79a1e335c53b8d1b15ae399c66e8f511f7231bc0e88d909ccf343c68d8ad7177e29d46398cd7145628546558a7713e2300c4f58eb518de07445648e67145632ac5cc8a7714ae29d452a88d90896361c673873d0a4a186c3278d9919ee141421f8e3b19722e1c5bc8d7e9ccf26347a84cdd94ea31cc53b8fbc931b02044188e8d1dbd2be66558cd7145628545758af918963c544c68cdd1f9e3dc47ac89b1044a259427d8e6719ba3f3c66b8f711eb228ac50a8aeb15f2312c78a84fb136634044d8822512ca265c7a788190266347c729805b06fa354c677895d1ab6357413c8d209e9f32847a78ace9ccf399c2578def1c3e39341758c591d5d2be666e8fcf19ae3dc47ac89b1044a25945d48a2b14ee2be47aa898119462c947c284fb1e8219d409b8eaf03e2256c6a94cdd99ae32ec6198eb518de13ec66b8eb519ba31bc09b8b3b1d513ad65158a1519562bac7488f151b9e3ad266eccd719422abc7488dcf1eb226bc4d88c64955f31bc4d68c689d7f32ec619813718913ee65158a1519562bac7488f151b9e1a447ac4cd78bda335a57ccaf914ee328c27d8fb91f0934b65288a8d1a59335e75f8cd69ef7332438486991ef5335e5298a5119562e6453b8a7514122a3466b8a0503562d945fa8afd19d2054c5574c49935a127c7574e679a02399c0f8494f9892253a789ccdd1e253c3666e8f0c9a3b2c0468e4acb9892178c5658f351d0134de6248d369deb3bd477c4a279892289a6eecc491bb938e66248e3898df31bc6274aaf98922aba6f3cc491bcd38ee6248e3a9c2f312470b4e8d98c23a32707cc491c1d324e6248c9298cb31bc6324c6998de31a2651cca31df12b5e6248ad6960f31245834e0b98921212733caeb12ea25ec5f14d0195d625dc4be8be29e83259c7a04e6582a633126c8cef912b2328a75fcebf194236446338e6514ea32ec6398a771f1a32d429f81d31ba629446558b9915fa3a8c5b28b6916622df45ba8ac9179a29d465d8c7314ee3e345298a51199228245468d011c922f4c1578ac11b85364675f8e65167629d465d8c7314ee3e345298a8d141229446648c33026e32ac5cc8afd1d462d945b48b7d16ea2b246c88cb5179a14fc0e98dd31a022f4c5608e49055e370a732cc4914ea3afc65d8c7314ee3e345298a8d141229446558b9913e229c44f789eb0016190418f8bf519e633ec7328c231cce39ac70588151c7236d45f78d3f1b862d4451b88a50c122c545e08d9914762a747be8eac9a03312453a8cbb18e629dc7c68a09199230cc1958b070706274c45c8bd71a0233946418f5105022d1c6868d6e9b2332ac5cc8a5115fa2d945298a8d141232845678e49135a0abc6c84ebf99562e6453b8a751f9e3afc6198f8118e607ec09b8d1b14a2374c0e9853f196a3d0c7c68a5314122a346608a51194227ac6118e671a7e2d445df8d07159d33060058afd1d462d9451a8cc09e872cec65a8c4b15d62f747768c81189232ac72c8a51173229dc7a18cf31e9a2bf45888b7d1f1233d275fccab17322bac5ee8ebf133e3be45758ebf14ee328c6558ca1142a3e2c78a80811dfe2b3c7b48a4d19562e644f58add1cd231ac6628771087e2bec0058bf51846399c40a8d3f16a218246cd499f9dda3204073899f1dfd3f3e6378aeb17ba32846338c4f1f163f3c7764ebf98de312c6348ef914ee328c7b48f84989333746248ebf19562bac5108a1b1e263bfc75f8cab173228845158a5f14ba23cc7c74ebf9df23afc52389f51ec214fc65a8c4b13763044512894d14463054699896115e62aac62489fd19463af40fd86750a962aa45518a2114362c3c6ec8bdb174a24b419a8bd11aaa30fc5768a911f4632047ba89931dd13c962ce8ae89ec327d47b08f251d7a3a7c77c8cdd15522a8c5558c4913fa328c5198f7518c63af44fa8f611e4a3c1463f8c1118b607ec2a58a211436))) (q (q (ReplayFast.packedGroup 6 0x14fc65a8c4b1b323a446e78cf113be369c62a8b2d0eb20d4c6c18851021529263ac8a489a1333cc1ae8d0914ea0d743398b1d1c0129d653a8da7168a380253acad31d6a2cc453a89bf1e7d29d65258a8b06ba2b4c6798eb518e630fc1568b8d05fe33fc53a89f7109e194474084171da52c764e78b1c9c0334241ae8eb515a631cc61f8a751f2d342659f8d09167e2b4c679835d1206259c25789eb1d26303464f8dd31b660e0c62d8a4f153a39647328c630a7e32d46338e8f17ba2a2c75a8c731b4e2cb45998b4719060ab467f884f1d021f2c7008ec302660bac7b889af1ad230445d7817b1f0927ae4d68b3d1d5204cc73d8e1f103a2cb46d34a75920612bc5698cf3055a3ad46398e59179239a467f8e81103a0f0c73e8d689f2f2dec5258a8b05fe2e344fb86511da60b7457449df895e259c6798da7165a387a610ca151ba62b4c6d9838314962a2c6798eb518e60bac3398da7168e2d146418c3f055a0bfc67f8bc9109e3a0466b850b1a7e2ebc3388c21196d369e6d389df1ae13dc65698a8b153a36cc1c18c5b18c614fc65a8eb518e639642578ea913e2319c7498e8f181a2f7464f8e65149e374c6b48baf044a0f0c6088e8102f63e140058afd16d23ec4761859517721f2c7b88c829f0b33ec5048ca69c0333cc28c8a8b1b660e0c62d8c630a7e32d43e58ec51eb2240c79989f102ee1d647008e289eb3259c2578e1e9a1336cc1c18c5b18c614fc65a881d1cf634244f88fb112053dc658b8ae099af2e3c3e58ed2963b2d140c48b1c9f9f2d1419a8b1c945735946bd88bf0b4630ba777ccf11dea039c040898493fb3bbc4fe4ee794563b9a780ca2b1e0131d65158c749ecb28ac7b24ad594562b52675ca2b19d5334e5158cd29ed728ac7b54f3b94563cea799ca2b1e653cbe5158f2e987730ec4fe4e6194563982740ce8113f9318e5158c629bcb28ac6f24ce19456338270aca2b1c2929e65158a789bb728ac6ed4c3f987e27f25a7ca2b169d30c65158c30993f28ac64f4cbb95263b4a789c9c919fd3d4675a8ad30f0e3cfa700ce531c013e564428ae89cb72b4c72d8e58957f1b842228b769b773104539ca731e1d37560438dd494232cec4d68ea898332d7460c4fa19f4236fa792ca9117123c9260cc641183228345088e129cd72a445c88dcc9c8f28ac7234d8b9d1e3c3c5ee8aba97db0bfc79f4a7189fe3152695ca1f1dbe2bca50aca2b12a6305c56a8d289c8f286450b8e46931f28ac50f8a1d1c8d396e34c8e5a987b2b4c72c80891cc9255e34886fd185d25564fe8a2b091e2b4c72c8d1d19da3cb46828d1f00b604cc4d6895512ae1e1c5ae8db30706316c75a8c73125a1bfc2578c57193e30f456a8c0d1882263c50a8e891a5629c43a585ed1d021a447b54a7194562e6450a8c9f181a31045278a53151a29c45f68f6a931f28ac64f8c0d1882293c5298a8d19a23c044c78a0b182228142f68d8a94e3282451eca05194d362e05a8ca69e5b123c5698e591a3a33b417f8787177e28ac4968db30706316c631853f196a312c7488dcf19e23cb45158db30706316c2578c57193e31ea796c9031e3e36644f88c5718aa2cf43ac86311d62394c1be83b11ad93e965158dd312063e942688b0f1e5a36cc33a81fb1bb22e9449683351aaa34dc4c98a67152222bc4a78b3f15922e2424a8e969f4b0e0c62d8c630a7e32d47908c791606315c7d2847119a93e9626889030cea37645d2892d1f4a35545db843b196e04342458d8a9b673ad46d94a5b8b5a296a6d9cad31dea253a7e0ca530d9a3b72736ce8f185e2f745e88c109dbb28ac5528aa70df2282c75b8a791dba39b251bc7370ee23a8a4f8cc671d1e2f744f88abb1d1136664ba897b15d936de5268db71b3228dc51c8fc11b6536de292866b19f628ac79d8545085636dc51e8b769e073c0c4fe4bd597aa26f469b4a6b9eee30425eac63313aa275c5ea8a9f154a3db2765ca1d142e31366268f769e3f28ac64f8ea717e53cfe79f89fc93b7276c640cad3198a39624f8cc6713e23a3c50f8a1d17ba34a2576cbe315762bb46408a73943e287469449d393a62a845398bd69d57240c5f18eab15763c7a6fdcecb1bf52f6665a850b159e2f62601ca4b19a9383e7478bdd182134764fe8eb515a631cc24a89bd187d37063a58dc095d7240c7558abb1e1d25364bd894c99e328ac5698ef51d6a253c1c18c5b1dce344a755ca1f143a3aaa75acad31cb22a845538cc4929b2f8c4a6496f991e19c4370896f196d39664fe8ca314d229cc79fcc731e7d33ce54e8a9f1952328a4b7cf47182133f667e8c109edf02047b74b1f93aa380c569894e9e3b27544eb8f6c94db2a2c0a98a4f1a7d32263f68269191127b656489ed129d29be4fe8a6f14da299461f8d3717aa31ca7d5c6cd130e3eaa6e3c9d51b8d3b965ae8ee492d325a45868f1c98ab34d462a4ec1963e3b02768c9991da13b564b78ed4976326e45d84c7398e6152a776c8951a2d31c65268c709f3712547cd4d2d8bda34b27e9ca151fa53c1e5048f069f4b13447d24cfd935e33f263ecba918f93e9e5268fa69c5326b47144f4792ca3d1a6acc9651ab13ed65258fb49a13127c6844ae59676271a7c8c5c91f21257e523895e9f8b291c7e24dd992c2376266cc69919b13b8e5238ee29e13344c7844abb9a262aea55ac5c91569) (ReplayFast.packedGroup 6 0x206475a8c7316362d044b38b3d1c362f2c7408e69168633144a68db3070633c477a8ce919063f044c48e210aee2c4c6fb8e2317323b541ed8d71176e10fc66f8bf5102a366a7e0cad31d6a31cc2478e5919da33cc5e789d11ab2240c0e88fcf187e2f2c7408db30706316c5c88fc11e02353462b8f5106ee3492674cad31d6a31cc2478e5919da33cc5e789d11ab2240c0e88fcf187e2f2c7408cc519d2337c0058d4d191e3d444b54ce9891e2b4c72c8ced19e62f3c6ac89031a0a347c02d8eb518e62f2c7408cc5129a33c477a8dd315aa3c046698a4f0d9a38846a68ce91aae323c0058c1111b233ec4db4e1b9c3638746e34fc19d6a2b4c639848f1cb233b46798bcf13822f2c7408cc516ae293c7e04fa195a639647348c9f16e20bfc6074c7d98b6374c62b8c8311b231f2789cd71139235aa5e5c9d1179535662478ad31cb233b46798db30706316c631853f196a3ad46ac8c3d149e2b4c72c8cc516f63c4c5328a8905fe3e845448b5b187a293c5298c2314922c527d0c00b1d4a2b047d08a4f1582210c6df8b9b0ffa0c9c1634f139d6a2b4c79f4d5993e23cfc50a8db30706316c6828d1f00b635647a88e5318ad35665698e5919e633145448b5d187a293c529896b00162b0c5b48d8f1a7e0abc2858e4911d22ba2729cd051ca60df40e8894d1b660e0c62d8c630a7e32d46258e911b9e33c46a683b118aa1d647954d8f96ba05341d68d8e92d72a245ae8c3d149e294c6118b151c7f053469f4ac395a630f45278a53142a374c6d9838318b6318c29f8cb5189639647528e7515862b043b88b991b7e0abc0ee8e3f1c8e39245fb8f77029a282413b8c111a8a25ac6ac8cb6949305347324cf39b660e0c62d8cf314923c4c0e88fc318ae32445698eb51e7d273e4b386b5120225346788ef51aae37b408585ad13093c4e5698c3d19e63c4c4e782ad0a323ad46398c3f134a268c4ce8a491b660e0c62d8c9104f2315c64f8f1f142a30347cb8e931a0a127c40c81331cf6389440e802113ca34c470f4f1395a633cc5248db30706316c75a8f131e3e315c6488f3e9e272b4c7898cf3149236cc1c18c5b1d6a31cc7e78c3f12aa3c4c75a8ad318e62bc47408fcf187e32446798f13149236cc1c18c5b18ae327c6068dd492ab28546488c569bab31046ea4af195a63ad46398f131f9e30fc6798a4915e225546488b0f171a259c5458db30706316c62b8ad51422347c02d8e1f12de2e945368e950ff925565878c3d1f2e259c6d9838318b63d4462b8c9f181e255470f4af1961e2e344b38cf3149236cc1c18c5b15e239dc7a88c571f86255470f4e77987a293c545874b1a7d2bc64f489e7187a2a2c5698e59055e142c6118cbd1da639d4139873715e13756427894d19e23bd46ea8087072239dc777871112d228ac71087611e313c4e5698cf31d6a31cc3398f131d0237564278dd49f872b4c75a8c9f142a30f47e14f1395a6396475a8e691e26327c50a8fc3026626b459e8ea89f87303c7cb8f3e9423327c6068b7b14223a4a789c67319e629246d9838318b6374c62b8f1315a633cc5248db30706316c62b88d91ea2374c72c8e690d6a2a2c53682af0a16335c6418cbd1f853c4e46c8f5116622b4c72c8e69151633cc6d9838314da142c66b8c8305022d1c6d34fc395a6396473a8b99167e3f0a5b8cc9f142a303c52389f7192e002c66f895f0d9a3c0251fca3f16e13b3e526854516ae281c05a8ecf12723c1a76dcc571d26327c6064e57949a2bf26e3c00d162e371a4a6cdb30706316c631853f196a312c4ba894c9a472ba46914e099c123b6c72b4e0f98ce383a60dc48f15a639645948cf3179e2d0c4e8835d122a16cc1e185db18360bac3398f131abd2ca661e8eb515a631cc5948e81078616cc4ed835d168a19cc58e8c3f103a39f452489eb095e35a24f5cb8d152636cc1c18c5b18c614fc65a8c4b1d22373c67889031e3e36646e98c550eb2357c43689eb1816320a594c9db14922a4c5698eb518e60d745a28673163a30fc72c8e690e962e3420b8cbb0a16399476389eb103a39f473d83b11652276c5498ad31d6a31cc1ae8b450ce62c7461f8e591cd21d2c5c684171976142c7328db30706316c631853f196a2c9459e8f5916552ca67668db30706316c631853f196a3352766cecd1ad52cae48189f0968b2d141ae83b1167e369a5a2c3b1168a0ab475a8ad318e630fc5998b2d16562ca45938bc313b62924549835d178e36cc1c18c5b18c614fc65a8e5919fe2f247bc89e1109e3a0420b8ec51d8e32ec28589eb1c5a263c26a82250f9e33c47ac813305d635ac4e68e791d6237ec1728dae931f240c4c78acf1b1538b63a58e2d1eb20bac6b44e2d9b660e0c62d8c630a7e32d44818f33131e1d645368d8b1abe0bfc633876b0c6238b2732c2ff149634fa4f5cba51e5a3a52524ca4913d6240a524c3b106ba276c28c82ad19e236cc1c18c5b18c614fc65a8c4b1b323a446e789eb18aa292440c8d0513e22cfc73249eb8762276c257896706ba36cc1c18c5b18c614fc65a89eb1a1227c459f8e6599e60d746848db30706316c631853f196a312c6cc8e911b9e33c428c82ad1cca0e4440e8a491f623152732cad319e60d746848a9d1cb2399475a8c7318422c7461f8b8d1706293c5bd8a8b1832257c5cc82ad0a3236cc1c18c5b18c6)) (q (ReplayFast.packedGroup 6 0x2ed412e83e3167e2c446638d7313ae25c45d88191132e2b847b64e3998fe3eae0ec89bd1f562f52509ca13141a36827d5ca4f1512294c5ae874b099e3eac658852508b219ac1c58b15197a2fac5008a371de6283471c4fab8df2282c7d54f3798b60e0c3b4821718fe26f45ea8f37168227647b98a4f07c629a43b48bb719462bdc533894f15922d1c23e8bb51b66097459f8b11198e35cc4b88bb10322275c4cb8ae11ed93cde63f8c5b070629a45db8ca315ee299c4a78ac91992324c7938f3717a63ef45278b47176e36cc1958fc9177e2cfc6d34dfd9a0a31ba4cbc32b132e07446fe8d7107b63b627b6cc310a7e32d44f8800d1205275e544889705fe2dec3a5800d1cca240c1578c2b197a38f474e8fa716a53f26547874b1a6e3f22534ca69137a2f5257bcb1115ed34de5c684171da52bae4de8bd4928b25147478bdd15d5350e4818a1f143a350a7b9cbd514d2328c5338f1d129e3c9c7b98cc897ab2f5469b8e591e7e27544eb8aa1154e3db26c7c62317aa396479f8aa1154e26f478e8d369cb72c645ab8c9d1bd533ce1d68d3e9e3f3c7c6e98ad319e6396c68e8db307063ad46398e59091e294c5278b7d1b1e33cc68e800b0c82308c6628cd90a9229b2662ccf316fa24c462f800b18462b4c5278e5b1a3a3ad472c8cc5157236045c48f3e9b1f3a9473a8a311b1e33145e78abd15822a346df82af0a161ff46118f4518be26146c08bb716662dbc5c58b891c22320c61f8a0114160f8c5888935144e32fc4f485951a162b0a6c7cad31d6a3cfc6798b87151634746c7850b19b20b745744d8f99e62e1c5458a4f14a634746c78a6c95732b4c6798e5b1a3a3ad455c8f3f151236fa78fcad319e6396c68e8eb5193e3c7c56a8c0d12ce2df46208b7119e62df45698a4f142a327c72d8d1d1cb22cec59b8fc3181e30e466289f710862f2a5b8cb71176e2c6c4d68eb919fa24c462f8d5899fb33cc5be8ad3149e396c75a8c731cb23a9473a8a311e1e334436680b519fa3a0258dccf316fa2b4c5278a15193e396c68e8e591f86303c66289f7192e002c3278ea5157a33da5b8cad3193e30346208a4f1e3e2c3c56a8a1519e6396c68e8eb518e62dc46798b7d15a6293c5298a15193e396c68e8eb518e639642478b1b135a34447e74b1b9f86303c5e789f7163630ac5998b49055e30fc5448d8f1cc92c6e5698a4f1e3e2c3c4b38b1b142a327c679894d1d6a31cc5a08fcf10a215947268e4f1db22c2c59a8ba5066a303c61f8a891f452dc67408b71135a344467a810b19a230bc5cc85ad1d32304400586e1085633ec6118a771a7d2dc66798b7d15a6396c68e8e591f862dc46624d599afe2e2479f498599e62df45698a4f1cb6347472c800b0c9e3a946bf8cf7170e2af46624bcb992e002c7524fcf993e30346208f1f161e33d40858081185d33ce5698eb518e639642478ced19e633145e78b431f9e19cc5e589851f9e1ad43398d5912062c6c2478ad31cb233b46798bcf168627445a0894d167e2c3c6b285db122a021c7038e051ade38245978eef0b4e0a6a6b2cad3091e39646768cf3179e35644818fcf05d6109c6b28b3f0ce62d0c75a8c731d02348c6f689cf06ba3c4a4e7cfcf15a635642478e5919da33cc5e7890305d6109c6b28eb518e63a046918b0f167e37b44e78e6917961ad44b38b1b16862d044a68db30706316c6788ef518ae383c63e83e3197e21f46668e4f1a5a3b624c2cc9f187a303c70d8b7b16e22cfc7408915010e2712707cdb30706316c631853f196a11c42a28e0e9bdb2b4c6ac848f1cb233b46798bcf12063f3c17584271aca348c5878bcb1202259c4a68db30706316c631853f196a33c477a8281076231f462b84710a8a37b45858c671d1e2f746088d57130a15dc2d68df69a47374c4818db30706316c75a8ad318e62e94257800d066a315c6418c3f1ea20ddc5448b911a4534b66968b99053637e42558df29a5b3d446d9838318b6318c29f8cb5151a34b46088bdd1ebe3a3a63ecdb30706316c62b8ad31ba63ad4641837718fa3cfa6b2cdb30706316c75a8ad318e62ebc6b28e8111b2315c1ae84af076235a26b2cb4313a225342ed8915010e38147778d6497973f3c099848f15a639646828cec9c373ad45698bec9f9f3f3c2478ad31cb233b46798bcf1ab2240c70d8eb518e62f2c7408db30706316c6748fc1091e2b4c72c8ced19e62f3c6ac89031c363ad46398bcb1d0236cc1c18c5b1f42374c6418c5708e20ddc63e8f3e9f433f3c5698e591d6a31cc2478ced19e62f3c5e58e81198a2dec7d08f3e9f833a4c6068c9f149e374c62b8c831f822e447ca4fc19d6a2b4c79f4ce9961e259c2578e1e9f9f123c5698e5919da33cc5e78d591206386c75a8c7317963a04734896713a236cc1c181d11f9e30fc5448ce916d23f046748b69091e2b4c72c8ced19e62f3c4e88d59120607447e78d051cf6207468f805b1032389c24f8eb518e630fc59e8bcb1d0239a45a18cc51b660e0c62d8a4f16ea3e547298c8f18ae327c56a8c0d187225bc62083db1ae22edc0df8d3b03b22b6466887371f8d3f066418a4f1ca62c3c6478e1f1ea223645d28ae91f912b6638a84ab15b1394e2478ad31cb2394c6764f9595122b4c72c8e691ea223647ca8fc899d3123c5698e5919da33cc5e78d59120607446828e7b103a) (ReplayFast.packedGroup 6 0x29a41c18c5b18c614fc65a8c4b1d22373c7ab8deb1a8628247558c690306258c6208a4716b6294c6068c9f1ba6117c2fb8d7715de320c1358d8c9bd7258c6208a690706316c5bd8b5b14a6303464f8dd31eae318c29f8cb518962a7c5528c8115362a545878b0312ce3c1462b8deb19062e9478a8b0f153e2a9464089671bd62e94534838312c631046068c9f1ba63c146418c5b1606315c4a48947148e2d6c5298a0908be17dc4f38b9d1b19279e22f8a4714d20e0c62d8c630a7e32d46258a9f154a3c7457689e713d23f4c57a8e0a9e2b304478a8be316ae22445ce8c1e9b1b2a342728e491b192bd65468b5b14a6047c50485f7140a2bd24b1c94518d23a3c54f8aa519023d5c5ee8c1114e63c145818e8914d20e0c62d8963161e2a7c5528c8112ce37ac7e98b5b12ce282c5c08a6907062a7c5528c8115362a5472d8c9d11222dca4b1cc8b193e374c641896318ad322e63d8ae5181d2dce05a8b7b16e52bbe6bb8bd09d332a9454f8bb7076222547ba8e9913f93d1e31884fb1d612f464c48aa5153e2c446fa80f1050227f47ba8fab1d332df474c4df5953e2a9464081fb1a2e33d45cc80e716622cfc4fe8e991ee935de54f8aa5190207ec5348383176e345c07389fd06ee112c6418f75162235da4b1cf571d1e3a245ee889114e63b3c6084b9d953e2a9464081fb176e145467a8b3f1ee93eae7ab8a690706316c631853f196a312c0bd8faa9eaf2e5454f8aa519023d5c5ce8f5714d20e0c62d8c630a7e32d46258a9f154a320433a8c41181a327c6e9896312c237645d28df515ca319c5e88b031e8e2bb462b8cb7148e2dec57784e508e2043464589f6973b25147368c689beb29a41c18c5b18c614fc65a8ace92c73d5c534838318b6318c29f8cb518962a7c5528c810cea3aac58689630b5a37d45ce89af159d3d5e54f8aa5190219d42688f5717e625947374bf394d20e0c62d8c630a7e32d45674f5792fa25cc4bd8f5714d20e0c62d8c630a7e32d46258e911b9e2a7c5528c810cea3c7454a8a99128a3a3c7448c5517ba2d5c6ec8d5714e62e944488da50fda3e9464f8c7a9eaf2a7c5528c810cea3d5c6e98c9f1d4e30345f98c411b4233e45cb8c7a99f33d5c6e98c9f1d4e30346208bf3172a2a7c5528e6d1901368626885ad185d3d5e7ab8903153e2a9464081371b422cc45bd8b7d13e23dd44d881d11d5136867ab8a690706320c6d08c6914d20e0c62d8c630a7e32d46258a9f154a320433a89af09fe33e475584d112ca36aa6d0cda1120636ec64f8a690706316c5888a9f154a3204195825d026e07ec5468a4f1696293c5468b95152e2a547218a9f154a320409b81c113e226c47ec4e439b02193c0038c231e5e27b465e8e431a7e2bf43a58d7c96973dd459f8b4705022d2c55d8b67055e27f43a58d3f177e369c5e98983179e27c47c98f9e96972a9454f8c8116962f3c5e98dbb193e29a41c18c5b18c614fc59f8ef31b0a27c41ae8c5717b23ed2634ca690706316c6344abb997a2bf45cc810a9b432a7c5528c8106562f244ac8b3f168e0a044e24f5794d20e0c6418a9f154a3d5c6404ef3953e2a946408b4b1de62cf40e88d85968e2a7c5528c8106560ab46c24c9b952a2a646d08c9a96cf2a9454f8b669b773a9c6068abb1b7527c6534838318b6318c29f8cb513e12b1e1ae8b3d0c623ac2634cc630a7e32d46258e911b9e240c6cc8c689a87240c6088d431d9629ac76f8a191a653a6654b8a951d321804563893096cf213c48a8ef294272a845538ef397a62f3a5ebce811876299c6394cbb85ba32ea54eca9d154a2f5a6bdcc7f18c52bde54685ed1a7d396657b8e589e3b3c7472c4f759eea396273ace751cb139a67348e5892b3256472c4cb3996639625e7cbcf1cb132a66548e5899db33b472c4ac581022b12549cb871526105c7614f198b463c643b08d7a9ebb02047ae4dff8eb20d4c6ff4c99941638427d5c6cd14d537865ad8a471bc139663198e589a53259c6408f051296320c19a8f730705305e4b288491ac13ade4488eb692a7254c60b8ad51a5136361f58d8c9a6f01bc5744c6998aa3b9c7844d279a4e2bca6d0c4671b41367e7528a3115f9395e05a8e5697d335fc5f48d9e97fb3a3c5ee8a73957629ca5cec963036a358267bc4ef050633da771cb5b149a294c7718b9d0ca22ff44198ed11bc138ee78189fd14ce054c71d4edd95062a2479f4bc796f2040c6c04ae59e3e04dc4d68ae493db287c50e8b4e994726f45ea8a6714d227b46514fb7949e2752762cdb303f60a0459f8b11021527563c38d3e9d8f316c1c189bd17aa3b1c4ea8b8d151e11e41398ec5149e1b345058fb693ab3b1c36689d514a627044de8c5b07063dcc7938a4f178e2d5c76e4bc798b60e0c5e38c7e9d8f275462d83831d8e31fc634847918b60e0c4de8bd5151e2e3454e8a5316ba270479b84171a6e3b1433584d70a16293c724814d19620da45e08dc298d32f1c7934dfd9bfa31a25e3cbc714d2328c1408af69bbb279c4f48ddc9d8f316c1c189bd17aa2d7479b8b911d8e3cdc62d838307663eaa763cf73151e11e43e58ec51d8e32640378ef314262d9c5278cbd14a6392457e8a010e6e289a4eacc5b070626f45ea8a671e6e29a44ea89d9129e3dcc7d98e39050226f45ea8a671b66293c4ec8f7313aa253c5a18b41178e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5463d8c1095ab2b5405a811f1e012b5656a8c7b1822327c4a98a531916334c5268a0916b6083c5bd8ee30ef627ec6d8864712723b9477e8ce098f730f463d8c75193e3f2c6068c4098f7327c63d4a1399a6284c54e8c7293b3334c7c68d3e98eb240c63a4cb399a62b246598cd31592276466a8f74996732cc5508c729e2333c42d9835d19fd306e53389f0928b26f47b94b8f99a62b245c78b911eea30fc66acaa718e53cb661e8903001a2e945818dd318b6320c62b8b8b1db53ade5058b571d6d3b6e61e8e8f17ba3bc46178e8916ae22447678c891f4a304255bcab7187932665c08ed1151a3262663cb17198d2a7654e8cc89c37193c6118b08953b2a745e94c37970e08546bf4f5192062ff465a8c6699e30cac61e494d90f230f25f8c58f1879300e12e8c3c92af033c61e4f1f8bde30f26d9c137187939a60fd8c3c95a719d461e4eb592be28c47524c3d987a334c75a8ad318e639a47408db30706316c631853f196a3c7c4ab8c0317e20abc5468c4b1d22373c4a68cf11ea230dc75a8ad318e639a474089571b660e0c62d8e1b1e5a3b6a61bcd3f1b7e15241d68acf186e33544a28bfd181a315464f8c57095e306c7888fa30ca2379466c88c9190139a66d9838318b6318c29f8cb51e3e255c6018bf1055e2a34734874b1a7e386c66a49579b660e0c62d8f1f1d6a2b4c63989571d0239a461b8c0d193e269c6d9838318b6318c29f8cb51e3e3ad45698c7312ae3a045678bfd0e9630dc6068c9f1a46374c6258e911b9e33c44a6894518aa39a45f882af151a123c27d8a4f1a7e370c68e8ced165232a436c8cb7039614ec6ae8ce905d5269e62b8a4f1ea1255e61e8bf1055e3c7c5468db30706316c631853f196a312c7488dcf129a33c45678c37128a3a3c6068c5517ba327c5278f5118ae12bc60d8d1d1a7e17b44ab8c109e5b347478f8eb515a631cc60d81891e5a30fa4abc9b112ae269a7a8cbf1055e2a347a881351a7d269e4d38c1697e336cc1c18c5b18c614fc65a8f1f17e22b3c5fe4bf197e23ad456989bf1e7d2fc65278a531d6a2b4c6398c3f16ba2fc44818c2b1e3e2a346d9838318b6318c29f8cb5159e39247478a0914162f747448c110b5a39d45d58eb515a631cc61f8b0f12ce36cc1c18c5b1e3e123c17f8d1d1e5a33b45858e1f167e15940998983181e042c64f83b118ad2fc678f8db30706316c631853f196a2fc45ee8acf1d1d2fc65f88a5b1e3e04d46d9838318b6318c29f8cb51822282452885451a8e2ddc05a896294b73d444818c2b149e2eac73aca4f14a632f478f8a8d1b660e0c62d8c630a7e32d466a8acf136239d45b28e491416296c7444e75949e30f473a8ea514623c8466849ef96fa153c57e4f5798b631d46e98c57190609ac7ab4c1b891e306c67649f1937a2f524b9cb3f010e039c14d4a6991e63e9a7abcf2f11222d5c644496388562b3c7874cd399a6258c4c38f5714d20e0c62d8c630a7e32d4529897318ce27c44f78e8f17ba3044526811f147a334c4b989f114d20e0c62d8c630a7e258c4c389ef1d263d5c65a8c671d1e2f746088a4d023e2cdc5868a9f154a32040fd88f312b23d744fe4a3d947a334c4b989f114d20e0c62d8c630a7e258c4c389ef1d263d5c65a8c671d1e2f746088a4d181a327c4818a9f154a32040058cfb1536258c54f8aa5158a320254dc9fd157e151454d4a3d95fa2d945048a8d0bda28f259bca690706316c631853f16622cdc60e83630ab6332c5cf497392c625cc534838318b6318c29f8cb5153e2a946408ae5159e25146688c691cda2a7c5528c81026e3f6454f8aa51902258c56289fd02f60b14534838318b6318c29f8cb5135a2b3c57f89451d1e327c4798c6917ba374c5af8d2914e6315c1bb85451b6d2a6e5af8c5699a72dec5298b5b12c6261c7ab8a690706316c631853f196a312c6698a9b0c822a545358b5912c62c3454f8aa51ede32025acc9fd11e63e9a54ac963130e2d6c5298b7b19a62a6c3208a950e6e23cc4af4a9593fa258c54f8aa5158a320254dca9b152a2d647094cd392c63d5c6698963153e2a946408e4b163228345d98f6f13f9334e64f8cd31b763eec7b54bb39766291c5bd8b5b12c6261c7ab8a690706316c631853f196a312c54c84cf18a6294c4b189871eae29a41c18c5b18c614fc65a8c4b1d22373c54f8aa519022d7c4818d43141205ec1628d031eee3c2c6998a031b6a2a345024c5398ae206c1bb8c530fda10dc5f58cfb197a19ac66d8cb1147229ac7d585f71e0d340e0bd89ed1e76002c49c8d03146a368a665cccb1f05392e5238b7b14a62d6c54d8a951c9630b421b8a9515322bbc54a8a99008e17ec6d24aef962a23a41b78da492c729a41c18c5b18c614fc65a8963159e2bbc4b18c4114d20e0c62d8c0d193e374c631853f196a312c54f8aa51902097406781fb148e37ac6348eab030626246bb8c571dda3a644b680e713fa2c44534838318b6318c29f8cb5189637ac75589631882303464f8d7718ae2a7c5528c8103f631a4523818313123bb474c896d01ce27f44c88acf05462dec5ad8dd30b1e37d410b8d3b08d637244e589509beb294c54d8a951bea2c64725843719352c466418b111e7221b45e88b27167e32fc7ba81b50ed2359c2358d3a95df2b946334eed953e2a9464081fb17323eac77689fc9aef) (ReplayFast.packedGroup 6 0x3a245628ef119260e0c62d8bfd12062ddc2a28ab69c772ff47478f0f023e293471d8b3f010e3a9a71dce3b141217b46534e3b823e29345298647127206ac71d8bf515f62bf43b88b651da23ca45048e1096ef2ff47478f0f0856047c5268b770c8e06ac5fa8e3b15f62bf43b88c7096ef240c5bb8abf07f22b2c62e8ab69c77191c47980891c7531c65b28f2918e13a3e7478bdd130e30bc74d8987185e2ff44818b0f172a36845438d571aaa264c7828b031a2e3c045db8b3f174a2ff44818987185e355c60d8ca3193e30f45fe89031bb20cd45be8987185e3bc47968383129e2f5461e8cd3171225fc7d2864f1ef612546bf4ba58706316c62b8bfd12060cd45d28edb1e5a327a76dcc83171e3b6c64f4e9b98223a6c50389c917922ff44818987185e2de459f8b0f1e3a3e34479838318b631cc62b8a671e06039c7348087138a26545a38d7519062ee476749c993922ff44818b0f167e33d2503cbfd1206261c6178e9b16f23bc450383f90dc2315c62d838319263c645654a07940e02d45268bfd194e24e40d58bf51cae2d9464c4f1981ce3c624e4cef119260e0c62d8bfd1206261c6178b7918ae0a040438c831d0203847674e9b940e02d46c88e9b140e02d45268bfd12062d945be8ca30706316c4e48a4d193224e24e4cca707f22ada74dce57001633ec540ca4d17fa17b46534ea797fa240c5878ea719ea02046174d5f8786357a78ccc1b163e021c509884f1e31331e6598281198d29165ae8a9114893d9660d894e9aab3a3c5ee8c1117fa240c6d08a87125a355270bcf9112e63c745d48c1b1c2e2af45454e1796f6293c5468e17151a2dec5ad8a4f14a60abc2858c2b1c7a39247b28e9d14122d4a70bce171b7e19445408e9a9f233e44651835d139228746338cb50a7e318c50f8c6f165a2f9c6498c6513ba2f345ba89bd1f22328c1ae89c9143a319c65a853f18c6287c5ea8f1d149e294c60c8a7b171a3e747df4c19943a272463289bd06ba319c65a853f18c6287c5ea8a89183631bc5968be7129e33244818f1d149e294c60c8ea510863dcc5e982ad0a3233fc6ff884f1e663d9c56549dd96720f6c01a8cff1ae227745908f1f14253e767b982af10863e727dfca8916ba3efc69f8ad1075a053429d8e6b12ae343a735ce491cd631fa7c8c9bd1f212cb65968b2518d92cb659689bf15152cb64e48a1d18ce32d429f8c631f22328c50f8b2c9f232f545378f1d19b22af265dccbb15d12af65c48a8916ba293c5298abc9e132d74529850b1fae2ba2596c4af06ba31b45968cf0943f316c5d48a1e943b3c745278ba9143a32d429f8c6318b63c247c88bd509f612bc6368b2518f63b3418489cd176e2f346ae8b75175e0f0c7cd8acb19463b1c00f8ada9e133c2459e8ca319b22c9c78e8a4f14a62a3455a8bd514de2d745c48abc9e13240c50e8f1d149e13ec6d98f091a6a002c7548c7b13620c245e68b7515fa3a945578a311d2236647bb8dcf1cae29aa679ca89055e33cc6e64a1d939213ec6248ace943f007c2d98adb1d8e2b2a535ca6b143e28746934a6b94d6286450b8d269ecb3d945d549c997fa2c0c4814d5f86ba16cc7018d5f142627246c0c84f19fd2de65878b3f076233d270dce1b0cbe1da42258bb7137e2e24532874b151a1d9c66c8b791b022f1c5e28f731f923b245498a51149638bc7198bf71c6e308c74b8dc109a62f047a88c5b18fe2b6c78289031a6a27b47598d45007e36e45dd863f1b913abe65a8c4a9ea3318c62b853f160634d47a88c3d0eb2033c09b863109f63abc75889a916623e6c5db8f2a9c371d9c66c8a4f1c35336624a8a8a9c2f0f345468d3f1b7e15244648cd91c2d2af655e8fd715d12af65be8a4f151a190426b850b096a3a947df8dbf1b022af45e049ef8a9e32ac4f7496192c220c46b04b17962e2d1c6b94f478f0e2a2a78ecc1b1f1a054c0448f1d129d3e5e52782ff15122eac3288c9718562d3c00582af1d4a36fc5608f971c2d25ce17f8a8a969f054c0448e1694831bf45204d359206017469a8b4e956f2adc64f4e699cd225ca6d9cdb31e8d2b1e6d98ac69d9b36cc4ab8ecc9e33253478c4dfd9b6637f26ffcdff18792b165628c3c982f2b4c60b4cf199e2255c7894e6d9cda30f255acab518793f666d98fd8989336cc6244dad99a63dea4a5c94b1879300e6018dac9f233e4461e4d9199a636427c6ccd31f193d966698f649c5336cc7144f419e8230f2675ccd319d5355e5698d56945f2b4c5174a879bb230f278bcdb31e2d31b66368c3c96072c0c61e4fb399a63eca737cad31cdd29065698a409c07380c61e4fa99f5230f27deccd31f7925b6734896c93332664543812f04c230d2782cf051879320e6418dd29bcf334c6f34e1799a6385a6f2ccd31bc938566698e1494f3334c53c4d059b66341278fcf1f1a71315e62b8c9e9993334c6644cf59cd233d2564ccd31591271e6d989c6938b33c44e24dc997e23722780ce69115d31ee6d98eb095ab36cc7574dab95a636aa754cdb31d5133fe6788cfe9a2f39a468b4ea79cd2042a6bac94d1ae935ce6018d729ae333c46b84d6d92ae35b26b5c9571ad535a64ab8d689ac32b4c6b04d5f92ae357a6aec9571ab935565698d54951f2a3c545c9bd17a93f5e7688fd69e53334c5418a8b1e513c963118f249ba7374c64fcc9f1d4e)) (q (ReplayFast.packedGroup 6 0x3c0c53c8fa69e1f316c7874a6b929229aa5d4cba91ead320e5d48c8298c7316c6314c6798ce2ff262bcc5b18ad344e689894918a9310660e8c40959f2b3c5fe4fcd9dba3f32576cc4b15da2ff44a48d13159e26bc62589651d1a36ac5178a7098032d6c2fb8a0908be300474e8651065230ac7eb8f251dfa38bc1f58d4b1c2a1fbc7504aa798b62ff4631853f196a319a576c5ad15d92a865508aa71ee929e60058a790c813e5e7cb8ae51d6b316c5fe8c630a7e3ad2664ccc9154e274c5e94f979f2e2efc5458a4716f627dc64b8d911bb93f5e2fd8fd69f2f316c5fe8c630a7e3ad46248f969d6b32d45674f979f2e2a2a6eec00b1bba2dec5238eb49f2f36444de8e3f96f6291c5298e3f196630fc5338f969c7f2d6c54681c113ee19446158ed11c220abc71f4a8b98b62ff4631853f196a319a55ec49515792e365bd8f969293316c4a44d139a26316e62d8ba987062ff45d48b8d151630c429f8cb5158a319a545cf4715152b165fe8ac5194634145674f4797fa3d1c09a8a8d158a3c746518cd917fa26fc09a8a8d158a3c746518b8d16622ce459e8c67179a293c6488f9d1f6d336666c8d0503a2271c63d89a90c622754157850b1e6634dc7828c7f18c614fc65a8ace99b304d45468f1d1f6e2ff466c8f47026a16743fe8c8713f22a342858ae916d62da45c68c67196a14fc6318d3718fe0abc65e8c6f1d22373c4bd8b5d1e3a293c4cd8afd18ca3f345cc8f0514d63ea47378eaa99b32ff47a38135151a2b1478e8ca3171a2a2c66c8acb176e2cf45278c911f6e3c246328b9117fa34147018c6718de3c9c65a8be70a7e300c6bd4bb797fa33645658a8b176e3d1c09a8a8d158a3c746518b8d138a2a2c2ce8f47026a2a345628f1d194607446b88b3315d2142c69f89a91d5135c65628ca303a22edc6b889cb18f527166338c6f196a14fc63189c5151616747a38135151a3c745998ae90a163eda4e2c9c5122a29bc4dc89b517ce3edc58b850b1a6e31fa66ccbfd158a328c5c68cd906ee2a2c2ce8bb71e8e04d45468ac51e3a328c63f8e591eca293c4ec82af0a1632f45748b6915fa2e647624cd998c614fc65a8c671a0a2b3a537cc911e4d2f563668afc958b2b145ea8a6f1e3a336455e4ac5937e2a2a576c4d115d929067488dcf12f629ac4d78965109229044b08ac49f9b28242f68e491f993cee79d86411b3d2e365c689bf15152e365238f1d14a62d6c5ea8a91171a002c6118b15029a39925c6ca4717aa3c745298b8d1e3a2dec5238ea515fa28c45ad8a2d17aa2a445378f7310862b0417f8dbe971b2e345488b5b05fe33cc65d8e490a1638fa6dfcdbf055e308c6158e451bba377a516cbd515223c745298a171416392458a82af00163a9457e8a2d14523b0c7b9884315823b046f18a7b1b7d3b0e5c68ec292932524631853e929325ec65a8c4a92f725ec4a489751d553a367478e8c9a273b9c6894c179362305a562cac51d5534de5c88d3697532ea47c84f11855a3c425d4ca8b175226fc70b8baf07862b2c4bb8973151239941578c2b197a38f45344e179c2e328c1ae8d99196a14fc63189731496294c78e8a1f1f7e35b46b482af0eb212bc7994a6994962dec5348bab16a63a724bbc837112e3dca6cccbfd1606312c7488dcf120636644bb8c550eb22dfc5db8db316fe2edc5818c4b15aa29945458c1b1232292c6258b0317ce3d946d68b8919e630ac7988e4516fe240c70d8b9a95ab25b45654db398ce13ec6b64b7f97fa2c0c6258be718362a2c5c48f6516fe306c5458b8918962c0c5f38e911b9e240c6cc897718aa3d946d9863109f62cc456a89a918492dfe6338b7f14963092532ca6513e130966d68c2492db3a446e789031b3225dc62a8ac51d56039c4b64c1b96062ff4651835d18963a446e78c1b12062f9c6cc8c9312ee31545638c67163e312c5f38f651f7a328c7488dcf120636644bb8c550eb22bac17f8a4b07622cfc7e48cf116863c9a58fcacb0b662c7c50982ad1b0125de4bb897d1d5535ae3ac8d6d9ada102c6b54cf186ba33c44968d6c9d1f373c747838318b63c3a747ce8f130e3c346e789791836253c7488fb31b1e002c61189ed1206293c5898c4b196a14fc7a08b089b1f25e46c789451836253c4c38f0d1d1e3ecc5278a369b1f25e44c38f0d1d1e373c7488c4b196a14fc6c78ca30e6e306c4a78fb31d4637f46318f37149e2a3c39b8fb319ae3b4c57e800b1262308c72f8dc510123d1c4ec4dfd8c82257c6fe4ea392f2261c7868e8f1836253c5278a8f1f663a8c7698979130e3c347478c1b129e293c39b8fb315fa19045478979130e3c347478dcf1d22312c65a853f1b1e318c60d894f1f66324c79d8cd7120631fc367800d198d3b4e5b484171da53a8e39b86410cd63a8c51c8d9a9b1f1cdc60d894f1f662df470b8c311b1e112c66f8945170e30dc4f78a3f0969337e5be8cdf126232f462f8d7f19ee2e246f24f419e8e3d046184f0f98c614fc65a8c4b1d213a3e6e78e8f196a14fc7878ac515953c3e1c18c5b18c53a3e6258e90984b33645468c251afe0eb425a8ae9151529e677e8a78988331045fecbfd12063a3c78789891cda3a3c7878bfd1206293408f8e3b1b223bc46598b7d15fa002c67d8c231502290c5bb8e8f158a3a225bbcb770a8a031455b8d3f18b633641c14ef19d1e) (ReplayFast.packedGroup 4 0x291c6758de69e07315c2578f0314ce332461f8d5f11e62f5a5e4cbc91bba325c5238bab177e31e45ad8a53157a318c29f89bf08e2009c7e28d19150630fc4ff8c41162a27740a688e91e912f2662b8b0312053cee5538f3b17922af45a78c3f1896380c5bd8a470bee3e3427283f91d3a30ac63982af150a2a0c6a44e0398ae23cc61d8e031e22284a625cb4f18c614fc65a8c4b1e7623cc5208c3a969f318c29f8cb518963cec5bd8a47169e19444798c4d1d023a34738896d18ad3a36631853f196a312c79d88f3189a29047404e71804e39c25a7ca67169d3cee79d8c57157a0d747468b03076235ac6894f3b96f6291c79d85f709ca3a7461582af15ed3cee631853f196a291c5bd8f3b15da3042626ca671f1a31ca781cb8d1e05379e0a980891bcd3c0e61f8f8d18e526fe5bd8ceb1bb92f5e5eb89bf1e0530467468c630a7e30446268ecb1a552af655e8acf135a3f62567cc630a7e32d4567496792ce0cd44a54abd9b223a34631853f157a32d46258f97154e29ac5bd8a471e76318c29f8cb515d929ae5358aa11592291c5ad8a5317da3f3255ecf97154e36445be8a4716b6294c631853f1e76313455e8c111802315c631853f13822824757896c957b318c29f8cb515d930063ed8c0092db2c0c44a896c941328245be8a53157a))) (q (q (ReplayFast.packedGroup 3 0x33245c68de5151a3922633cc630a7e32d46334aa7954e391c6ed8e6113322af45c08a0b148e29146f08a831bc92dee55e8b7b148e2d6c48184af137a3264328864117560bfc61f8d5f1f1a2f545eb4f3f957a2e04631853f138232d46338a4716b6282c79f8cc9152237945468e489e7f2af45c08a0b16b6291c79f8efd0ca213945d54f3f971a3cfa548cabd1702282c5ad8a471522009c5d586511da2384271fcd911c7d285e50b8abc97032e0455e4a1994322af65678abd1a0a26f479d4f8d91e63e345eb4f3b959e3cec4818abd18c614fc65a8c6717923c0c5238ceb150a2a0c09a84e51a9230245d54ceb96f6) (ReplayFast.packedGroup 2 0x315e4e08c5716fa240c55e89bd1d6a3c146248d0519062efc5c78cb316ae22441358c3f155a322262bcc571c523ad25bec903157a2df475a8f051892320c6c88bbf17d136466828d9097d322445ab826b0a2a2e2c5f449c1957a286450b89c1154e3cfc62b8abd1702282c4e089bd18ce2d6c5238e3f16f6)) (q (ReplayFast.packedGroup 1 0x373a50cca19159e270478b8d129433286455e8a1718ae2bcc79789c118c614fc7a98dcf12ce2c0c7828c8317523adc5c88b99016a1b3461d8c171dbd) (ReplayFast.packedGroup 0 0xa191e1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002002040040040100000000040480000020040400000402000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002002040040040100000000040480000020040400000402000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,25,34,58,66,77,103,106,114,152,162,174,186,193,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b57,b76,b81,b87,b93,b96,b102,b120]) rfl
