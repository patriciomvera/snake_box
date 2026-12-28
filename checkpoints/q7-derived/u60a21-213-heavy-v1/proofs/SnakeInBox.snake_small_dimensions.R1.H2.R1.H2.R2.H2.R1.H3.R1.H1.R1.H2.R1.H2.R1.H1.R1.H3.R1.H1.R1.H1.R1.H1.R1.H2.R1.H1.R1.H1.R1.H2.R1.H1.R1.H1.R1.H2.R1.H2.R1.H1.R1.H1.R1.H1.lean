import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4227369)) (leaf 56171187)) (.fork (leaf 851768033450251791294590943256) (leaf 54483429))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 7129)) (leaf 463241732871)) (.fork (leaf 48856629288) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 112707257475149)) (leaf 101717107974313)) (.fork (leaf 53332690018391) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4424185) (leaf 61029808365607)) (.fork (leaf 434515632827) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 70927023808609)) (leaf 4407719)) (.fork (leaf 4243795) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 105015642841239) (leaf 4243739)) (.fork (leaf 131407143526567) (leaf 4260151)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 125909316690019)) (leaf 4424093)) (.fork (leaf 713101823203226734181224742928) (leaf 4506027))) (.fork (.fork (leaf 140202833862871) (leaf 18144022454295)) (.fork (leaf 4497955) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 105014032031887)) (leaf 4342049)) (.fork (leaf 53795217) (leaf 466194883345))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 49259331630)) (leaf 4268551)) (.fork (leaf 37934560485379) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140202699514015)) (leaf 1049843277800734667185996464168)) (.fork (leaf 29138736029701) (leaf 139104933028021))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 681)) (.fork (leaf 99517413531813) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 46734412161093)) (leaf 39035280089091)) (.fork (leaf 139103322218653) (leaf 4440549))) (.fork (.fork (leaf 48934106603593) (leaf 4522419)) (.fork (leaf 4309265) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 66528305913909)) (leaf 69827243728959)) (.fork (leaf 747768376060085868192602570766) (leaf 4342021))) (.fork (.fork (leaf 54663675) (leaf 53401953)) (.fork (leaf 124808194449539) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555237)) (leaf 4587989)) (.fork (leaf 673482905652448238364382035976) (leaf 44025258081))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 53975463)) (leaf 732911280207620468745741565960)) (.fork (leaf 4555177) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 46173003905)) (leaf 4571547)) (.fork (leaf 4588017) (leaf 54628696190))) (.fork (.fork (leaf 4571585) (leaf 66526963769417)) (.fork (leaf 1010224360840251973481320841240) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4571571)) (leaf 47833655336967)) (.fork (leaf 70926889607261) (leaf 4505999))) (.fork (.fork (leaf 119310502109321) (leaf 476799378221)) (.fork (leaf 4243763) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 141304224768237)) (leaf 871577492225609516479488393296)) (.fork (leaf 4260169) (leaf 452637237995))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4506023)) (.fork (leaf 132505178546321) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 140200686117047)) (leaf 45631544647683)) (.fork (leaf 4440475) (leaf 4522489))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 435857973953)) (.fork (leaf 35738356211759) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4506057)) (leaf 4555235)) (.fork (leaf 1158785629363652716749034520660) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 44535523156041) (leaf 53746059)) (.fork (leaf 29140078370853) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 97318389293101)) (leaf 114912858317001)) (.fork (leaf 4407767) (leaf 53328528777233))) (.fork (.fork (leaf 25841275035655) (leaf 55024167)) (.fork (leaf 58384647) (leaf 84122774184073)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 87421711769627)) (leaf 470758843163)) (.fork (leaf 53959077) (leaf 54155709))) (.fork (.fork (leaf 47834058006599) (leaf 18143888236557)) (.fork (leaf 139103322218701) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 103915728511021)) (leaf 1143928535060736335292688089166)) (.fork (leaf 812149115309177476872504115208) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 53598585) (leaf 106115288703129)) (leaf 792339655980340863884071403552)) (.fork (leaf 4497955) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 812149115899509319876720754696)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 125906229502117))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 69825498701855)) (.fork (leaf 141304358772929) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 649)) (leaf 1158785629363639204299945443412)) (.fork (leaf 44) (leaf 4342033))) (.fork (.fork (leaf 122606218076303) (leaf 673482905652448238364382052360)) (.fork (leaf 437603017411) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 137997098901595)) (leaf 85218258313243)) (.fork (leaf 4227417) (leaf 65428391780451))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 464718308107) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53332287299657)) (leaf 136904298930377)) (.fork (leaf 136905641205941) (leaf 4424081))) (.fork (.fork (.fork (leaf 4260137) (leaf 140204577906811)) (leaf 55433817)) (.fork (leaf 136905372803273) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 57629541)) (leaf 841863303177095435342177665044)) (.fork (leaf 4358441) (leaf 4505987))) (.fork (.fork (leaf 136901614280873) (leaf 57731139051561)) (.fork (leaf 457066963705) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1247920940039705221737177874552)) (leaf 673482905652376172523805573128)) (.fork (leaf 4571549) (leaf 69825364353055))) (.fork (.fork (leaf 106115288719541) (leaf 4276501)) (.fork (leaf 54532587) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 51129505521691)) (leaf 123710025162911)) (.fork (leaf 132506789388457) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1228113899115955196763739390064)) (.fork (leaf 98416693764227) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 767577834835439091427274276902)) (leaf 639)) (.fork (leaf 58203051) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 4292893) (leaf 138003542139035)) (leaf 72018749874179)) (.fork (leaf 4506001) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4268551)) (leaf 990414901474535384244131266576)) (.fork (leaf 4374813) (leaf 440556167885))) (.fork (.fork (leaf 134702591025205) (leaf 698225385127853240133640929290)) (.fork (leaf 54303183) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 34636696870927)) (leaf 53330676293649)) (.fork (leaf 99516339658901) (leaf 58384657))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 43488321625)) (.fork (leaf 4391241) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 633)) (leaf 473980461859)) (.fork (leaf 931005867408065628105368862776) (leaf 432904823479))) (.fork (.fork (leaf 4374801) (leaf 1158778375661147563935220793428)) (.fork (leaf 58384717) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 53331750395921)) (leaf 448073278175)) (.fork (leaf 127008828317795) (leaf 70925010083873))) (.fork (.fork (leaf 56630687899719) (leaf 57269049)) (.fork (leaf 1059748007188411278803332268172) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 29139004465157)) (leaf 599)) (.fork (leaf 118208171548823) (leaf 4211027))) (.fork (.fork (leaf 66527500754985) (leaf 68725987057741)) (.fork (leaf 138005018599603) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4440501)) (leaf 140204578889919)) (.fork (leaf 443643552467) (leaf 141304224751857))) (.fork (.fork (leaf 4538779) (leaf 172)) (.fork (leaf 24740152582149) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4407695)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716972740661) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 623) (leaf 56498907)) (.fork (leaf 57088803) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4325753)) (leaf 69823350956063)) (.fork (leaf 123709622509781) (leaf 478410187567))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 85218258296859)) (leaf 125909315919971)) (.fork (leaf 55073325) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 86322064891931)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 5014111))) (.fork (.fork (leaf 122) (leaf 452771472107)) (.fork (leaf 114912724033613) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 457335431929)) (leaf 130304007577645)) (.fork (leaf 1049843277800734667185862017064) (leaf 139104127590573))) (.fork (.fork (leaf 435992208065) (leaf 4506089)) (.fork (leaf 35737953558581) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 737863646672391243276268879882)) (leaf 4210991)) (.fork (leaf 68727597867061) (leaf 4473299))) (.fork (.fork (leaf 53565813) (leaf 56711925)) (.fork (leaf 4587977) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 141304224686305)) (leaf 106114751766673)) (.fork (leaf 4587981) (leaf 4243813))) (.fork (.fork (.fork (leaf 4563499) (leaf 4407779)) (leaf 56630151028807)) (.fork (leaf 747768374289135386171611070478) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4440525)) (leaf 250)) (.fork (leaf 114908697059465) (leaf 38521659407))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4522493)) (.fork (leaf 54494462076) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 55040553)) (leaf 4473241)) (.fork (leaf 53330676293663) (leaf 24740957921293))) (.fork (.fork (leaf 70927023808577) (leaf 38655893521)) (.fork (leaf 792339658304644129070137081888) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 141303419248833)) (leaf 455590388467)) (.fork (leaf 85214097530891) (leaf 26941189365801))) (.fork (.fork (leaf 4276601) (leaf 66528306044981)) (.fork (leaf 44535388905541) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 42334217674757)) (leaf 43432789811215)) (.fork (leaf 444985893593) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 103916265447477)) (leaf 4301323)) (.fork (leaf 4243835) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 443777786579)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 4473271))) (.fork (.fork (leaf 4506083) (leaf 26941189365777)) (.fork (leaf 124801482793059) (leaf 95110776053797))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 141303956119769)) (leaf 629)) (.fork (leaf 61029808365639) (leaf 132506252353743))) (.fork (.fork (leaf 4456857) (leaf 136904835915977)) (.fork (leaf 80823433846787) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 70927023824991)) (leaf 53331750412365)) (.fork (leaf 1188499817268455153417153937504) (leaf 69825498701903))) (.fork (.fork (leaf 120407060602907) (leaf 103915459813421)) (.fork (leaf 48934106603603) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 985462537371051437238592258062)) (leaf 4260161)) (.fork (leaf 99515801968661) (leaf 58384765))) (.fork (.fork (leaf 119311307448517) (leaf 132507191877809)) (.fork (leaf 4391247) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 120406926254107)) (leaf 452368769771)) (.fork (leaf 4424133) (leaf 54893079))) (.fork (.fork (leaf 4440533) (leaf 69827109511255)) (.fork (leaf 66528440279095) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 117110136348821)) (leaf 58383297)) (.fork (leaf 45636067449) (leaf 87421577519247))) (.fork (.fork (leaf 4571523) (leaf 1247920940039705221737177612408)) (.fork (leaf 940910596906454227163330347068) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4260113)) (leaf 67626341195803)) (.fork (leaf 99517816021045) (leaf 136905775440055))) (.fork (.fork (leaf 453979579121) (leaf 4276553)) (.fork (leaf 35736342749201) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 104, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4292989)) (leaf 4555181)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4506097) (leaf 657)) (leaf 4571535)) (.fork (leaf 58384761) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 106115557138605)) (leaf 4596271)) (.fork (leaf 123709890896077) (leaf 141304358985967))) (.fork (.fork (leaf 95111044505613) (leaf 139103053717709)) (.fork (leaf 68726792233005) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 30239724216359)) (leaf 121510330736837)) (.fork (leaf 140204578660475) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 141304224686273) (leaf 54335955)) (.fork (leaf 68727329169461) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4571559)) (leaf 56138415)) (.fork (leaf 123709622509721) (leaf 128108474425541))) (.fork (.fork (leaf 107211712913411) (leaf 4374825)) (.fork (leaf 54876693) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 461630923525)) (leaf 4325661)) (.fork (leaf 575) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 58384681) (leaf 4555257)) (leaf 41877512257)) (.fork (leaf 871577492225609516479488393248) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4465183)) (leaf 4325755)) (.fork (leaf 137997098901619) (leaf 140203907735759))) (.fork (.fork (leaf 44964896879) (leaf 43085619283)) (.fork (leaf 4505993) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 72018481422339)) (leaf 1188499817268446144018875940960)) (.fork (leaf 141304358969569) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 94018647187587) (leaf 48185458718)) (.fork (leaf 4227449) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4309321)) (leaf 4260129)) (.fork (leaf 655) (leaf 4292961))) (.fork (.fork (leaf 4243837) (leaf 141303956119745)) (.fork (leaf 134702322458677) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 130306155323469)) (leaf 140202833862815)) (.fork (leaf 457201197817) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4243787) (leaf 56924943)) (leaf 4407803)) (.fork (leaf 138003407855771) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4555261)) (leaf 4391251)) (.fork (leaf 120406926319643) (leaf 4538829))) (.fork (.fork (leaf 138003407790235) (leaf 460288582399)) (.fork (leaf 70926621122649) (leaf 4407723))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56875785)) (leaf 822024830477183337389646970892)) (.fork (leaf 1079557465668652625655670014100) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 57728185999399) (leaf 440690401997)) (.fork (leaf 86322065793051) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 437468783299)) (leaf 34637770743823)) (.fork (leaf 53332287348809) (leaf 4538781))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 42414448713)) (.fork (leaf 140204578857083) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53332287348821)) (leaf 114912724066449)) (.fork (leaf 4292907) (leaf 470624609051))) (.fork (.fork (leaf 55450203) (leaf 141304224751809)) (.fork (leaf 66527500755017) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 47380054034)) (leaf 112707257376845)) (.fork (leaf 110511187435657) (leaf 58384719))) (.fork (.fork (leaf 17043571204103) (leaf 136903761928345)) (.fork (leaf 68725718556749) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 121510330736797)) (leaf 136905372803301)) (.fork (leaf 58022805) (leaf 120406925860891))) (.fork (.fork (leaf 48453926946) (leaf 742796666782183246296282071052)) (.fork (leaf 767577834835439090877182820374) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 732911281978543932467369508872)) (leaf 139104127393965)) (.fork (leaf 56908557) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 53330676293661) (leaf 133)) (.fork (leaf 66526426865737) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 123709085556937)) (leaf 45501833335)) (.fork (leaf 141304224751841) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70926889590881)) (leaf 14844816416771)) (.fork (leaf 46734143692805) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141304358904033)) (leaf 653)) (.fork (leaf 4489725) (leaf 56335047))) (.fork (.fork (leaf 58384741) (leaf 117110136316053)) (.fork (leaf 35736342732817) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 15971647750865510403)) (leaf 58384685)) (.fork (leaf 1247920940039705221736103870584) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 42145980485) (leaf 812149115899509319876720771140)) (.fork (leaf 635) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 54843921)) (leaf 53332287332425)) (.fork (leaf 121509793800269) (leaf 4243797))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4473289)) (.fork (leaf 52229017165851) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 851768033450251791294591041560)) (leaf 4530727)) (.fork (leaf 55528894341157) (leaf 4456897))) (.fork (.fork (.fork (leaf 4227393) (leaf 55531042086981)) (leaf 4211047)) (.fork (leaf 4432411) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53762445)) (leaf 58384743)) (.fork (leaf 4325697) (leaf 51132995575837))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 475322802985)) (.fork (leaf 58186665) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 990414902064898750246649167888)) (leaf 141304224555201)) (.fork (leaf 53008689) (leaf 55417431))) (.fork (.fork (leaf 140204578889951) (leaf 68725718491165)) (.fork (leaf 80814775779332) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1228113899115955198962762645616)) (leaf 57731273269289)) (.fork (leaf 70927023611969) (leaf 141304358969585))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 130305886822477)) (.fork (leaf 57731273482279) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 454113813233)) (leaf 69827243532351)) (.fork (leaf 70927023349823) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 473711993635)) (leaf 132505178595473)) (.fork (leaf 140204713140347) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 113810124972175)) (leaf 56892171)) (.fork (leaf 132503030833297) (leaf 55810695))) (.fork (.fork (leaf 49796268086) (leaf 141304358969537)) (.fork (leaf 139100905971885) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 577)) (leaf 454248047345)) (.fork (leaf 117111747322053) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 16079800114231795843) (leaf 15976151900248694787)) (.fork (leaf 123709622493385) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1158785629363652716749034913876)) (leaf 671)) (.fork (leaf 53331750035473) (leaf 134702322327605))) (.fork (.fork (leaf 130307497500845) (leaf 58384695)) (.fork (leaf 137997233119347) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 2163392811492445440261135065858036871672676356)) (leaf 46843117578)) (.fork (leaf 464852542219) (leaf 4456873))) (.fork (.fork (leaf 4325757) (leaf 121510062301261)) (.fork (leaf 56628003266567) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 140203907735783)) (leaf 4571537)) (.fork (leaf 70927023825015) (leaf 133606166782051))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4424141)) (.fork (leaf 4506061) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 65427854876743)) (leaf 931005867666333555936184696888)) (.fork (leaf 56187573) (leaf 4334095))) (.fork (.fork (leaf 139104664330421) (leaf 4309291)) (.fork (leaf 72019286728707) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 56515293)) (leaf 106114751766697)) (.fork (leaf 56628540153895) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4473317) (leaf 128107668906121)) (.fork (leaf 52822711) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440571)) (leaf 58006419)) (.fork (leaf 4473321) (leaf 55990941))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 871577492225609516479219892256)) (leaf 4522465)) (.fork (leaf 4424105) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320742936)) (leaf 99513654485013)) (.fork (leaf 122609976598687) (leaf 476665144109))) (.fork (.fork (leaf 139105067229307) (leaf 5021748)) (.fork (leaf 35737416605737) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 85221748859011)) (leaf 4358525)) (.fork (leaf 4555179) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 57285435) (leaf 106115691372703)) (.fork (leaf 121509793341517) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 836910939368709853920291733522)) (leaf 132506789159081)) (.fork (leaf 141303956250817) (leaf 50467438656))) (.fork (.fork (leaf 123709622493337) (leaf 133606032564323)) (.fork (leaf 46732801122309) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4424089)) (leaf 955748349207967563039883952259)) (.fork (leaf 57662313) (leaf 451160662759))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 841863304062557166928214392852)) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53332555702301)) (leaf 95115071070253)) (.fork (leaf 123709085556881) (leaf 112705109844037))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 55777923)) (.fork (leaf 645) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 58384737)) (leaf 124802288115811)) (.fork (leaf 57105189) (leaf 41743278143))) (.fork (.fork (leaf 43756789853) (leaf 1109271653573446052925511303232)) (.fork (leaf 732911281978543928618877485064) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1129071441495734758279226654792)) (leaf 53582199)) (.fork (leaf 136901614297269) (leaf 460154348287))) (.fork (.fork (leaf 4292909) (leaf 4456863)) (.fork (leaf 55253571) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53221707)) (leaf 35737953542169)) (.fork (leaf 4391295) (leaf 57826173))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 112705378295877)) (leaf 97318390243373)) (.fork (leaf 101716973494325) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4211031)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 29140078338053))) (.fork (.fork (leaf 40132468775) (leaf 1010224360840251973481186525208)) (.fork (leaf 4407759) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4522395)) (leaf 67627683438675)) (.fork (leaf 14844279480323) (leaf 4243757))) (.fork (.fork (leaf 54352341) (leaf 85221614641283)) (.fork (leaf 132507057627309) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 110512261243017)) (leaf 4440493)) (.fork (leaf 58399683) (leaf 53328528793617))) (.fork (.fork (leaf 7194383321030331514884) (leaf 105015642742935)) (.fork (leaf 98) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 58219437)) (leaf 4276521)) (.fork (leaf 990414902064898750246514917392) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4588005) (leaf 39033669476355)) (.fork (leaf 4424149) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571583)) (leaf 123709890928845)) (.fork (leaf 631) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 55614063) (leaf 99513654485043)) (.fork (leaf 57645927) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 5021876)) (leaf 85214231765019)) (.fork (leaf 1143928535577249675705230868558) (leaf 26941055115281))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4571563)) (.fork (leaf 615) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 54499815)) (leaf 69826438291503)) (.fork (leaf 1223161534422098876556561989742) (leaf 4465183))) (.fork (.fork (leaf 53205321) (leaf 4227345)) (.fork (leaf 4309253) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 72019286745091)) (leaf 443509318355)) (.fork (leaf 4210971) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 136904835899561)) (leaf 46440415236)) (.fork (leaf 935920755438411884356153589818) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 68726792429613)) (leaf 56628003282983)) (.fork (leaf 25840603750407) (leaf 54319569))) (.fork (.fork (leaf 4571561) (leaf 14844413698051)) (.fork (leaf 66526426767385) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4571575)) (leaf 4522491)) (.fork (leaf 58384725) (leaf 463107498759))) (.fork (.fork (leaf 114912723574861) (leaf 56351433)) (.fork (leaf 123710025162959) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 132506252353737)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 124808731320451))) (.fork (.fork (leaf 4424177) (leaf 47245819920)) (.fork (leaf 1015176725534081272640691126410) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 16084304263614980227)) (leaf 53332555767885)) (.fork (leaf 827006209980988204657079271438) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 54696447) (leaf 4456849)) (leaf 4506085)) (.fork (leaf 85214231748619) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 138005287166179)) (leaf 1054795642494563965795006758954)) (.fork (leaf 448207512287) (leaf 99513654517813))) (.fork (.fork (leaf 136905372803241) (leaf 4235779)) (.fork (leaf 136905372803303) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 137996964618331)) (leaf 461765157637)) (.fork (leaf 112707257344069) (leaf 4555189))) (.fork (.fork (leaf 128108608430249) (leaf 4538755)) (.fork (leaf 4424161) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 99517815234611)) (leaf 25839664226311)) (.fork (leaf 16079734143533146123) (leaf 85218258280459))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 4243789)) (.fork (leaf 134705812644067) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 625)) (leaf 1084509830362490931464203714614)) (.fork (leaf 44535388905489) (leaf 442032743119))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 585)) (leaf 58384669)) (.fork (leaf 4555201) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 58039191)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 43354087511))) (.fork (.fork (leaf 4538769) (leaf 4456919)) (.fork (leaf 5014110) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4563499)) (leaf 436126442177)) (.fork (leaf 50601672770) (leaf 4260217))) (.fork (.fork (leaf 56367819) (leaf 55827081)) (.fork (leaf 1129071441495703231432567619656) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 135805726941411)) (leaf 140204444672231)) (.fork (leaf 132505178595533) (leaf 123709890863261))) (.fork (.fork (leaf 56548065) (leaf 141304224768245)) (.fork (leaf 1247920940039705215139034103928) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 445120127705)) (leaf 4588001)) (.fork (leaf 48051224604) (leaf 437737251523))) (.fork (.fork (leaf 51809779796) (leaf 122606218076311)) (.fork (leaf 473846227747) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 464584073995)) (leaf 103915996749877)) (.fork (leaf 52212482138) (leaf 132506252353681))) (.fork (.fork (leaf 69827243728991) (leaf 138005152948451)) (.fork (leaf 827006209981051255601953816590) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 23641312026627)) (leaf 66526426882133)) (.fork (leaf 69823216672815) (leaf 57252663))) (.fork (.fork (leaf 52228882915343) (leaf 58384727)) (.fork (leaf 56631493189671) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1188490447982663666200514658400)) (leaf 4227357)) (.fork (leaf 583) (leaf 4571565))) (.fork (.fork (leaf 42334217707533) (leaf 4571545)) (.fork (leaf 4522397) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 43435608825863)) (leaf 4440573)) (.fork (leaf 461496689413) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 470893077275) (leaf 33538661785629)) (leaf 54680061)) (.fork (leaf 130) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4366867)) (leaf 52231030431771)) (.fork (leaf 69827109511271) (leaf 66527500509225))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 467805692693)) (.fork (leaf 812149115899509316028228730888) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 139104664461493)) (leaf 51944013910)) (.fork (leaf 95115071037453) (leaf 4456929))) (.fork (.fork (leaf 4325659) (leaf 4506063)) (.fork (leaf 1228113899115955198964373258352) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 58384705)) (leaf 136901614280857)) (.fork (leaf 18143888236565) (leaf 116008879808643))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 132505178579089)) (.fork (leaf 4210987) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 673482905652448238364382052364)) (leaf 120407194820635)) (.fork (leaf 4530727) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4489723) (leaf 4473257)) (leaf 1178595087991454503742496538716)) (.fork (leaf 665) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 18144022454287)) (leaf 4596271)) (.fork (leaf 4588027) (leaf 4407707))) (.fork (.fork (leaf 131406606491791) (leaf 66524279119913)) (.fork (leaf 53778831) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 138005018534011)) (leaf 445254361817)) (.fork (leaf 35737416622125) (leaf 53188935))) (.fork (.fork (leaf 53926305) (leaf 990414902064898750246649135120)) (.fork (leaf 1044890913106887354177939357734) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 132507057823917)) (leaf 4456945)) (.fork (leaf 112711552868493) (leaf 679))) (.fork (.fork (leaf 51407077454) (leaf 757673105447744466510940487698)) (.fork (leaf 53332690001951) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 67627817787491)) (leaf 114912455172233)) (.fork (leaf 647) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4489665)) (leaf 4309293)) (.fork (leaf 121506572230797) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 643)) (leaf 4456953)) (.fork (leaf 464449839883) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 112706183635021) (leaf 4342113)) (.fork (leaf 53331750395977) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1109271653573455062323789299776)) (leaf 122608365592731)) (.fork (leaf 53332689936415) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 476933612333) (leaf 136905641074869)) (.fork (leaf 56531679) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 112713163448397)) (leaf 4473301)) (.fork (leaf 140204578824383) (leaf 467671458581))) (.fork (.fork (leaf 4489697) (leaf 110512261177481)) (.fork (leaf 70926889607285) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140204578889967)) (leaf 4391289)) (.fork (leaf 137997233119323) (leaf 136904298930389))) (.fork (.fork (leaf 42334217805837) (leaf 35737416605713)) (.fork (leaf 52883652708) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4374849)) (leaf 4456943)) (.fork (leaf 437334549187) (leaf 226))) (.fork (.fork (leaf 31339772813353) (leaf 4440451)) (.fork (leaf 99509627953173) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53025075)) (leaf 55958169)) (.fork (leaf 4235779) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 55530505183301) (leaf 125907840344261)) (.fork (leaf 139103053652125) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 931005867666333557036501762104)) (leaf 87421577486363)) (.fork (leaf 4424129) (leaf 66527500738633))) (.fork (.fork (leaf 21441483431939) (leaf 1188499817268455153417690808416)) (.fork (leaf 70926620958785) (leaf 447939044063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec5604b0b9586239c5604b099586088c1244b0795861a6c124498f931e2b0a582cac3046a2b02581c3cb15852c0605c8ac295ff22e45614afd85422b0a57dc5fd03452be644f85ad01852bde2d5847f099a1a0c10787c7026e1dcc3f683a900e12bd6381825695e70dd41d24ae980262b861848464956b2ad455889010066136413e82850432057c3028ab895bf0bc45028a0315be1a6445e84eb12762b542f08ae108652bc63ec85c509262bbc53784f107762bc45588901156a29bc534821902be2b9c30282b715720f2414282fd09b208ac087814b15d12bc613e8337137a0a12574c58f15d12bbe534853915d52bb610f869714ae296c3e14aeb8dbe2ba64dd833e95cf2ac448089e913ca08640af8605156d2b964518ae389d62372570c81b07012b7e56b82f101461a6430b84eb0ada237451281fb126d2b764298565047524de43f8937126224cc3fd843300f60fca49bcaaf0f6e038c36c807b0ff624dc2194ac79562240410c815f0c0a2af256dcad315ae2b6c24288a309d61df40518abf11ba07ec03d8ac70866258450f8236958f16c424288a309d6028c3be8ac695b72b5c569877d090a028c4b2896b15b308dc50d856c95a716c456bc1c50e8e07ec43f8ad515ae24cc49b8ad295af2b5c131866f0e8e0afc0fd88bd00f628042194ad781c60fcc3db8aaf12621fea56ac93512722b4e55787fb15a31b643db4acf84fa0cdc1dd4acd875e289c5108911005e1574565c56d12c208da564c38108652b1e2b68abf144a237421981fb00f52b160fe805c958321ec5604ac38b162b063428396957f2afc4b08969046e287445e4abf8ada286c511823712c622f255eca91152a2aee1d289e10d212ae64f189e7156f0e945478690956b225c559c83b1563240416d4aaf8bfa141a556c2df09492aae3b484a4955311e42524aa782c61292552c83f09492a8e34684a4954300d42524a9f91a2129254ec5d709492a6e0f484a4953312944378184952f12941268184952b12941ee8184952712943d08184952312940c58184951f12941898184951b12941dc86be9517129405486be9513129445386be950f12942db86be950b13f42bc4a8383a615e2540c6450af129fe1ad857894fb014c2bc4a7b91de15e253cc3410d7d29de46b86be94eb1b3435f4a7387ce1afa538c6270d7d29be35f878f07b529b635f823907b529ae35f86b307b529a635f88c107b5299e35f85cb07b5299635f872507b5298e252819d01912986252831d0191297e25280190191297625289190191296e35f86c7061d296635f83e1061d295e35f80d3061d295635f87a7061d294e446857894a30a4c2bc4a4f8e2a15e2526c4250af1292e088857894931f9c2bc4a4789e615e2522c3390af1290e2bc85d5049129062bc8731049128fe2bc8445049128f62bc8809049128ee2bc851b049128e622f80c8946f05240644a3590420322519c537019128c633a80c8945f0c7c0644a2d878e0322515c0c9116a1e6a514c0c9053a1e6a513c0c9085e1e6a512c0c90fee1e6a511c0c909fe1e6a510c0c903aa1e6a50fc0c906ba1e6a50ec0c900aa1e6a50dc0c911e21e6a50cc0c90d9e0c3a50bc0c907d20c3a50ac0c901ae0c3a509c0c90f5e0c3a508c6150af1283e1778578941b1dec2bc4a0b861e05b40644a09861e212c0644a07861e156c0644a05861e1fbc0004a03861e07340004a01861e0d5400049ff882606124fec4e1030927ee0db818493f323540c249f7856606124fac251030927ce1ef818493e3061449484a493df061431784a493db0c1c0c249eb830a219c25249e9830a08fc25249e7830a0f4c25249e5830a232425249e3830a0ab425249e1830a1cb425249df830a1d2c1ed49dd830a116c1ed49db830a207c1ed49d9871a09224ebc08504912756443824893a70ddc1ed49d180de0f6a4e7c87307b527362c083da939709541ed49c98d920f6a4e3c3e307b5271606a83da93871ea41ed49c187b61fe435f49bf87b6141435f49bd87b611ac35f49bb87b60e5435f49b9830a044c3cd49b7830a1fa43cd49b5830a13d43cd49b3830a07243cd49b1921e09224d7c53f049126b633d824893570e2c12449a98b2a09224d3c26f049126963728248934709240358578934309244388578933f15f4124499d8492093c2bc499b849203342bc4999849212ac2bc4997849206342bc4995849218b42bc499384921e542bc4991849202fc2bc498f876209224c6c48f0f35262e0bb879a931321643cd498787861e6a4c2c0b30f35260e457879a930317043cd497f91d21e6a4bec5f10f3525ee167879a92f31e6c33e80c892ef1e6c04180c892eb1e6c44280c892e716643cd49718f361b9c064496f8f3603b4064496d8f361324064496b8f360c9c06449698f36008406449678f36241406449658f360b9406449638f361dac06449618f3611ec064495f8f3610c4000495d8f36047c000495b8f36140c0004959827e09224abc81504912556295824892a707dc12449518cca09224a7c3790491253600080750f35252e00088770f35252600085870f35251e000825b0f3525162308000928714ec000494183fe000249fc321000124f600087d3061d24ee000872f061d24e60008807061d24de0008519061d24d60008373061d24ce0008067061d24c6000886d061d) (q (ReplayFast.packedGroup 6 0x2641d28ab10b45324626f83090149323e20586910ece0e8a55ec475043209f430d833708160a141d185510ece2af263ec3f9184214e419f8a6718f931e65df853907f20bf42e283c909260adc3de8c790ced276e5cf89da983f12d460f4c1d8ffe307255acab500352b4e10a8ad2958f2b1c1194c219842163a646c5c30612077a63acc750fa1322e4548913050930c65348a6f067e1f6414280e9122619dc454863c97ef06ec29483eb060a1ad4393836908de2fdc61882790cc613ac272825717de2f1c56f4c898006108c3184c8784ae3216272866299072a1c54582b097e72dbc5428b7b0faa2fcc1418c818612137a63fc423000527e65d4860f13f206aa63ec2850fb231ee19b8c5c98f32a4c54c83a5050a1f642a8863d0816244c4544c778ee60ea262ccc590cc131d634887670d15276e4ed89dd000931ce05a8c71824a0c42637cb9d14312fde5fb8ad298db0c242e14c6393ce2a4c54b83a50d22318c3ec4ab988ea0e8c2a8876715712ade20583a30aa21d9c55b4c61845e16925cbcb970c852efe5df828515221f642788c61074931ae13c861698572a64615828498d3119c2004c678df6193a61ec60b1879319611788b098c72eec2788c618aa20eec205861a98bf18f433b4c5d877613c25facbf510c9316e5b787d498b31bec2774c5786ce3156191827098a709e40938c5180c21532627c127189b018441b4ac397162b0a560c8b711e52b0e1be866d158604545604c4b974206ca563c91d156b09ac610c14b184208ac0198ab5158e09f261cc09b0ee630e43e34c498c161a4a623c3af05e209e4617cc2f0a993116305835f1887151c2004c41981a170a61fc60b065230f2575caeb0f1200da61ec21d00e12ace19b8ab3013130ee42b87129873151c4168401026e182c61a821d04a601c261bc48d0bed30d64698b550bb130ce35a87269863228c2428407106e30be03087ab024e1b4424d83cc985b0f34093806098572a4c1d28acf8fb22ac456784f097ef2fdc10a4a199432296c5308a8b031d30a6074885c984f2194612c687017a143c47d4c238dbe124a610c10f0fb1307e2b888c303c23076300839915a5306e5dc84070d0e23ec28780bd10ca036433181bb09ca14a41f586d1060a126c35a83cd0e4e049c1b4806102b6153444a8279005e185c1d788a3021213ac55f881b159222f446e81fb17de095a60cc7c70ee5305e2468186982b23f44e3851098272e242438b230a2130465e98622981f2e5424b85250cfd303618487e49817108c0864c098cce049407e4c078f56064c368879297ff2ffc49887fb07e62b6c203868711f6143c05e886501b21eaa602c9ef06e9300e5a18a6905fe188c14b88ad0e32136c59c8a0714162912600c159130608425ffcaaf0f6e038c56d84070d0e23ec28780bd10ca03643d54bfd978e22f25fdc6870f5623ec06c850f10ca02f25fcc4eb0d3208da5fbc8fb0a1e02f44328bf581b21eaa5e7cbcf125d2fce5cf82530fda2cf40984bf190ae1a7256ac317024a1ff2564c93b15922b5255fc2f10bc20d2427588a30d32185c55f4bef940624da5f6c857032d2fae50782ab17d22f6c11d4be9941e2a141f882ab0e212f9e184892e97cb1bec4524be3821a108c2854be183421eec456864f08d92f7e191839a97bb215c18b4bdb914a1bec4934bd9891a12ca5ebc5cf0e212f5614d8bd38df606d25e8c5c3179f0c240094bcd925e0c2448f4adf940a280c45e893b12d22b542198adf07022afc40d861717961782572c96112c615b445e861715c92f2e45184ea97932b5c242840702f92f1e46e81fa95a705f43e6816f15a52bae29c8aea978b0e941428ab1178709f419b4bc197761a425dfc21904fa0cdc1dd84f10fb12ef6205855107492eee480860495632ac40af4ab3956602525dcc77d15a52b5e0518ad6976f17f44194bb5812622425d9c5a104e92ec63778402975f03c43e44bad89a606b25d5c32f00552ea64868610974f0bb43bc4ba5890605aa5d1c8490ab12e8610f8696973f0eac0504b9d913e16b25cdc2890e112e6620c8102972f0d0c01f4b9591b217725c9c2bb0e7d2e4622a8142971f205c2964b8d83f219aa5c5c37b00f12e2606f87b0970f12e40cd4b85922e18725c1c2f70f052e06429856496ff08b43524b7d89122b025bdc17315812de64278ac096ef157c5604b7584522b025b9c6a115812dc62fe865c96df2b041c9857896db2b04047857894a7294c5604b6b899e2b025b4c1a915812d9e1958ac096cb009c5604b6392122b025b0c60d15812d7e1758ac096bb1dd45604b5b89022b025acc16915812d5e12e8ac096ab2b043698ac296a72b041f68ac296a32b0406d8ac2969f2b0425b8ac2969b2b040cc8ac296972b0418d8ac296932b0400a8ac2968f2b0448a8ac2968b2b0417a8ac296872b04344857896832b041d08578967f21d45604b3d8b062b0259dc25915812ce62fe842b061d2cde1a68ac2966b01145614b3391c22b0a598c5e515852cbe1628ac2965b2b0c0168248936326c45614b2b9586184c1244b298b5e2b0a593c70b15852c9620d8ac2964704145614b218fc22b0a58fc1bf15852c761a28ac296372b0430f8ac296332b0417c8ac2962f1e145614b159586122c5604b1395861a9c5604b1195820efc5614b0f958602bc5604b0d9586) (ReplayFast.packedGroup 6 0xa5c19d85b31a522bcc0dd85291862102c50d8bef140a280c4f083a50f56154423a886b02fa311c60d81090ada33ec2c48d2b0b8e28345eb4af38d222eec579855113b20e925ebca5914aa2f5a579c3a314b629545dd87670aa218d41d28b2d180a2c6c59b8137167e1122696cbb515ca198c01e85ab08fe133404685f91442349415b829f0fb22ac413e8c970f1200dc24988b711e61a0c3e38773013606ec294885d1862102c5378a9b0a3a0a5c2608b6d143625d45f78a05140634b45da8ae50cc600f42d5847f099a02342fc8a211a4a0adc14f87d9156209f464b8789006e124c45b88f30d061f1c3b983a90136083c42e8c310b46102c1d18a6f1536147414b871d0c52286c5d28a2f10fa04dc57981bb0a5230c42058bef140a280c4f083a50f56154423a886b02fa311c60d81090ada33ec2c48ba5176a14cc6938ba309a20e7c41c80710b8e1c345288adc95e71a445dd87670aa218d41d28b2d166e27645794d2d9a5234b45728663007a16ac23f84cd011a17e45108d25056e0a7c42e87d9156209f45378c3108162eec2a883a502fa325c24988b711e61a0c3e38773013606ec29487ab0da2126c1e6812700c2153413c82f117de07ec56f88dd09d61a646238a03140a042467d8b2d07461d9c31a88cf176a204c3c485a31536147414b85b3098225d452c8a55142229fc38889d90b9e348457985c70d962c4c67189af00b934b634889e1074a1eac2a8847510d605f46238c1b021215b467d85891a56171c5068b3b034134ae36d8839005134a65728663007a16ac23f84cd011a17e45108d25056e0a7c3ec8ab104fa325c3c48037092622dc47986830f8e1dcc04d81bb0a52083c42e8c31081629bc54d851d052e0cec2608b6d143625d45f78a5b14aa281450185b90e9a109c1d281370aa230d459f847517762e8c43586910f5605f46238c1b021215b467d858912161b6c0d08a0d0b8d349e5da8a5714aa349c26187c100e2026404484f89a4f295c52a84d1073e20e403881d1057a171a692ca1b13ca0e945728663007a16ac23f84cd011a17e44f487ab0d2234945dd885d0aa2102c6184d259442287c50e8721053e23cc15b868312da05f43e3856d0ee6026c60d4d23973e296c52a811716ee1cd263ec9bd18f934865da8b2d0596239404c8037165e16e46024bb98b0a0c125dfc9eb13d227945df4ad795ae08da565cb850419316659580f3134e077263dc12b18f6316416349c3976611cc4e18602979305f45138a21080e2f245dc8aca9a3f2ecc58a8b1111fd28665ce87a31431347661d81969a3725d40e74d1994ba298c3884d178d022d2c4454d158d0e23ec28780bd10ca036429488130da21b2c24d8b23189d344e46e85309a23226432d899e9a1f145421d4d0d8e760e42685c72111e5342634187c69a0f263c0f14d0596562c8c02e83f507062b62559cab30509340e2fe81c29a032db459d8a110dae0682671cad919c608da60cc09b0d06306267fcb9914ae296413d4bd794fe2f5a67ec96512d62b6407a868711f6143c05e886501b21eaa67dc04108ae0514564834911792fc6522871117e21032577c53907f20bf405b81d702ae09cc01285570fb61c0c34982570c162bbc20084930a8e17141af493181c60fcc3db87fb12622aba5dfcbbf1573332c5e04abd95722af267cc67306c133de27281f499eb23ec3434cf3893630b6616854c95b30bc445186990c2e2b6260acb89131e3052678cb89131e06e459481e298f72d0c2bf8072992f325c63d8aee95c7294c5c7878a9787296452a8a850b1a1c42573c9eb15ce2f0c1424ae597fe05f255fca2b1452289c51082f1157e2b9440d823715921a6457188bc99df018c589876295772a5c5498ab184322ac45dd8aba99db2e0408086db0eb5309e06c8c2699d7108c18c4ac593622e3c4d38b2707fe2b12674c3d7169a21a2673cb8f1656261c4c68508964b2e3c5958b2499cb01fc53f8b8114060bfc0058297045e23e418c810d10c6238c5bf86ad1069338e5088b6d12ea1b6c01b86d716760682592c7b9164a14225e7cb410f322f3c56e4bd199aa2f4456e4bed862e2fb456e4ce1973e296c52a8c3511ee319e63381b499bf2e1c1b74cdd970226a4273815899b7204c3654cd98432168a66bca530ad604843c54cd594aa295c0e84cd396de0fc454287d499a30a5c4928a70999f294c1c4875d02f533360ad8894988b0c243cb4af5856e2b1c0eb815704e600942ab87db15ea1a4c5788c4499972a3c54a8acf874a2b3c1424cc992662e5a663c3610ce60a8a606cc0d0f2d33161298cb911d631943ac4c9794de26f41424c9b971e294c4728c971935330e1e684389983302c0054cbf880e2ee42b64c0998122d5a65ecae1123d31f64dd8c7c99332e3c529846307e23262615c7d9153213c461583ba989f0f34627830099770c8c04f4c2b952e30aa65ccb3d0fda166a615cc2b13c2278c34882851776318e19b821904f930ae6318c2a996f1fb461c4cb5966e24aa659c40b074615443b38aba99631c5c4454c31937a26ec6184caf8d0603ba656c27f001227b2655c7bd092532a65298b8f0f15329e52a8a570c8132965cf892a994712340c84ca188a61b2a64fcaef092532762a386eb03dd317662e87d8993723942364c9988da325e56a856a992b1eac368849a9927))) (q (ReplayFast.packedGroup 6 0x37662238a9a9baf1eb45384dd582f228b26e9c85b145937462b38b389b9f1e044544dcd8ee6026a6e5c3af0211372635a82a695a723ec5694aaf88ae2aba6e3c81b155f0e045574c099702170c1e0801309312e7e5cf8c0902612f465ca8bd099332ea464c4beb97022faa695cba91a5533865d48ce099632e146584c0f8362303a698cb331a6130065c08c009b8b2ea447b4cb9970a32e265acb9f19692e865d086f89b872e7c0024dc1975e238a6dfcbaf0c7536f65d785e89b772ebc1a74db99752017a6dbcba905a92e665cc84089b6b2e643794db39702218a6d8cb810f2136be58286b09b5b2e8c4114dab974608026d4c9770e9d369e5c0875a97172e2c3ef4da5976611ca6d1cb9f089136865b681a09b3f2ecc35d4d9d973e1cd26cdcb9f026136665cf82b09b2f2ea42ff4d9597521d7a6c9cb85072136465c2808a9b1f2ea42364d8d975223da6c5cba10f8536265d080ea9b0f2e541ab4d85972a23aa6c1cb9503a136065ca80509aff2e142cd4d7d972a13e26bdcbb311fd35e64e0865e9aef2ecc2ba4d75976603126b9cba9121535c65d481aa9adf2ea42684d6d97520cb26b5cb9f031135a65d982d89acf2e540434d65972a0e3a6b1cb95111135865ca82089abf2e641db4d5d9752183a6adcba9005135665c082109aaf2e542a14d55972a19fa6a9c9bf0f1935465c0882e9a9f2e042344d4d970215226a5cb8102b135264f886fc9a8f2e641134d4597321a7a6a1cb4300e535065ca86409a7f2ebc0244d2f965634ba69eca0916fe1d82579ca5315e531665c78c58980b26b460a4d1b9362346a683cb891a0d32a65b18ca8994f2e546534cd5972a335266bcb8f19ad320e5cf8c82986b2e7c61a4ce9976633a268bcb851a2d2bee5838afa965b2cb46024cef976633ba69dcb9f0f3e2c542544cf1934a121c6784c79937a31e2694cd2906c534e65cf89b3136e0c0c58184a89a6f294c5b18af296a72ebc1634bf197e22d4c6694bf196de280c52c8a55150a2fa41558a0f07e208945f884af132215ec2534c61826e20b43e34cd393de296452a8be919a631841d94d358846153a699cb850ade004c18c830908461194285888b14661d7a698cb9f10c20ff44954d2f971e0174109850899e72eac3744d23967a348a56ccac909d62b6413c817c98a72e2c3834abf94a2173c5078adc959b2e2c20b4c8594a2247c52982cb15e5309e61386630f5606ec2728529190a2b3436881fb0212126c55f83cd18a605f2566c7ab159a1b4467986f09a0b0c2434a4b258f96269c5924d15889e1f1c323868295bf287450f8add17a218a467dcb3906461c625fbc629124e0c8c37d879d09b629145058991094d306e50584a698f7293c3b78baf150626fc5bc814d18f524c61318930999b1ad43938369199928be01282731577055c63ec1d7158f2b1c05b82fd18fa09f455d83f9145e14e260fcc1f0f552f2617e83c8984f1eac6138bc8988f17e45ddc08d19c7133457ac47f0b562b42577c13d127b24f45778bbf15e928be5df82b6927b30ac5774ad1807a198c5724bff97fe198c2728a0504ad2b6e56d817c97ff2ffc0be4abd8c362af42054c8597de095a5e3cbc7190a2b425e3ca0304ad2b6e498840715b52b465ff817c955f2b445574cfd9a4e33f42754d279a4e2f1c49e89369a4f24ec45e8d299a52349c0648827061d349e693879b0eda0322693c00110860c3a694cd291a4e00042a9830e9a4f1e6c17380c89a5303240a9830e9a5b2e2c13b8818992f26945c4898f109a2c7c2884ab197560a5438b86e89a032ecc1214ac997de07ec5028a030bc2237440d8ac9117934966928a2114de2a6c28e8297098225d46804c3192622b6c203817c9a4b29bc5b68a211536147414b82ff0fb22b94331803d0b5611fc266808d0bf2349415b829f10ba30c42058ab10b4609f464b8493116e23cc34187c70ee6026c0dd88130f1200dc6968d291a4e28bc5d28529041e0e8c50d893115b62fbc0fd8a051406338c572809b0376204c294893115b62fbc0fd8a05140611d45dd88cf10d61a443d586d109360f34093817d00c2101c6238c1b17ee1534084856d04f233ec56f88dd09d6341468a4ce38aa20e944f086910f561d9c36888cf0c6a126c1e6812702fa01842038c4718362fdc2a681090ada09e467d8adf11ba13ac6828ce316c62bca671c7ab165a2e94365826519c626646028b3710fa04da671c5290da21a1c47d849b079a10e41b287cb1241348613289af06ca26346954d059342292c5288a4f0602171c68286ca9a2b34545b18af29a2b1624572809b0376204c331803d07521b2c5958265080a0d9419680290c9a26bc5d18829173634542e380710bbe2f42579cb8f0ad5349e69384c712062bca693c3a50aa22eec348884105c62bce3658099149e2d942b54d299a5234b45728663007a16ac23f84cd011a17e45108d25056e0a7c3ec8ab104fa325c3c48037092622dc47986830f8e1dcc04d81bb1026217461885a314de2a6c28e829705fe2db45798ae50376204c618840b16da2eec2a883a5098e240c3658099149e2d942b54af38d22210417180990d962d94527856a9a532b94331803d0b5611fc266808d0bf2288469282b7053e1f64558827d192e1e2401b8493116e23cc34187c70ee6026c107885d1862102c5378a9b0a3a) (q (ReplayFast.packedGroup 6 0x3a5a787c1711d2d3c36761807d1a213c2e73b8bf89e130fd41c18f079ce62fe2782ccbf1cea258456b4f039b9624447398961183d3c0649a89391cfd311e6858c471a123bfe6e68c269dfb233c4ec85b908b237ec5898e9c9df7158c5964ef992ae2c0c6ef4cb388ea32ca77bcbbd13ce2f0277ac9bb15e932d66e18cb507aa2e72779cbf5184930864dd8c2098eb37347754c2998be30a26e7c8cf08ea392c5de8cd9003e2cbc70049eb9376308a614c9bb18513b5676a89eb13d227946e78c8b15222a5463a4ef196fa01b425d8d9a9ddf26cc4da8d710c7235ba776c96d197e259c50d8e7515ad3bae0dd8c870a523ba66178eda9dcf2cec6bf4edf9dbe2f1276ec96715ae3b744b68e7317f22b246248c6b0a5230ba66fcc2d1892337a772ca13142a2b2a771c9e913ca3b8666c8c931dbf2a3c5e04a01927a3254616896d12ce2f2c76cced918d5344e6898a010b8e17840a24a01940224da76ecbb91999337e2948c949c5f18a40098e2f15c2337c39d8aca9db725b44b38ad89db339dc50d8bf89daf25c44b78d29176f076c5db4ed593d2279423a8ab69da73b4c4b7896d12ce39dc6358a251446286c49b8bf917f93b4e4b7896717962b5c50f8a1d17fa24da699cba91a6533165ca87ed19892f864ba8b6d17c12abe02d84330ff622f42e382210e1e18dc5574d21971e2ea46904bb780b62eda5e7ca4917122f3a64dca4f1752326a6e3c05b08661fec45e83491b8d3b4602d84330ff6171c0208aae9a1b2e145ae8d0c9d9f2cac5c783310a11354e5848673001a354a766c9910ce615cc4624c5b93de049444e8c5a9d97108c3608c1a9d932c2c05d87eb0bdd3b1e54684af10a202aa6d0c975095e09a46d04ec59616169c02685ee9d8726442d383cf11893b0658485210c4a354a75fcb0b0a420d442f74ebd93de1bec2078c5a9d771bec0658c1a9d7325d437d87bb1b413ade58481831aa53ad64c8823d11893ace4f7828318b53ac64f7809718b53abe4f785a518b53ab6546856101553aae4ba86dd1b413aa64ba80e71b413a9e4ba83f71b41333e5c78cce9827263c4d58c1297e727bc2c68bf29d4b263c5c4836a9d47263c5c48652972f263c5c488fc937326e45cb4ea1974a29742974e9f96562e3c3264e9d96562e3c02e4e9b96562e3c1b24e99931e2e2447e4e97931e2e242884e9596562e3c0ee4e9396562e3c2844e91970e079a747cb8f14a61252746cb8f14a6217a745cb8d0c953a265c78a5302f53a1e5d682fa9d0b2dfc50488349d072e245a082449d032e245a084a0973b2e744af88ca9cff016c21987fb0bc2371a57cc95f15f12dc65c88a5516e133264dc8cc89a8726fc09288111a8539f64df84230a4e350a73dc9bf061207cc6a14cc3937e1bec3308d429b9326fc09d8d4295df1eac0c98aef0b0a18aa5dcc7ab15de2ee2626c921060237246264ad392420c046618ad298a324846e48c5099eb24846618cf4983b248405e8c1c98670c04619836908dd39e61808ad3017a143a635c17d18d615b265fccbf02f93336666817c9cef05f413c82f09ceb05f42038484983f08dc2ae810898c7318c1424c21867e00dc36f878897930cfc15b8c2117912bd619f803718421882611cc23067d30a6614833e97770adc2278bbb116e015a55ac2b7006e2ad41e44c7d856e0fe45e44ac195820ada623cc47053e0ada671cce3041e04da634c13718fa31a255dcabb0b3a07ba657c1ef195e2bd2517c25700e228bc42280fe99ef095c3658cf7183d312612b8c4901fd39ce017856c98eb31d41d24cd999b20262563cac70a02113a738c647089d31de0388c7715a1317e62f87d8994300dc1fc8620927b24f4650499f8ce6147c4cf4afb8ce60fec57d4e6f8ce61c7a736c673008d39ae33988ec9cd319cc3944e678a2a0792732c5150be92a6e0928733153529c609284b114e12916092840d1489398e092892c9cc3108c0ca8a709cbf108c07d8a449673108c3548b389cbb108c0724e5b8846151272cc4230ba1395e21186509cab108c1d64e5388460eca5abc30900ee2d5a728c30901622ce2727c3090415393618486c4962f02ec3d98b1692e702ec3ab89729a3702ec14c8d1a9c9702ec45f4e4981761732723c0bb03b127b644787a513d92cb6447844b1659391644785c89c87223c1544e41895e1bdc5224a2d895e12445164e3f895e05d459c4e3d895e22ea71dc4af119938e6257850c9c6f12bc4234e358646147454d4e3386461abc5164e318646033a717c323088135e62d385231af138b62d3820712e538ae2d3889a9c53169c3fa4e278b4e1ae2712c5a70989388e290831513d938862908017162d387e290854112e5387629081ed1659386e29087f11a35386629087bf15f5385e29086c29c2b14841204e138a42179a708c521023924c645e85c706920512689c8bd0b8e344c4984e0f8df6202c54d4e0d8df600445384e0b8df621e45ab4e098df6136c5224e078df608c45164e058df616fc59c4e038df61d0a6a4c21b1a91380639b8b2c9bff20345964dfd82662cb26fdc635165937e606889ec9bef12b44f64df5894635e26f9c1eb133d37c6221899e9bdf046468d4ded885a346a6f5c71b1a3537a627b8d1a9bcf145c68d4de5829e25ca6f1c3710ea137863708afa9bbf019457d4ddd825e2a6a6edc2af1535) (ReplayFast.packedGroup 6 0x3f843888ff196a239041124fe58d6e294438b8fe7857a2f427eacf4f1faa3e544888ac91fce3d3c59d8fe09fcf3c2c5fc8c1f1ea63f9c64a852903762ee43958fe518a13fa67f48c6298830ca45a98c411af93fbe6518da11fdb2d2c5794feb9a6e3ca27f4c38908c63dfa7f3cc9f18ba2af44678a6f137a318c47287551e522acc4d78fa89fcb254c6e68c9f18562bc41af8c4318ba2af432c8f9514ae29644d48fe501ee085c64e8c3d0e2e3f9c64f8c5d157a19647e94fe79ce6041c6ca850b1a6a36d45bf8da69fcb26a44a98c9f18ba2af432c8d589fc7332c1de8dfa9fc3284436b8f551fbf394c7534fd5993e30b473b8dcb1faa3d4a7eec38908c634927eacc2d15923f547854fdb904a220c6924fd996c22bca7ebcc97189d3f566168ac91796286c6358c5d157a1964618895319ea3f4e4d48fd18202369a7e7cca315e5361e26587171b0d3cce5648f0b1676284436b8f33044a3c327e6ce710b6a33ba7e5cc950a5206ec6e68d0915822a4c54b8f6a9dff31d464e8efe9f93259c7b6cc950a5206ec6e68d0915822a4c7b64fc7919e3dd458a8b111d3a3a7c4cc89ff1e6a2ae27e2cb2f1b493f0e03f814d0596324a653c3d1149a2d842ef8ca69edb2a5c7b64f819f023e9263ac5c506be2b946578c9d18e93f060918e450b3e35cc6ae85890b7232b24c6c74d18ba2af44358d6d119e29bc6318f13131a2f0474f84bd19962c4c79a4fbf96021a8c6f34fbd96ee03f47318d749873259c2e2835f1b9a34245608a5d14be30e27ddc42719493ed65108fb49efb2b2476d8f0b14422b02500cae5159224f466d8a01037637346848ac114423df27dccf971f4632527dbcf951222372c60f8e771442286c6168e731f6b25b47d24fb38256329a7d8cca31d1d329e2658c7398e6329a7d7cb291d313eb64ab8f449f573ca46164ea1951e3a827cdcdcd1eb6327c6158af106be310c4de8bb918ba2af47ba839f160230f463087ed1f353ea65938d2f1d3a2f0400f8cca9f4f289c7d2cac1192a3e8e68485291b9a06ea671cba50976379c5808ce29f4306ec2948c9518593d5e6e58c951ead30e64a88b9b14b6067c7c28de7176a2c046dc8c6718713e466188a5714aa360c6be88db17563e427c2c8cf135e25447c28e9c9f3f2e9425d8de71602318278ecf1d18653e765f2864e9923324461a4f91989e3c765918e989a9f233c32c89af12a6369c4c48d4f1d263c745888dde9f3729bc7a48c29191630b47c788cf1f363a744d089ab18662d9c46d8f909f3729bc7a48c29191630b47c78b111ee93e665aa8d749f2f2efc6158ac09f2b2ee46664f9398a2254c7a54f918996361a6a7c949140a25a40de8dc69b0f295c52a8c731b0d35366a689971a9d3e3e7a48c29157a3b5462e8c95193e14a40dd8dcd1a122b045498a9719653e2e6e68d0916ce0d7c6218ba308220cec61b8c551b222bb446d8f8a9f1b25446ac4f8b987a0b747384f89877a3e1e59b8dfa9ee727646fd4f6f919e3db47b78e7317f23dcc74d8e9f132e3e165888de69f073a744d58c95189d3e0654b8a9318c63dfe7bc8bc49dd32b247bd8bca9efb3df45138ee915813df65648bcb192a30b47bdcc6b12c23c2a649cc9319b23de64f08bc09eef25847394f7592b222ac6f34f739eda21ac46789591156379c6ad8b15162227fc74e8bc113323cd45de4f71934e1f2c74d4f6f9eda21ac4678d5b0b1226345e08e9b1d3e2ef44cc8b131bf53db626382e31ed72f045de4f0d94b2295453f8710961f295c52a8d87083e35f27b4c12d1a1e2adc3918e9c933f254c6004d2192d6254c4d78b2b1a4225ac4b48953135e2cac4c4898b037a3a6c0ed8123054639145838ec3133e167c7b44d219aa217ec32488f51c8e39140488e9d1a422c3c4408f0c9ed322046ad4c7398e63a0a7b3cf4918523b547ac4f6394de3d246148c8b135e25d456c8f6302021f2c55b8e9b054633e46a64ab788ea131c1718ab69ecb317455e8659135e35627b1c659135e04046a64f61978a2acc33c8b73034e3af47afc49f1ae93b367ad886b119e25ac4b68b2b1d3a3a6c5878405131a356c03e88810b7237c476689bd1bed3d6e64f8c5d14de3d6a7aecf59119e269c5108a6f0f96325474d8529037637346848ac1193e3d3c62e8f5b898e0b8c4de8ab918c53d665108abd18ba325464f8c198a522b0460c81ba9eaf30b473b4f5594b2295453f872b0e213d4e5028bef1da324c449a893912763b427a8ce77192a30b27a7ca691de93d36578835f15ca338c6308c7598ea2b027a5c9a902023542610c5391e9229a46104f4995ca342c6238d0918e939067208991095e15ec60d4f4794b629545bd8da29e8b125c6ef4c2994d230a27a1c9bb18453d06541806d1cf93cfe52d8a571b113cf65128a231c093cee5df85389e730b0c1c28db89e6f016c6948e3e9e6b16e42638dfa9e6736847854f31943e287459c4f2f94ce3c8a796c96712da31ac56b4f2b86623a52794c93d19293c9e5138e349e4b35d46068b529e4717144dd8bc9184630ac29c4f21851e2f0278fcc771a121714560835f184e310c61e4f1d929e246c6004dab994a370c6d583d50592389c5ce4dab994a370c1ea8daa9e3731ac56b4ad19cea32fc50d8ad695ef2bdc5684f19966e32d278bc71703963c566308c769e2716246b64f119646)))) (q (q (ReplayFast.packedGroup 6 0x2d34579502d9faa29bc4de8c9f18ba318c55e900b19962f04420886b18562bc41af89f91ab61f042c48ad9185a325459d8d370a52188c0dd8bd31b9a40946304ce58b9e405e5eb8ce5202d2d565d285b91d722f145aa8a7d1d7933fe6918c609e7f2e942138eb9167e3182815ca1b202640a464f8fd518562bc41af8c4318ba2af409689bd15922f2c5728c3114de336c79481bb185a31ac807839f187a409c19484cb156633c462750278b9e29fc5288a5714aa2d4c14887e517b231b455f870d1af9403e64f8c2b15e20d7c7ea8dcd201e317455e886b14de26f463190270b9e37346848a0d14a23f5464f8c2b15e20d7c6218c5d157a21ac53789bd18c640848158c611fea35c45d383ef04be39c464e8f3f19fd409e559900b19962f0442085891ab5403e5068ba5084e2f5c6308225167e368267fc9f917813cfe3e78f3f0d5a020469a8cfea0572cfc43e902b201d3aae62d8eaaa057368420850219b9a34247ea8c9f18562bc462e8abd10d62e8c6b883ef009e39c27faca0d09863fd461e50139faa29bc4de8c9f18ba318c55e89a71eb6404c81080f316262f0466585b91ee540a664f8fd518562bc41af8c5d157a40a47ba88ab1f7e2c14588902120563d5c294893d16c606ec6e68c61204a293c813502b9faa327c62e8abd0cb2408c7f95029993e34346168fd518ba2af432c8f95122240a453f8c9f137a325429481bb1faa317455e8a6f14223d747948a4f2056293c5088a1b1b9a3f5464f8c5d157a19646158af106be2d94579800b0c46247c7298e571a6a2f4c5708d3d205a406464e84d5205e254c4d4901aa05f2e8c50d8dcd1a123f5464f8c2b15e2317455e886b1f2a3d4c6e58e731676013c75c8e71174a0fbc6b8502d9caa302c6e68fd5193e30ac578835f18ba2af432c900f18c240b44a989a910723562816cfd5084e286c53f8c9f18ba2af44358c2b15e20d7c7ca8f531b9639cc8168329034e340c773502d96a62e6c80a502b9566402c5e2837f1fde3ac45a68b55203a2bca814cc1f1ea6254c4d488391ab1409e6088af2a04b3f5464f8c2b15e20d7c6218c5d157a21ac53789bd18c6296c52a8d231566402c6658bc517822dec6ce8ba30fda27e41cf8c3ca04720e47a950219faa327c62e8abd119e269c7ad8e9ca03f373462185910f8230f45f98c60a03b2f74755501b8e0a354280cca1114fe295c52c8a5505ae2e6438886ad202f0dfc69250159b9a310c09582d7187a3274261825f1ae1404e7ea8c9f18ba2af44678f5b1d3540467398dcaa01716e44ec89032015403e52d8a55167e2ddc6ce4f5d94363f545d48c9f18ba2af44678a6f137a318c5df8f951eba269c7ad8e731d36372c0798f5317823bf46654d0d9faa327c62e8abd0cb239dc6e58f5315b2254c41c8f4a9fab327c62e8a6f137a3d3c8028fd4a01b4034631500b965e37ea7cfca9b01f9401e6758dd895ab2dec62d4fd5993e317455e8fd515aa3efc6158af106be30c48038f9f03963d3a803cc611b9a06ec2948c9519e92b567cf8f4f0e5629fc7ea8c9f18ba2af44678a6f137a318c5368a691f7e2b5452882950e2e2acc63390071a6e002c6758c0b1cb62afc8058b529f3b283c3958bd71f3a36da56acc9f18ba2af47ea8fbf1e9e19646158af106be2b540e58f4e95ab31846e681bb0a523d5c78b8e859ea6085c7f94c67934e3ea27cfcf4f0e563f5464f8c311f3e37340dd8529192a33d44de8c9f1e9e3f543958f9f1b9a06ec294895912ea317455e88cf14de318c6188c2515ca319c5288e8515aa2fc466d8bc5134e27842b18bc11bce10745828b111b2a3b3c21b8c07186e3432633cf4f0e563f544b28963193e317455e865912b23e7c6e681bb0a523d5c7a98ff3033e379c57f81db1352139c6d34f9f98ba2af47df895918562bc41af8a5b14aa3e7c6338c60a01b09b41018f7ea00b4014631500b8e8a33ca804cd231565401e7a78c9f18562bc41af8ae519b606ec6e681cb18c1319e6c78c6718693f5e7eb8c06a007363c62d87fc9ff31ff453e8b7318b53efe4ac8fbe9fe73d4c4d48f8c9ec32f1453e8f609f1b3e347a94fd59e9e26f464f8bb914de31745648fd51fe63c2c6168ff91fd23ca48018c50a00b20944418f7ea0072ed464f8c5d157a233c53789bd18c6269c7d48e9b156603cc1368bc0945b2ba456e4ff9993e26f45648f0b185a325429481bb1b9a30ac578835f1886317455e80c714de318c52886b7141e29fc7fc89bd193e2ee45648f0b18a21adc5288c5d157a233c0968a6f18c630ac5028a03134e3ea45598f1d0a16374c5f88dd9083a0a546ca4ff99e522b545d18e8517e22f144f08bc10eba3a340058ceb1ca6302c55f8db317ae2d4c44984bb175617cc64e8ff918c13a1653f8a0f0d6e294464f8c2b14de28145018a5914aa374c6ea8ceb1ca6302c72b8db317d2370474286ad15352b5653f8a0f0d6e294453789bd193e31746318ad50d6e294464f8c2b140a280c6e98a2d19d6302c72b84371b6637048008d9495ab2fc45e289e1178210743ae8d9515aa3a3278eca7f14a2302c5a98bab034e3c72800c1af1d093ffe6798b529ffb3fbc1124ffb988a34027f8ca51141a2db436b8a7f1fc23fc45eb4ff9987a06c44308d629fef2a9c6ca4ff5857a2b7a7f9cfd5141a2db47a78a5914aa294435b86d714fe) (q (ReplayFast.packedGroup 6 0x2acc33c8bc4a03f343481381bb1b9a34248148bb51faa327c62e8abd10d619646158af106be2b246188e771e163ba46e5901f1eea22ac7df8f8d1ea63ca45828d5d1ab631844d68ba7050240946278e7105723e2a686cd0d141a2db48148fd5193e29bc4de8c5d157a3b345288ab320162f145508a9f17ae08947208b511b4134366868c2d1e523d745dc8c509d9b19e43718d249a1b3f5473b8dcb1ea620e461889751a1a286c5648bcb18d63b347948cf4a0533f5464f8bb9205230445cd8839073e1354807898d205640a45dc8dcb18a239da815cf5318a2283c5278c2b15e20d7c7748d37001633ac55f8db3057a224c653498da0522ee46288fd5205230445cd8c9f131a283c8158f5b14a2403c53f84bd073e1d3462e8abd10d630ac578835f14de26f46318ac91e163dd47df8fc7162a35b479a8ba3178a40cc6308fe718ed26368078fd5182220e47ca89111ea6409c6e58c1f1eae06ec7cdce771f3624f2807cc9f1faa29fc62e8abd137a29bc508900f149e26345d78af316962d345b28ab320162f141bf8eaa931b40a47ea8c1110722ee47a98dcb18a239da807d029177231447ea902918222e6c64f8a111072403c6e58f5320563d6c5288a1b073e30ac578835f188626f45648bcb186231ac67a8c95131a14a45d181bb187a0af456f502b98623ca467a500fa0522ee46288e76982340a45dc8c5114de26f464f8c5d20523044559900f186240ac0dd8529192a33d2608cc1119ca2934807902917722d94579862317a6314464f8c5d157a30ac578835f159230c47858fbf1a4631846e681bb0a52325467a4ce5a0522ee4628900f20523f5453789bd193e31746318abd159230c47858cf51e523d6c642500f982240a48074baf8016394c5268a1b141e2ebc672500f9772314450d8ac9179631ac618900f037614a464a8cf4982340a464f8c5d157a19646158af106be26f45dc8ac9186229bc67a8c51192a39dc2948dcb037637346088c9f137a30c48148cf5192a14a40dd8dcd1772314473b8dcb1ea629fc7ea8c2b15e20d7c62e8abd15922f2c5378975143628446358ecd127a293c8168c9f186240a467a8c951772314473b8dcb1ea62b245e58a1b18d63b3449e8a4f142214a40dd8dcd14fe3f546158af106be310c62e8abd10d62d94579800b0c46394c6058e571a6a2f4c79f8d3d204240648188c9d18c2097c80a8d7116a633fc61f502d9566402c8168bc5174a109c7f7903498233c2c80f902b1f7e3e3449e8ab318c2268469b8c111a4540d6758901b96f63182766cfd5193e317455e89af1d992c3e2c68f46a057327c62e8a6f137a2af47ea900b178a37346158af106be310c4358c6315923c2c4558fbf205631842c88bf31879321643588ab1f8e356a80fcfd51eb6327c62e8abd1592372c5fc8f5311563e12813cfd515ca2b242948cdb192a3d6c616902711563c2a813cc9f18ba2af45728ac90a52336c64a8f57185a3d4c7c28f0a98b716347594ca7993a31da7fecbdd1a6d3fb65708ee6a063284452d8a5510fa3fbc2088c3499ff130c67f49fb9206210455c502b93f235745e08903199540a67ea8ba9193e317455e812d18562bc41af8a6f137a30c48149013205625d47ba8fbf160a2c444fd8b9b073e40c464f8c2b1ffa3fb2818cab320162f1453e9031141e40cc6308dcd18ee06ec6538529192a316c8135031993e30ac578835f1886317455e812d15ca30c466d8f29206206ec5d58c3d0996407a4fdd02b1faa327c62e8abd1eea2c4458a88ab202640a4528830d10d630ac578835f14de26f463189fb20563f5464f8c5d157a3dd45888b051f7e25d4809902914a22ea46158a0514063fb45b28af3190a002c3118c8119d6394c6058e5d1c062d5470349fb9566402c6658bc517822dbc53e884113f2356c5d185910daa27ec6bd8bab161e328c8188af31692283c7204b0f94a20f141488b0f16a6406c63b503396f62f0c2c68e531d5d40c664f8c2b15e20d7c6218ae519b606ec8138c3ca037144c64e502f94fa405e5b98ebc9fdb327c62e8abd025a30ac578835f15ca30c466d8f29037637346308b771a462dac08b841101fa30dc7318d7f1aea1d1462dcbab203f313c4d28b96a057404c64f8fd520522ea46158af106be310c62e8abd025a26f45dc8a6f159240ac7858c2d192a3ca429481bb203e0e7c61e8ca718663ff46788ab2a03f327c4de8ac920563c2c6168c950a5206ec6e690131e523f548148a5118562bc41af8a6f18ba318c55e901f193e404c564902b1e1630b47948fd5205229445d48c2b140a280c5b28af3190a002c3118c8119d6394c6058e5d1c062d54703501f9566402c6658bc5178229f480f8ba5084e31845bd8c5b1d6203f46518fed1e8d3ff65288a0514062d945798c850016188c6408ceb1ca6302c72e8e0316aa381a80fcfd5193e2b247858c2d192a14a40dd8c5d157a21ac6158af106be407c4fc4b5594a229b453f8a0f0b9e2f5c6e08db311263a867438d231d4140ae64f8fd5175e40a45288a6f137a317455e8a0d20562d545cd8ffd141a286c5288b6515e6002c72990169ffb2acc8058bc506fe3ff45eb4b55a05640a45068c9f1faa294462e8abd137a29bc5aa902b2052283450d8baf14a22d94579800b1ca633925aacab320162f1453e902d174a2d547f78eb10c46) (ReplayFast.packedGroup 6 0x4b47b28ac91e8e3c2a7acd0291402269c7b28e39144e306432c8f5312a635627b1c9671f493d1e5078a2720523f9454f8f47158234246e681bb0a5232527a3c9e513d23d844f489e5136626dc35b8a511772289c8148bf1177a2f0420e8f9d09763d344308d3b17460ff46ca8ee11e3a142a7b0c883104a3daa6c1ca5714aa360a7c0cae71f013ea68148a01134e289c467812d1eca2b245378c2d1e1625647df8f4d1f52289c8148fbf1e9a296c52a8a0f09763d540528c81039630d27d4cc2118ba318c7d48ab31ec2158c6f38b05022e348c7e38b6b1e8d3d8662e8a6f119e318c7d48ab31862332c5e089fd1a5e313c58c8b111bce2e9408b8f609e8f35fc61b841098333e544888c1f1eae259c60c5001959239dc7858dcb1fe538e65378f491852322c7b290291dd22ee46168fb9184238e46284f8d9ea626bc7c64e33a0522b046848dcd037614a464a4f939eca2ee46288ee89c733d9481485c506be310c76e88cf0cb228047ca8ac9134e1cac71c8a7f205228044d38f6517723ba446786591f2a24445028a0314aa25847c987cb183e3d4c7498a0f164630cc3a28abf0c52249c5f28d191c6538e67398dcb17f225647f98ce317b22ed43aa88831d363a740798b2717823362671ca5d1582338a5ecca0f14a229fc3958f551f3a089434e8bd91c7230ec6d990011b813d967b28f47205228047b189bd205225d47db88391ea628843a68bb514363d246148ac9179629bc64584bd1eb240a425e8a6f1e9230a4645874d176a3b3480789a71f353d6623a8ed51eb230b47668d2118d633648078f4d1ee21f0459984351c8a392c70e859f1e2637e27b1c9bd1eca3d1c5da8a1b144240a45008f4918522b245e58a6f19163d8c7f189ed20523d1c7b28f63141a2ed4510886b15b226847fa85cf1a4235747a68ba30986368256cc86b119e40a45008f471eca3d8c5378f491852322c5da8e9d1d362c4c5938fe31fea356c4ff8ed71dc127b623a8ed51eb233646168b271fea34846358f4d0f822ccc6ae8fc10b3e3a7474f8999080a2cb44f64da19fce2a7a76bc9d91e693f8e7668f46957329bc62e8ecd15653d8e7b18f659e8e40a47b28a009f37233c74e8e9b16262c9c0798dfb1dc13d965da8a1b144240a45648bcb14de26f47b28f9b1fb6067c25e8c2118ba3ee455e8c63185a3b3469088cf18d62acc7a68b2716663a7c6fd840515713e6e4de8f9b18ba3f6c6104f65937a2ed481489751f6e286c5108ac9179629bc7b28f531fb6308462e8fb9157a318c6168ecd1a42233c6358ab31e9a3ea45938b3313323a7c2028fe317813d964a98fdb1eca30827a3c9bd1e8d2f8659d80c7142228848148a5914aa1b5c1558eb91d4e2f843278e5317461c5c0e582cd1b6e2fa454f8f4d1a4a21843f18c751ac23be40f8880f1dae2eea6c1c7171b053d1e51090291e8e31746d08c211ec62b641cf84d5153e3d7463a4ad99e9230a47a38da118ba30847b18a6f191640a450085cf14a229fc50d8a2120523d246148ac9179630c459d8fdf174a0dfc43e8f4d15b211d476a8f59156e2ef461689d9166e31ac70e8435190a33d2807cbb914362b245e58c3119ea3144608cfb518d53d762e78a5114fe284459d82bd1fbe2b741bf81971a4a30ec5a8c6ad1b81348659f887d1fbd3fd65109029174a109c7ef8b3f1e992b66510902916763f7c43e8f4d0b9e29444ba85c506be310c4358ad9119e40a42e78a5114fe30c47da8c8519e92b6656c8c2d192a14a40dd8dcd1a122b047778ba31fe93f7e5088fdf17ad32165088b6d190a30c27b1d02912ea3edc5008f531072254c5378f491852322c50d8ac917963d8c4d786591ab13d8e76a8f59156e30b46358f631a41368659d8fe0953f17141af8c4315ca30f47758f1e9f1727646e74d8791b6361a7a3d02914023d1c7cdca1b15922f2c5378ae720523e046168c6b157a25d47db8d4f1ea53b7e63182e3098e3b7a7a3cabd119e29bc57390291f0230c452885cf14fe33d45068a1b15922f2c6168c6b16da321461849fd93562c8c6974fc798621d1462789ab16463052642c9a70f963a4c5918c4f20272d043a28bf715b93f5636b8a1117c1409e631814d00fe3dfa814cc9f18ba29bc4de9029204e3f547a48c2919162af40a6901f1f85409663185930a7a3dfa80fd00b178934360a6807f1a49409e8138d0d1faa2ee4564901f17361d341cf9025202612f46428a0f20522ed47ea8c9f18ba2af4186886b119e30ac578835f14de26f46318a5714aa3dd47df8fc7162a2c145888d6d1bf63a7c5d18ccb178a2f04550867913fa2f5c5598d7b014a2eac6368c811afa3d1c78a4c8598a23c2a812cfd5203e0e7c3a68b9b204e343464f8c2b15e20d7c6218c5d157a2b945648cdb1e5206ec6168dcd187a3c2c7ba8fbf160a31843f69025057a1f5c6328cd4a03f327c4de8ac91a1a317455e8a6f18c63f548148bb5203e32147858bb92026314280fcd0d20522ed47ea8c9f18ba2af44358c2b15e20d7c5728ac919b63ca40dd8c2d1b9a3c2c7748d091eea22ac7df8b051aba356c6308ba3174e0a048128e7106760ae462a8aeca04f343481381bb1faa3e54488901f10723d4c6e58c1f1f363d5a80fcd0d20522ed47ea8c9f18ba2af44678a6f137a318c7ca8911203e30b47948c85183e3d4c4d78fa91dfa))) (q (q (ReplayFast.packedGroup 6 0x34d447a8ac515b23d340e58c3501fa2f4c3278d8f1b2e207420e8ad5196534d650d8f8f185a30c48008cf49e6b40a45138a1b18323d4c4a986591e6a3b3469a8d589e6b286c32c8c31185a400467a4d35977226a46284fd399822d4a5bfc9711f4d40665cd90291eee3d4c7b285c506be310c7ca8ac91796406432c90291eee3d4c5bf8ee920523ddc7a9895317723f4c62850199ce631ac6168fb918422b9476e8bf912a2338c10b8a9f16c61c5c64d4b7f92a640a432c8fd3201d35367b28a4f0cb240a46a68d3716fe10540058c751ca634d480c501da03a34da7e4ca6f1e9230a46458ae51dd230b47c78ae517723ba432c8c5120523ddc7a98f9515923fcc5fc8e7312a63d2a572cf65149e3d5650886d71fde08947aa4f779f2a372c7bb8fb6a02331940054ff39f2a25848088ff29f0f2af47c38bc4958b40a45d284bb1c362c047a64de985222d4a7c9ca5d14be36da7b2c9bd1eca40a45008f4918522b246188a6f19163e4c6f4886b119e19647c98a6f1e9230a46458f65205228047ca8ac512ce25847ba88ab17722c545888ae51f923e9c74e8e9f1dd239cc4cc89a11356372c79a8c331f1a3f2c5b3874513fe3ecc6ad839f153d2b965728cf5186137a623a8ed51f1e2adc6168f0b1dd222ac5138de917360e7c54f8cf512b229bc7a48c29191640a452d8a55134e346c15184351c9639a470d8b15160a2c048118f4d177a2dec3f68f9117aa36726f4c8ab14de3d246148c8b1f1e2adc76a8475186237a451388ab12b240a452d8a55086a39147258e1b0b3e2c545828b011ab635747a68ba705022e8c5dd82b920462bb45de859716f62f4c6ce4de999ea346e4ac89a71d3a3a6c5898b1101e6346c6f48cad204727647004f8da0463e32562cae51eca2b247858bb918a12b964678f9314de3d246148c8b1eca40a45008c31184a269c57289671eea3efc5628b0516223a746978ecf1f92131c7708c2d1dd2289c5b58ac11e9a342469181171b9a10440dd8c370a52364c39d8c0695cb40a412388cf1f2629bc7a48c2919163d942e28f9512222b945648a5714b23c2c60f8c2d1eda289c78e8b9b10721d3426a8f5318ea2944449891b141e36cc7d38629124e33ac4db8eeb17be2f946e68b991b6a2f5c6848aab05163764738858d1e9a20f469d4f1da0522b247b28f0b185a29bc7a48c2919163e4c4678f6d1772289c7ca8911183e28044d3886b025a196452b8a55165a3d4c5288f1d1f2a24447b28c1f0cb240a450089a7165a173c7a94f1d94fe3e9c4da89b31dde356c5d18753176a3b8c78e87d7196a310454f4cb58986348c7a64d1d957e34745a94fe398a62d145654b2d92a635624b7c96f1f4d3db65648f651e1630b45fc9029140217141af8c431f2a3b747398f6d1ee13e4e5378f491852322c7c98f8f186233d45378f491852322c7c98abd18ba30844f68f651f1e30b47748a2715923c2c4ac8ed508ea2cb48148fe314a2067c48d8bf119662ef420e8f9d09763d345808b371a3601a424e8cb49fc740a45008f93157a31746108ac91eca29bc7a48c2919163e3c6168f0b1dd23f8c4d389ed144e39dc6e58b2d17363d4c74280f7153e31d40838deb0e2e36542858c651f2220040948d0f0e463e6a6f5cc3116322c8c6f58c4e9f273e4c4678b2d14de3d246148c8b205228044d38fa9185a3ee46108d4f12ce25647d38f17033e338c6f38bd9162230e278bca6f1e9230a464590291a9e3efc4b08a010cb217141af8f951ce6372c7a98e851e2d3ea68148a01134e233c0968659165a2e6c7b28ac914de3b6c73b8f0b1dd2372c7df8a271d9a3d345608fa91ea63a1407b8a9f18ea33846108c5d18c62bdc6338f911566323414d4f939ec63e4a61ccbb51d393c5e78b8c391f41353e61690291402269c123812d1eca3e544888ac917f2307c6a78f531e8e30b48148a01119e3d942e2835f18863e5476e8e731ee22ed45ec8a5d1c65353e61690291402269c46786591656254c10b8a9f1a9e289c5dc84bd1eb23a4c64a8529037637346848ac112de25c46d384e709ba37c26a7cf9512223d9460f8ac917f240a45008d4f1ce537c60ed8b071be13d6658c8b23186637ae5258d86991b2f4c6914ce1944e40a47df8f4d025a0d4c0838ce1174a3e145da8d95191a3e4277dc56312b22c4c5888efb1bd538e625d8ddc9d9b289c7664ddd8556289c5378a5b14b2295461a8ce10fae320420e8e5317d23772596ca6f1e9230a46458f65205228045648c31165a38e47ac8f62965b2af47c78c5d185a30847858ee919ea29bc7a48c29191627b451389591f1e30b473b8dcb1daa11d48148fe31f1a294435b8a7f17e232cc5de841d0ac627647ce84bb1e9a2c0459b8deb1a362cb4034849d003e32d466c8861153e10a41948d9517c72f8c5a94ad98d462c0470d49ed910620946594fe3934e289c5378f491852322c7c78475186217ec32488f51c8a29fc3958f9b164e2c8c66c8c4f0eaa292c4ac902918622c645888b271646386c66c8c4f0ac61a8c14a81a7177a3d345bd8f249f37289c4ac8f4918523b5423a8a6f191640a474e8d2f191e32b420e8563003e386c66c8b01052a3d3425d8ce09ec72ee451390291ec63144766cedb1f493d8e67a8c309eb338e45138a6f1e9230a464590291eb23ea47dc8c211ec640a450089a7048e) (ReplayFast.packedGroup 6 0x2fb456e814d00fe401a6f6ca351bda35345078a351592306450d8c2d1e16289c8148edb15822b2c7b28a4d18623dd47df8b0516c640246278e8d1592306450d8c2d1e1628d47ba8c3119ea2c4409689a509c62e5a6f6c4751a9a283c5648c19143630b47858959115625944b18acb144e3d945268a6f1e9230a4645902918622d8c80c8cf50016188c6758bd31b662afc4498745057a3bfc6278a9f09aa26942718ded03b6203c0b88b4b1d463d340948e49167a386c58a8e649d1b3a3454f500994da402251ad029146a3ee46108f6511ca30646a68a4d17e229fc5658a2714de29b45348d370016188c6518ceb1816396c7078437157e2d4c20e87451562365251acd4d205228d454f8ecb205228d454f8c19144e30b476d8ac11592286c7858acb1eca35345268fbf141e3a32765cabd18ba30845078fe49cbf397c4c88eca9d1b0af457b8bd0946b2b2460c8a1b185a3c2c5658a271eca35345268a6f1e9230a4645902912b228d455e8c5d1842239453f8bf119661d7420e8e8d1f3a3e340058ca309762b1477f8c0b086e3d341688b531b2a21845d58ba30362358a51acc19144e40a45648a1b185a3c2c7df8f4d15963d946a68a4d186229b45b18b3d146a33d450789a52012313a51acc19144e40a45648a1b185a3c2c7df8f4d167a256476d8d4d146a308467181cb1bb940263a28bcf1c5e2b7251acd4d141e3d945b18ac91832286c6168f0b149a30c45378c5d14fe409c51a8af3189e188c5e990089697256443084c315b20b446ab4ca98e8a3a0a565c5cf1a9928d67b28b63183235345268a5316821d145fb8db1146228d45658cbd1951402660c8a27205229bc55e812d1f7e2b948048f4c983340a460c8b4b1dd230b47dc8bd918420e7c54f8a6f1e9230a43a68c8b1f1e17141af8c431dba2b247ca8b9b1eca35345028a0316c60af465c8ceb157d32e63ac800b1972374c6a682bd1eca2d8c5378f491852322c7c7886b149a40a42e2835f1a6e2ed47e1900b192a3f2c2948f1303762e8c3e08dcd19aa31847be83c49ba739cc6e98bf9184e3efc5f04f7d986e32e25eccb4b17b235325a5cd4d1eca29346868baf1a6d3e9651089711f492fb65268d37057a2fb260cca6f1e9230a46458c191f1e30b47748f6516c635345378f491852322c5d79018983330645a58d4d140a280c52a8a0f14fe3df400586231ca634647034f7d9a9a283c60c8b4b1efa21ac7b28a4d14de3d246148c8b20523e545648da11a9a283c60c902916963ba461685c506be310c76e8f7d10d63d946a68a4d14de3d246148c8b205234dc5da8fc320163f2c2c48d351ae62a7c5d18fe69b4339cc5fc88ab1a6e2ed47e18d5d174616446d04c198b9e35325f0cc611b993f7e52c8a5506fe2a143884b4b9a9a28347b28a4d14a634345d78a7f0b9e3a345798b49169639047ef829106fe37045568d249efb35348148f7d1dd230b47dc8c2117b340a42e2835f18863b747748c2d1eca23945ec8a5d158234246e681bb0a5232527becd4d20523df46168fb918423d947ee8be09efb25d48148ac9179631ac7be8d091b9a06ec29490291f6a04b47b28d4d149a30c46128d0d201e2ebc5798b6116b2313c64b8c069eef0274334811b1abd2b96594868f1d3135368148fb71a9a2b9441c8f529f6f372c7db8f771cee259c7d38c2c95cb40a45728a27143630647a98d4d14de3d246148c8b1eca2b244a990010cb223d472384751f1e30b478588ab15b2386c7a68b15160a2d8c732841119464062800d02915ca40047668a2714362ee4628902918323d4c4d48b2ca0032b9450d8c31185a400467a4e659a462c3c66c8bbd1206408a80cca4f15e6335c0a68cb29bdb2bfc24b8afb1bd93fce80f8ab295cb40a47bb8d4d14de3d246148c8b15922f2c57290291eee3d4c4a98a6f1e9230a46458ff320523ddc80c8f529fe73ba47f98bb918a12b9623a8f8f185a3ba46358f5312a63d948148c31149e29fc6868ae50c92390c7328a9f02563f4c62789ad1f5e2d4c1488ca31a6d40468088d7c9fa7293c5b084cb1fa62bca732ce470122016473288f51c2617ec714896b142228844a9902916763cd45d2837f10fa2ef47a689d910c2130c22e8d611ae2042c4dc4f359eca3ae43118d3695cb40a47a5900e9dff17141af8efe96a304ac2658b52a033254c32c9029201e26a46ac4ff3a0523ddc7a98f9515923ba46168f8f0cb23fcc7a58f069f5f30c45d584cb0652313c7d78cd89a6b16444208d729a9b40a46a68d35144e286c60c8f53203240a469a8a27143630647a98d4d1eca23945a85019984231747b28a6f204e2d4269acd351842317455e8d4d1eca29bc81390189a6b29bc7a48c2919163d9469a8f8f185a3ba47ee8ae49a6b35347b288e5203135366a68a6f1e9230a46458f651a6a3cd46a64d35957a31746108d350712118c6594d4da0523ddc7a98f6515922f2c5378d4d1eca23947e44d4d984231747dc8c2d1dd231ac8138c5d157a30ac6a64b519736286c5138f6520522b24537821701ee2a7c63a8b51020e289c7b28a4f1f1a2b525a8cc2118ba3ee455e8c2d149e29fc7858fbf1e9a34dc5f9800b0c46302c5a88e0e9f1b29fc537800b0c46328c60584371b8236dc35683f11c1d2b5669b8f649a6b40a45138a1b18323d4c5648f8f185a3c2c4a88a5b14aa)) (q (ReplayFast.packedGroup 6 0x39d263acc7d18ba14e257aca6713762bd262fc9bd1e9e30847dc8c2d18be3e547748c5d14de291c5b09027175e2bca62fcbbf18be3c7c6158fb7148e2d045298b9b0362085c63a8f531126283c53f8bf71b65317e5238b6117362b2a614cd0b1852351462f8caa9dd7289c6668a211e05311e4888ccd97723332685cd0b1a1237346238eeb17f524e649c8935127639fa7b6cbc717fe32e2722ce7b1d652f56661849e99bf25944b58cdf1db13e465fa8c4919b53ece4ac8aff1e8928c65188d1695ab10747f04ff9976a3ae47fc8d8e9e0f09940fe8f069f1327647c44eb988ea2eb466c8a8f1d712ba615e8a0d1676030438b8add15d235fa7e4ccd916662ef45d683bd204535c659b90229e6b06c44078d669e572c747954e2991be38226d5c9db1b553ebe3718cb2965b2c9c6978e9d003e32b2800cb1f0efe3a5a5a5c9af12ae2bfc1c18b4a9b4f26bc1fa8da696972d2c6ef4eed963a3bb27f3c927157d39e65fa8e789ae70ef478c4da196f2330a68cc83908b235625f0c72b16a5309e5b78a8517ed3df63048d7499ab274c6aa4ecb94a634dc0058ca31cbe10dc1a58db69a8b35146848dcd178e2ffc49b8ecb1e0134364d38d0c9433324c5938e9d1a5e28626e9c9a516461f2c7494cb99e0224da76ecf01126d37e66fc85b920452f667208dc89bbb0b8c2638cac996f37346308c43196e30f2671c8391aa130765fa8c1c958b255c0078b031c313d964d480f71ec93fb638b8fec9f1b26a43e583f51d253f4659189a90f960fd47498cc71fa13b2e6438ef29ccb321c7794b4b8cb225646f387871ab130064a982171801366e5b18cd6931314cc56e4da79b4e26247494ef793c63bda50cc01f1ed5368e1fa8f4a9c63249c5e986291c62368c50c8d9a9d1b186c62e499f8eca40246ac899f12a23c1a5f1c75517c636e2660ccc11b81402636d86711e0d341e58f8d06a00f05c42718ea29ec327a44f28f6096ab0fc480b4fd596763f52660ccc11d1d341e4268d06a0270fd41c18f1a97db26a45cd847117d93b3e24384e31d453bb61988eed1d9d3fb650886d716763fb47544d458b8a0d7c6218a35158228a451589371e02351462485289e033c0449d8bfc946b3b4c6168c95189214a26a2cbcb1a8a259c4b08c95158230b45138c6a955f269474c4ae5934a2b926a2cd45158225b464a8c2d1db135165108c2f1e153e1e6af8f2d144a288c7c34d5f943e28747c3cf01126d3b6676c8bca9fa326a44a78fd09f572af462e4ffd825a3a626eaca0f05562b725d6cbbd003e33627c9c43d15b937b6541857f1a85403e581900e96a329fc5a84ef397963bcc73a4fb58606377a7aacb3d039635fa807c3031c31349653f82d716a53ae60b28c8e9a1b2c747674f3387e23ac27f0cd95051a365a7a4c1651781407673a8ad69ddb18e474a4f019e022ff267ecc8719fa344c5e58bf5184a39d2689cf011a252fee5fd8eec9fbb2cec50886d71fba407279fcc9f18ba26f45378a5714aa231c60c8d7c9f2b35347ca8ac917963cfc7db8f531e923cfc7db8fe11ea53d267a48d4d07ea1b6c5008c2118ba3e5c55e8d090cb237340dd8529192a30b47748b3b16c63cca7a4ce7318d630b47dc8c2105a611643388a0117f22d8c59d8a11185a29bc7a48c29137a322c7c7865912a629fc5278d0d15e6002c3118c0b1d7214cc1bf8dc11a4a1ab48078eff13521c146a54ef9801e3be2799ca111a9a0fd45008953186229fc5278d0d15e6002c3118c0b1d7214cc1bf8dc11a4a1ab467a8eff135203dc6004fe19a9a3e545648a0514061cac7f0872b1a9a3d246148a6f12c20fd45dc8f33140230b452789bd19163e3c32c8f551f6a37b454f4fe19ce63f845fc8383140223945278d370c46328c21b8f931c0d3d564d48c509e7f35347ca8ac91796327c4de8c2b18ba2bc45dc835f1e7e3d545d68f3e9eab3d3c22c86db0ce239cc6358bf9185a325479485290376373459d8a111a9a0b4c4a98abd0cb229bc53f9027149e34dc005862318163ae4299837f1b8234943568c51193a26a43828d4a975b35347ca8ac917962eb453789bd193e31748028c2b140a280c5278f551ffa37525d6cbad0e5635344b083f51f563cca5d6ce7318d630b4794838317f23f8659d8fe09eab293c7aa4f3f9a9a3e544888f531b9639dc7398c2d12d225844b589871306307c59d8f3f1ea6372c7ca89111ce6258460f8b3b1fc13cfe7a782651e522d8c64f89bd1ea6372c73b8c2d192a14a40dd8dcd142230ac578835f1886317455e82470d7a35347ca891114de28148138a7f149e2bcc005862318163ae479f853306fe21f45a98dc11a4a2f146308bad0d5a27648058b37193a3e1c55984d51abe35143bb83290d56329461e8b03101e2aba7dacfb91a9a281450186db07ea3ed46108a0111ca1c5c5b18d3719362f7452e8dd49bdb254c10b8c0097db32747b2c7051a95306655e812d17560ca474c8b2915652b2e26588db18e540a643084c31ac53ade4eb8eb69a9b26f46a68a0f14de40a45658c19144e3d945268bed18322ee48148ded1d9a3d946a68acb18a228d47b28d4d1596283c53f8a4d14a6404a51acc33134a3d246148a6f14fe322c7c7812d146a2ea450d8a4d14da29a45ca8ae51f8634dc005862319d6394c6058e5b1cba2f4c7018b5316aa33ca5f6ca9f057a) (ReplayFast.packedGroup 6 0x33bc2c888e5184125e66148a6f137a3c746458bb512f230a459484e314de26f46458c9f1db630c40968ae51d4a289c5978fcb19e925e603f8c8e944305346594a27861a27446bd4f1d98523f0c6454ef7a04e053403f8ef69f3729bc4de8f9b204e31727cdcbb91852342c6168a6f137a322c7c7830d025a30cc5da8a69193e2a7c27188e51f862bac59485911d4a27446774c1197722b245e58c31189e30cc7668c111dd130ae5dc8c2b1f363c745138a211dd2327c7ca897917b61d1415e8f1f18653c765dc8f9b144e28847748f951e3a30cc3a28bda9e3b3c746158f9b193e24ec0968a5d044a3a646518b231532280278ecbb91f36289c5108ee9134a314254ccc29144e3e6c7ca8a4d153226f4645893b025a34dc7e18b291d3129765138f9b1f2a29745078bd69e3f138c78f4bdb9f36289c7ca8a5d141e2f5c5ed8abe9f373e6c2948c95185a3c74515893914522ff449b4eeb8afe330a7cdcf9b14ea3baa7a0cb7d1e8130d663f8c349d6f149419e8d6694eb33346a28c2b0a7229d46508a2b1452289c5108eb7201224e45fe89369d6f30ac6a2853914ea328475b893b0cb2254c41c8d58952f29fc6dd4eb797723adc4d48c5094eb29d46158d45152e3c244d089eb14fe1cac5a98a930fc93c2653a8a4b152e3c2454987e514322d445174be194fe2f8250cc217127619644a98d58952728ac5148e50952f30a47848eb7185a2a644de8c8b1276233c54b8a9311ca1d5450c8f289e13333475b8c2d14ea28ac5148a27144224dc7028f010c463c247948a4711ca3f6275bca2b14523c7449c8bfd126d29d65dc8a75186628ac78e893914522ff449b4c9b96c6326a50cc9af143129d66148a99137a322c54b8a9314ea3adc6668a29145624dc7808f1d185a32542948c2b1c0a193c7cd8eeb135a351449d812d0cb214e452f8a5d144e28844cf8bb9145228ac49b8f011e3a30b45b58d451f363bac7428ded1ede2bbc49d812d192e31424cfca2f09c6267c74c8ca116463ca42f68d9694eb324c5dc8f9b14ea26b44d28d1318a23c725eacbd51ae929c65ba8a7b1e4937b66668f1d185a26b4615893b119e14e45138a21176a0b2c3aa8f2919423c1c74e4e85945228ac49b8f011e3a30b458f8b2315de3ca45148a2b126e3c0478e8c2d192a14a46248c4306be381424f8dd115323a146f64f6f945628a4702849f1ba22a647b78a7116ea3df27b7c6f50aaa33a26f6c2cb1aea33a45ba86f514e13ade6148a99137a322c54b8a931d6e324c6f68ccd1f36351449d8659185614e45138a211ede30b464a85291f760a542de8ca1145e3bac4d6899e9f7728ac514893917fa24da7b7ca2b14523c7449c8bfd126d37b65dc8c3314563c7449c8a2917fa24da775ceeb145628a45b8ced1126d3ade5dc8f9b1dd628ac51489371e023b4478e8c33135a29d6594893b025a30527cdcf9b185a28ac78e893914522ff449b49eb8a720ba44f54deb93a63a925ccc28f19dd3e6e6148c950a523e6c54c8c2b1a8a26f46458539152e2a4c5158a291ca202942e78a7f173237ac6508a750c7e3adc6494a759852351461585391bd6328450785cf145228ac72880a514fe2e6467d82b51c0a13bc4938a511f362a644de8c8b152e2a4c53a8a51137e2dc40a88adc94eb308c53a857f16a62ed44728ded10aa324a6f5cc29145228ac72880a50b9e29fc5cc8b91126e3c0470284ef14a232542948c491f362e8c54c89bd191624ec1868247152e2a4c6f58c29199a29fc64a85291892310c1af8ba3153226f46458a2714422ecc7428b53176a3f0c7948f071ede045c6344deb992637ac75b8c6916663eec58889c29d6f2e447cd8c2b1a8a14e4036813518463adc5174f6f999a24ec4358a971526289c51084271f123efc5de8bf917823c4c7394e8592f211f47914f9b8b9e30ac6a285391376308c7cd8e851ede23946148a9715262a646158d45137a322c52885391376308c5f18c9314c629845158a291bda30b478e893917fa24da6f6c93b061a32547948529164e31245178c6907fa2ccc4e14f6f94be29745158a291b722ce42854be394f6297c52e847d17c5298e6a28c2b0a7226ec6118a7b14c629745158a29141e15fc3888e3f04493a166148ccd1a8a30ac29c89bb184629ec5288a61153226f4645893b152e2a4c5158a29144e28846508e85176611f45ba8e05126e37442778f0116a63c747e18c2d192a3ca42948f07189231a42138f6f073e37b45174e85985235146158539194226ec6118f9b153226f4645893b152e2a4c649900b177a2f041478e849f532d9c7414e8597722944530893b061a28ac5148e05126e18cc7808f1d185a32542948c4918d21f0459989c319de2c645948bab067a30cc7428a2e9f3730a453d8a51153230ac6a289bd191614e454b8a9314be29745158a29176a381432784ef1b722d4c650847d192637ae49d8a97152621048058f6a9f772ccc3e08fba9d0b177c7414eb792762cc437f8eb694c326ec5304c4182fe3ada530cc2b1a8a14e461185cf14c13246147884119dd29865308a5d00da2a0c6488b98996b11f45b58d749733298c52e8a0f0e213c765e58a2714423dea49dcc2915322a5c5498cb3137a322a5fdcb650bda2bca637cb750c7e3d0461ac6311ae939367268c8118de30d2689cd271a2532ae5e58f91184a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2476d8ccd185a3d9c09684e31d313f6e6048ffd185a3ba47ed8d3319e634727feca9f14de26f464584e31ffa3e3a604cc211f5604b460a4d839b061c5c6048a3107892f5e7398bf8944f327c62e8fab137a3e6c5378a27200a3dfc7a78ab3141e2afc4938be517ae2a8480f4a2799fe289c7cd8c9f1f5604b468e8bab1f8d34765288a7f1a39289e64f8c5d19fe2e3c7cd8c33144e2f6c7a78d331fff29447cd8a6d14d2283c53f8abf1fca004c0cb8e4f18763ffa699ca5117020a545b58abf1fe233ac774850b1a6628dc7f04cff9f3630c467f8f9b159229bc7868f9b16913c36500893d137a327c62e8c951de6336c0dd8f0d1f9630c454d8cf49f972acc5288af106be310c53f8abf032e30ec5a983291f9630f267fcc4f16923ca2786cc9f18ba3eac4de8a6f200a3d3c7bf8ab320162f145078abf1542249c5f28f0c9eff318c37186791efd2a6e64f8fab025a33c25a4ca5314a229bc5078a7f157e2fdc0cb8b4917ba2bcc66b814d153528c661b8a309f3729447cd4e539f8e313a5edcc31189e30cc76d8f289f373e6c15e8af106be310c6188a6f17b6313c6198c11137a327c7d58c5d192a031c29481bb1b9a30f46848e5319fe327c7d580c70b220cf41cf8be899ff2acc5b58edb1e5234dc311891f05fe2f4c6228cff1a4631841cf88611df240a46b08ac117561144738804f19d235d43e78e349ca72bc41af8c43057a30c45ed8c4f137a304464f8c950a5206ec61e8c5d18663e6c5378e5317b630447a78c31137a3e6c5b582951fba327c62e8bab15713f766268af106be30c46278c11193e325429481bb1b9a3e6c6198f4f1fba318414a8d0918860af461e8fab018e35345648bcb10c23be456083330e722f0c6b28c6b02c239c415c84e915da3652729cab31e9e394c19e8c9f192a14a40dd8dcd1a123eac0638af106be2e8c0e582cd18c239c409c88611ac9394e19e8f4f193e31747d589bd1a9a2b245378e531faa3c2c5f8897f1e6a2f1271acb731c6940a61cf90289db7353476d8ac89e6b2cbc4ec801f1bf52bb662b8aec9fbb0a545b58b3d1a4610445e98c370c9e364c6ca8d8f146603847744fbd96d63ef46914ab994de318c7f98bc513c22f047fb8a7f16a53fde3f28c0b188a142c7fb8ce89fe72dcc53e8f249787260c4c08de297b73e6c15e8af106be310c5648bdb193e3eac0968ef31f9630f40dd8529192a2f0c7f98c131572336a7f9ccf518612f0e2948c951f5604b46188cf51e3f26942438ea2957334dc0058c0b17562ae27e5cc311f96138c64f8fab025a3f1c78f8e5319e92fa66b38d630e72125c5604e53941e2b2464f8fab018e2bc41af8a6f14b2295464a8f290a5234dc0dd800b0c460bfc5ee8dcd19d6394c5e987fd1b662fa464f8fab018e31744de8af106be29bc1cf902918c22f0c6918ff297d33d3c5f48fdd1c6a3ba4785841d11263ecc7f08c9d15822e8c79a4f1f98a23f2e64f8fab025a26947674ac19a423e7c0ed4c2b970e3a8a5edc2bd153e3e6c5c28b811a9a29bc5368a6917b630ac5378ae7158234246e681bb0a52325455e82bd1f962a7a5edcc5d137a322c5ed8f1f1f1e30b44bc8cd3171e34dc005862319d6394c6058e5b1cba2f4c7018e390842390c7674e399c722ea45078a7f175e2f5c6d98b531b823ba44498ea119e538e616089610e91334e54f84e314022c8c74c88010252343c7248e170e46389c53789bd19163e3c6168d4d15922f2c6698e3914de26f464589ef19663e3c6168ed51a9a2b2455b89f518423fc47748f0b083a25ec7ce84bb1e9a218478c4e399d2a26146358ed912fe07f46b88c211e9a072c71c4cd39daa11d453789bd19162ef46568c591d722adc5b98cd3184125e653789bd19163c7c7c7897898eb30ac63a4ccd999a3c1a781cccd1e052bae5758d0a98532a0c7914ab5985625b41328ab49e9b30ac7a64f3b9856171455a8f3b19412f266158bc89dab3b546144e73999a39ca619cbb918652a6e6158a9a9bb330ac6ec4ddb9856376a71acc2b1c69383e6158e0e988f311c60f4bbb98562eea703cc2b1c0d31f66158c7c989b2ee46264c5197723142645cc8b18513b366158ac095e330ac5784f1f97b6138c0968e991646280469b8f1f1f9630ac5dc8623140a280c5d78ecd1c0d3c7e0968ece97b730ac5dc8a05140626944d58a011a6e188c5d78e0712f23b366288ecc9f3f2b244b189691db13486564896512d63b6255cca7f16a525164ab8f449f9730c467a89a5025a3b3a7e3cb2313563a624bcccf518613e6e15e8f9b12f23eac62e812d144e3f1c6158ac91de63eac0968c5d15e20d7c6218a6f137a40147a78fcb1e52336c61681bb1b9a30f44a28c2b1f56031c578835f15721a3c1cf90291a4231824a2cf0b09c630ac4b28963018e04b4578835f14de3ecc1cf902903b631844a28ab30cf21b8c7cf8d229f8f28047cb8d091b9a06ec2948c951f8d251659485911d4a25146b34fcb964626ac60a4a2797722b246a68c3114de313c6198c11137a3ca48028f4f1db707f41328ed892f330a47cd8bb5057a35345648a6f137a327c6458c1114022a7c59189ab09c63a640968d0f1f1e1c8c6168e95130a3b640fe89ed18413e6e6148bb5057a29bc7cd897914de3a3477b8c5c92f326f464f8c8b18222a7c2718f1d12f227c4510830d051e) (q (ReplayFast.packedGroup 6 0x30b44d68dcd1db606ec50085291d322ca458f8c07137a152c5b18a6f156640942de8b45123e3a22683c9bd1f5604b462e8a6f1a0e2bbc2a58b450b7a30ac559502798ba29bc8134f99937a317453790051f3233fc6188f9b189e30cc76d8f2919fe3e545278d37194632627cdc9bd1f363e6438b8a6f18ba318c4d88fab025a33fc7ca88031282328c60c8717100625046518fc71e522d8c6674c19978227845e28c19134226ac7f54b4596ba2d127cdc9b118623e6c67a4c19900629bc52b8a5507e2363c2858c65183235f24a0ca6f086e36546c7841d07e2376a7ccc9b11ffa2bc41af8c43186230f40dd8529192a313c7cd8cf4936331747d58ffd19fe2bc41af8c43186229bc5d589b11f3226c45d58c5d1f563ff45648cff1de630c453789411b9a06ec2948c95185a313c76d8ac119b63be457b89411b9a06ec5648cff1de614a464a8c2d1db6336c5b18a271756360c7a7871720212bde7cb8f4d15ee26f40dc8ab31e3a3ef27cccc3d153e31dc0dd89bd0a5232546168c4f1b06289c56081b91e9e3be455982951f3125065df8cff14de342476689bd1282360c64a8de11e9e289c5f78c33127a06e478e4941977e342476689bd13622eac62e8fab19fe2bc41af8c3114de25045df8d091d9a26f45d58c5d19fe29bc52b8a551c6a2efc6848ecd137a2eac62e8cff14de295c52a8b63200e2d8c5d587172021401e7a78a27186606e455985bd149e2bcc0058c65025635f271ac93d1db630cc0dc8ab316d616f45f78f4f118e35f455c80b50e3a28fc61d8e631b7e33a46ba8aa51c69250664a8c2d189e289c56081b91e9e2acc77c87171f3137864de8c5d14de40126c1c9bd18ba33fc5378c2d144e40147a74f999f7a31825f7cf95143635345028bef08b207f47cc49b1975631747fe8cff15e20d7c6218c3114de26c45d58fab025a31746c18ffd159233fc7798af106be310c6188c251a9a29bc6f0894120022e6c8038de11b0625045cd8fab025a40045d58c5d1ffa2bc41af8c4314de295c52a8dcb1eae39dc4de81b90a5230b455981bb15de3dfc61e8b5f18a205c478885bd127a35f45278fcf0789401e7a982d301ee401c5d58c5d1d1a2b247ca8ef3186230945378a5714aa350462e8bbf15e20d7c5378d09193a3b344de81b91e9e2acc80684291e7e041c632850b1fc135066e681bb0a5232546038c2d1db6336c5ae8a4f1dee2bcc0058c651afa1c346a05007987a2a7c0dd89bd03723d3c2948ab3201a32546038b5f185a3b6c66d8295149e2ae24d8cc4f186630444de8c95144e3b6c7a78529127a06ec5b18fe9187a1c5c808ca5714aa293c463901115e5378667f8a0517de26944d68ed11b96314473b4d8399fe3e5450d8d4d140a2fbc4a9897d1f33311c76849419f5604b48008bab18ba3ff467f8f9515e20d7c6218a6f128230b44de8c9515de06e42948ab303762d7c7bf8c3d18a205c4788873b0b7a3ca45278f991a6d25067d5812d0cb233fc73b8a271db6372c7a98d4b19ba1f744a08e9716322ca45d58c5d1ffa30c453789bd1566360c5278f2919e9360e5378f7f15e20d7c653829119462bcc5008f4f052a1cac55c4f99923e2b846228f991b25329e53f8b531a4a04ac6534ffd9a9a33fc7ca8a1b15923ff46168f0b12f6360c6088fb71ea626b410b895309c637846c18c1119fe3edc7a98f9514362b247fe8c2d1e16138c4d88d21135a085c4a9898f200e20040948d0f1c9201641ac8d4b19ba250c7618d5504ce3442803cc31200e33d26f0cac1092e378470c8e4305a233547514ffd9b06304467f8fb71ea626b410b8953172a3e5453789bd1ffa2dfc4b78c8b16223e3c27189450cb204b475181db1282352a6c1cd83193e3eac096865919fe3e5450d8d4d18622b246168c4f1cee3c2c2718dcb12fa2b547a98217135a352c4a08ea29b07327c7d5865919fe3e5450d8d4d18622b245f58d8309c630cc6048c4c9b0733fc7ca8d831e52293c5b18c9f1f5604b462e8a6f137a322c5ca8a6d1dee34dc005891f17ba302c72a8e591cb6341457087fd1a063a447f18a7f19fe3e545368a690e562d4c5588a329fc73d3c5138c3318a2341c577873b0a963f8a5f5ccff18622fac73b8dcb1ea626a44d68c4c97d730cc4d28c509b07327c7d5812d19fe3b6c61984e31f8d3b6e7ca8a1b1a9a2b2473b8f0b1b960e0c7a94c099cee3c2c6e5897d1ea6085c66e8fb315812b566a6897b128a393a519cfe11466345a64cc43716c629bc401871719322b52727c96312ca076a7cdcc9f1f5604b478f4b459a0a2b845a24a279f2a286c6a68ac91cee3c2c6e58a26968b1cec5a24a278ce23d4a615cfab025a33c256acad51bb52d166c98b451856314a67fc5cf14a233fc5138c1113562c8c7cd8a6f14b229547278c0913563b6c4d58b2314de295c52a89bd19163e3c0968abf002631b46a08bab1d313b6e6168edb141e29445378a5714aa360c56e8c21137a004c62e8c6d18323502604cffd185a3b6c6048abf17d618a479388831a663ffa727ca0f14a233fc5138c1113562c8c7cd8a6d14d22b740098e4f1fb6294456e801318da249c5f28a5714aa3f945e88d410b7a1fb45d58f4d13562c8c5378ee9185a26f46458f8f025a2e5a774ca6f1db63ba461089bd1fbe3eac62e8bc51566007c7c44fdb9fb62a7c4d58b231a9a) (ReplayFast.packedGroup 6 0x5346ed4f5399fe3e3c6168edb15e228045238e771b963d4c6a68f9514362b24785897d144e30c467a8a691d962b2c5758c5f153e3eac32c8fb319ba2b02578cf8f185a39dc6e58f531a9a3e5450d8ac91e1625f476d8a27186233d47798cff15e20d7c6218c9f1e9e3eac3958ecb0cb2292c5658cdb037630f410b8cdd1f66393a7c7ccff16822bc41af8c4314de26f46458a4b14fe3e3c1868a571f722fbc7948a531f6e327c62e8c9518c63bdc2948fd90376002c6058e5f16a2051c61e8b531756069c4fd8ab29f6f295c7dc8a2718a229bc4de8c8b1f1e19647db8f531f3e0b5c77f4f9f9f6e3d4c4a98a571f72353416989bd1f2a286c7cf8bef1e52289c6288a6f19163e3c186865919fe292c6908a0515962a7c77f8cdd1b8e3be47a28f4d162a2c145888b0f176a3f0c2c8833d1b492c3e53f8cff149629bc7ec800b0c46302c5e98dc1161e1ab47074fb994d23ee252bc72b14de26f46458f8f0cb229fc67f8a4b1f2a295c52d8b671b0e29547658f291db63e046288c5d193e3edc54f8ecd1ea63bfc5dd81071f4e0ae41668fc518ae362a765ccff16ce1cac53f8a4b1f2a2d0453688e51fb23b2c005841d020e28e472e8e871981295667f8b6714de069c3aa829516a63fcc2778ff71c1d2eee64f872b14de26f46458f8f061a2c9c7d38bbb1436327c7cf872b14de26f46458f8f15e2295464a8529037637346848e711c9a00744db89b50aee091c6908a051a72371c01c80a7174139367a684bb039639340ef89e913ca36546c7841d07e23daa5ddcbbb003a2ae452a84bb039639340ef8d8e95733d34599833d014e35a27d3cf611f4d3e0667f8b671b0e26f45378f81200a2ae47e682b909d20b345768fc4957329bc8028cff16ce2ae27e2c4e9059a36527e6caf106be310c4de8c9f192a14a40dd8c3d18ba29bc559833d164e37346848c8b1f1e0c34738801d1f9a3f146654fcd94de26f46458f8f061a2bc41af8c43193e317464a8c63156614a45e081bb02ca373461e8d09067a3f327e2c01f1f893ee65758f4f1f712ae60d3829515713e7e564896312d23e7c5fc8e7312de30b252ccb271d292f5e46d8fa89dff254c7b28efe9a43348467f896515922f5c50d8c4714b23d4c6a38b6715e20d7c61689bd1f4a325429481bb17de3d3c4d78a6f19163e3c32c8949128e310c5258d87187a085c6a54d479a4230b47948cff15e20d7c6908c2d137a2b247d28c9f192a14a40dd8d4712ca2f5c50d8c4714b23d4c62e8a6f19163e3c32c8949128e310c53f8ef71fa630f462882171352352a4fdc59113f6402c7908cee959733fc5b38aca9a8f34846168ac91f4a351c6908c2d137a2b247d28c9f14fe33fc5258a6f18ba322c52c8bef1e523bdc7ec800b14a62d040a38e5e9a8f1cac7a74a598b9e2bc41af8d21185a325429481bb1886296461e8cff0bbe292467f8d47099631ca6a3cb6719fd296667f8a4917ae2d045378a5714b2351c4498a0f1b6618a44938bdf1b6a22846138e0e9a8f2bc41af8d21185a325429481bb1b9a32740d88a6f1a4230b44de8c8b1f1e1af44a689490a4a31443f98d4696ff21840d88d5697af2b244b589651f2a39cc5fc8bd716fe283467f8a4916ce1d145168ee696ff173c7ca4bd79f2a33fc578835f188634846168ac9192a14a40dd8bd7187a177c5bf896512d639cc5fc8a0d14923e4c0cb8c3b16a12f5e7ca8ac91a4230b47d28c9f137a31745378bd71566318c5df89fb1e9e25944b58e731fe22fe25dfcd21185a29bc4de8c8b1f1e0c345d18ac91f4a0cf46778c9f192a14a40dd8dcd1a1231746318af106be029c1478e711782332c8058f891e9e08146304b7f9a4230b44de8ac91f4a327c62e8a6f19163bdc5da8d21185a26f45648fa5193e31745378bd715662e8c7ca8c950a5206ec6318c8b1f1e0c34578835f188624f45938b7f187a0cf46778da5165e3c866658f2096ff33fc5b38a4907a22b2a5ebcf9519fe1d1467f8b691f2a29240d38e8317ce004c55f4fa592d625947d28b7f17ad33fe67f8f95177e327c6108c2d16fe3ff45df8c9f14de26f464589b1184230b47668cff14d23c743aa8a0117de2baa7fecbbf193e29bc4de8c8b136230846168ecd1ffa2a7c2de8941177e327c6088cff1f6e3d4c4d68cbd1d2e2c6467f8f95184230b44a08bbf193e30447db8f53135a2c7c8008aef197a3c44500854b19322eac7fe8a9f14ae2954744800b18ca04ac6be4ecd9dc632547668fa2997b30846168b1f177e327c608817118a132666108c2d163e2efc4a08c9f182233fc7db8f53135a18647514c219ffa2efc64f8a9f19fe3e545138edb184228044728a4f1a6e328c64c4b1f92822efc64f8c1119fe3edc7a989ad14de26f46458f95140a25bc7c78dc71df23d3460a8bbf193e33fc7ca89b11ffa2a7c60889bd14de2c6458f8b2315de280439d854b0fda2cf478e8e89197a364a4d8c9b112832efc64f8cff14de26f4645812d1f1e30b47ca8edb14022d8c7fe8a9f144e308438b901913da231c651894093632efc64f8c1103722ca467f8fb71ea626b474c4bbf9ffa33fc7ca8c31184a2efc7d58c5d025a26c47cb8beb19fe3e647a78bef1f2a289c6168f29136226f46198a4f204e34dc48f8af106be310c7fe8c950a5206ec61e8d0718a13e5e7db8c11153e3e5c7d38f531a12))) (q (q (ReplayFast.packedGroup 6 0x30f431884e30e72302c73e8b911aaa2e6c0d88dbf0d5a32727d5cd4518f23db46e68939025a2af44de8e2f196626ec7d58eb518ba308c59189ab131e3b5463a835f1a1e1c8c23a812916563a74795897b07063afc6898e21165e2cdc66c8c6104da12ec31f82ab1b1e142c23e8f409be737947c687cb1a263a545da8eb91a872dac14a8a510d6e29c265cca25144632e263ccd45140a04b455e89bd1c5e32cc4dd8fab1d6a3b5463a835f188631242948c95185a31746118b231356343c3918bcb1de6321c6e68d1112c231ac5128a23083a3cf459c8dd10c9e1f5c63c8d451b9a04b455e89bd1c5e26ec7d58c5d18463b5463a835f0252385c75c89f308fa2dd453d8d43172237cc5d1863f1d8e31826f9cbb51e7131e674e897b12c6343c3918f2b1646263c0968abd1daa31d41af89bd1c5e11d40948b2b1d7e38845978b3719b2318414a8b3d1de134466a28a05025a2af44de8ed518ea0d7c6218c490a5232546168e77137631746118b23135638bc68787231db22fe43e58f311d2a18c45da8eb913470a5465a4eb5940a04b455e8ed518ea0d7c6218c490a52325475a8bcb19ea39d275aca05025a2af44d58d0f1d6a04a4595898f134634444ac8ed518ea0d7c6218c490a5232546af8cf5203937de76c8938934728146a28b23135604b455e89bd1a1e1c8c76a8e691002268c4ec89d71bee3eac63c8d2f06be31746218c23189214a464a8c2d1be628145bc8a6513e21cac41283f11d7a3abc32784bf09de3cc46c78db717462e6423e8dbf19ea3a1c0838f04973304b455e89bd1c5e39a440284751d7233640dc8b989be7328413281fd1db224e471649339356263c4de8d0f165624cc6f98d451ba604b455e8475130638bc6478ac518ba37fc65089ed13aa2eb45368a05052a04b455e8ed518ea0d7c6218d0f00b229ec23e8cb50c62398c60587fd19ce30f463b8e6512aa272a536c9bb184527566a2812d157a38bc6e9898308ea2ef46478c5d1bfe32844f68ed518ea0d7c562893512662c8c4d5898f1a1e1c8c734812916563a5479589d50f963afc6118de515fe38845978b3719b211f45b5872b18de29b478a4df39d6a255c6f98267126a24cc4d5898f025a2af46878ed51cd204a44008b2b1d6a255c6f989d913ae3eac6568a9118ba322c7158d45164626ac68787231a5e04b420282651d2a328475c872b07e20a547fc4e2b9bca2bfc70c49558caa1adc4aa8c9c939736fc5558d9499cf231c5364dff926a24cc59189ab025a3b547348f6904ca07f46f249d5966a275449a8933164626ac6878723025a3b547348e951bfe1f2c2b18de49c5f35146458a671e8731747a14983951e2a446478c8a9ba727844f389bb1a8a2c8c6878723025a2af44008ed518b237745da8a1b08ea3eac5488a7d18ba322c6118ca119b22de414a8cb5093e0fc475e49559eca344a562c93512662c8c4d5898f1c920d64734804b1a1e1c8c0968ed5025220045958ac5126a24cc0968ed51cd204a44aa89571c920d642718d0f0e462c8c4d587cb1d2a125c6e98265130620040968487164a38bc67388011c4a272c1704ce79aca26046738e69009638ac7138e250252403c70c8af91b5a312c4e481a51002389c094900f15f224d44a58ec31a1e1c8c7498e4906b239a40258e251daa24fc57f8afd1c5a339c4c18981179e20047158e250272312c4e482e0979f36b46b289cb05c125566f28aff12aa125c70c4ac59d6a255c24b8ac51be638644ec84bd15fe2bf42718cad1ac635547168d2f080a1c041328e951b5a38be76a801f02ca32b255fc9e520162af463a4caf93ca27a47b54b9d94fa05345278b529d8b002c5b28a4f15e53b8e5598ee318e93b1e3518b0119493b266268c4f14363ca27c3cd4514d629946118bc915ce317278cc76f0afe39f26b9cc97180d3f064b68fc093c7278c4f28d729fab2ea47ea49db93b6279478c4d19935e254c68c4efd935e131c77e4eed934e3bb2654cb67149232a26e3cd291b8d25c64b88f8693bf277c7644b0b96163b1a756cb0b1d593aee4c88eba9d7f277c75f495d92ba3b124eec9b713ba2e7257cc9dd136e2be262ecc5d0a7139c67388cae998b2e146624ff784da3fda7f9c6791fe529c623e8a709a3b173c68e4cb596ea32d27c9ca0f1f2533b64d48cec9d9f26947674f6592a63d925a8ca4b16a13bee4ec8efa9f0b0e0c7c24f2b934e3caa6b8c3bd1ae13bde77b861a9fb3291c7ec4ad992b22b62817c679205d39fe6938e7e9abf349c6af4a6d94fe28142de86e3152a303467f8cd116ea32d424f857f198533fe37181c7030236fc567caa519d1303637188b309ae36fc6068ce8988316a46204e739b9639cc6234f7b9ef62f2a629ca15142e314a797c9bd18fa14e47978ace9f57351423a8fab177a14e46458a67184531e623a8ed518f129be7c7901d192a313a7c7c961192a313c65f4b4786be3182730ca0517a63bc425d8c831cc135165028d44969f132c5eb4edb923e31146ba4d79866635e250dcb2702ca3162739ca1b1ce528165028edb169e2d1c7c78a6f141e33fc5368745157e38bc5e74a059db62db45378cff140a280c70387451fcd3b6e53f8a6f141e33fc5248b410e8a2fdc55f4f8f8b9e29be67f8b4114de3e3c6168edb16ce2bc45008a53148e3d4c0a3881d1c82397c0058fd919ae) (ReplayFast.packedGroup 6 0x37fa536cabd0ede3d0a656c7231cce048c4de8ed5164e33bc6d28b2f051e32b24eac6311b3d3686542857f1b413ebe55e89bd1f5e38ba6ffcd1116463a62562c203202d374e6128b999e363c12601cb4318053bae5418b751dd5254655e89071e85300e3118c031426285c7054e47940a2cdc4d389db06be310c6248529192a30b47238e4b1aa23dc44a88d0e9b6f2a0c5be8dc89bbb28146ee4a659cea3c145e58d5e966f28144ed835f188631242948c95185a0fd47d5c3831a1d24ce1748f429be7269c6888f0e927328144ed835f188631242948c95185a39dc6e58d131ed63344700ca251da224da713c2651ee1326e5028bc717fe399476e4ddd943e287471f4eb5940a28945118e3e9f5f19e47d74c1d957a26f4717807f1441392623a8abd137a38bc4cd8cd905d21dbc5d58a051a8a246c55e89db06be310c6248529192a30b473b8dcb18ba37947248a0513b60d7c6218497187a321c60e4e499ed237bc6a18dcd187a371c59488610e7218646308ea51c923ad41ac8d6717461644650872b0976377464d8d2f1c4e3092637c99b16ea39f24edcabd1daa31d26a1cc4f1cea2f2c6a18d5f203937be4b189691a1d322e4de8c8a9c4f28147c84ef59dea35125e4cae713762f2267eca0518913dae7bd8d1295cf186c4f289e915ce2a4454a8f6a99a3288c50e8c2f985e3dea7b4ca05190e3bcc7b64f439e8635124f3c9e713e23d7e55e8cb31c5d394e68887451ca537765e58cf51ce9350e6278f8f1cea28945118bcb1db9314e50286330616382465d8a0b18a63812687ced91abe2b5c6358f1b944a288c76e4cb99db232e46af8f1a9a2328140968abd1a223b5463a835f188631242948c9519ea2b6a801cd7b19de2c6c5d190029a2335140968abd08ea26f47178d111a1e1c8c50d8cd91daa2dac6a1899b18ba20046ee8ca1176a27c46598b731ebe35140968abd137a38bc68889f11966350c53e8c5d10023b546ee8ca1176a11d46878723143633645b9849f07e23af27afc2951ae9350e0968475157a26f47178d111a1e1c8c50d8cd901e6269c62c8e9b1632350c6a289a71a2203cc68787231d36316458c812d157a26f471789f1196611d450d8cd918ba099465083f11ebd350e4cd8a051a8a04b455e89bd1c5e34444f88cb318ba350c0fe8ca104060e0c5b98ed518ea0d7c6218c490a5232546168eb5186a28145118a25052a35d459c8630986b25d47c78f7b1a260a5461a8ca897f330b473b8d770c6231fc5968bf914de32a46894b2d940a3cc27afc20316e6266c81782951ebd34465028d45025a2af44de8ed518ea0d7c6218c490a523ad462e8e2f1a1e1c8c4008c8f195a34445968f6913ea3cac371899b19a23514096899b157a31740568cfd194133466a18f7104ca0fd4650829519a2344c6fe8d5f203937f664a8c25189e301c65480f918fe18c46744cd1940a32546168bcb1e1639d46128c0701f233a479886309ed328146a28f691a8625dc0968abd137a3b5463a835f188631242948eb5165a2dac7178c8f18ba266c6688265181a3282668cf691a8628146a2812d157a317440089bd1daa343c3918d111ee237746508b2d133638bc64789771d6a31d41af8c43189214a45b58c0c99ff39d45e58d12981b281414a86e3152a29fc3958c0d1faa33fc5378cd1149629c27b4cd45165a34444d3812d157a26f476a8801195a38bc6478c5d1a1e39a47b48d45025a2af462e8dfd1a8a04b455e89bd1c5e31740fe8ca1191e2cb4136838312f63ad476a8c7506be2dac4008cad0252385c7138b7508fa29ec6f786311cfa2e444ed8c6e9bdf2cb40968abd137a38bc647826d134537f64dd8c229ed3266c67e8ca1156e3da45898b111bfa26746f7499b9a8a2af462e847d1376308a67ecd4504da04b455e8c5d19fa35140968abd18ba29ec4dd8c2299fb26ec6118b7519fa18c47318c0b1cfa1ff473c8aab052a3ce267ec26d134539e63958dbe98df281423e8c6f18c237346438e7919fa25763a28d1c965b34444d3812d157a26f476a8801195a38bc687872308ea39240948b2b1d7233647958b27165e2cb44ae8e95130a350c4bd897f1c42266c7004d43940a04b455e8ed518ea0d7c6218c490a5232546168de5100237dc7164d11940a04b455e8ed518ea0d7c6218c490a5232546888bcb19ea39d2688ca05025a2af476a8c7506be310c6248529192a33d4697ccb91abe3c126fbc9691bed30361d38c0c9d6b04b46f28eb498f30a547f04de5940a2af476a8c7506be310c66f8d269d6b3514502812d157a26f476a8c7506be310c6248529192a30b44dd8c5d18462c8c4d58e2f1a1e1c8c23a8eb51bca328463c8983143634bc62c8cd9176a34444ba83831a863dec79e849f1345350e6a18d129a2328146a2812d157a26f476a8d0f0e462c8c75a8c5d1bca328463c898318b22ed423a8e2f143633644d58d2f18ea0d7c6218c490a52325461689bb184634446af8cb92026350c6894de5940a04b455e89bd1daa31d41af8c43189214a464a8c2d164626ac7178e691ed209940fe8ed91272379263ccd45025a3ad455e89bd1daa26ec62e8c23164626ac7178d0f0e4639a463c89391be635144998c791eda373473f812d157a26f47178cb313763b5463a835f188631746118e4906b23eac5da8eb916ea29ec23e8ce71346)) (q (ReplayFast.packedGroup 6 0x10dc0aa8da91b2a0a9468b4da98bd636a2735c38312ea258455e89bd1c5e11d45938b2319b239ac23a8abd137a38bc5938cd916462c641c18c349cd732cc7358e75197e2f2c78d4e6b84da276c1af8c43189214a464a8c2d184a313c603895101f239ac3188c7f1cda32a47b54e6b852a33a2736ca23144a2ce43184c3584062dcc4ed835f188631242948c95185a266c61a8a2514460a546ba8b390c613bee4d38abd137a38bc23a8e9d1d363bec0798983177939be4de8ed5115607f468d4fd58e563f5269acabd067a11d44de8e2f1a6a260c5de89d9092e39bc7368e6b12ae332455e8475137a38bc69a8983177a2e942b1901d067a125c7358955139e35524aacabd18ba125c4aa8ca1137a38bc69a8c8f13b639a400e8d15038211d44c18bbd13ea158c5d2833d13b22cbc6a98c2315062e8c67c8e6b12ae24d41af8de51daa3b046078afb193a2c4468f836d087e38b47258da720053b0655e8c5d067a11d44de8e2f1a6a260c5de89d9165e125c6a98c231cd20ff44ed835f18c22df403689f50ac62e945d18955194224d46f28ed51d822c9c6bd836d1c5a25dc7248a5113b60d7c6218c490a5232541558a0f14ca2cf47298e3115b939264ed835f188631242948c95185a3dac59d8a111d5232047784ec1957a317424b8955194226f47178d35191e276c734801d1a2a070419e847513062ef44ec8b2f1aa6308c5418ba31cd6355455e89bd1c5e34d45d28c8f13b60d7c2929003193940766e68c8717ea309480e8b3b14222cb47534cc988ba33242928d54a0071ab455e89bd1c5e27b43958db90a16302c7fc8a4f1b8139a619e84971cd6358a4aac475157a26f47178d3513062ef459789d9067a240c2c8839f0b723874168865712aa355a69acd351cd230747fc4e69957a31747348ca1073e16444f3833d2006195c7608c23100a39ac5ab8e49092e358a724cb79150a276c1af8c43189214a464a8c2d1cee372c6f28f691bde37346e387391aae21847248c5b18c134d655e8c5d1cd232841cf90031cce1bb421f8e4b13b60d7c6218c490a5232546168d3504ca07f465c4d35964e210469a89ff1d3d39a64f38abd18ba0cf480186571d82308c5bc88051cd22d5c54289bd13b60d7c6218c490a52325471789ed0e560fc471584ef203628145938d7915a528164f38b57150a2af462e833d2006195c7608c23137a38bc4f6872b16f20fc471584ef20363acc72488051cd639a45028da513ce2a1455e8c5d067a400c32b8ec1184626f471789ed0e562de41f88e2b09de406c4ed835f188631242948c951652350a6d2cdeb13b60d7c6218c490a5232545694d79935630526f5cdeb1ac9400e55e8c5d137a38bc801833d0b2221041478ceea00732844f690031af22af44f38a85067a26f471783f1140a369458c8cf72032188c75e8b791e8533de8018ff8940b279c1f8872b150a2e8c1fe89db06be2af44de8e2f1b1e10dc3278ca3140a3af46308b4d1b9a406467b50039af22af419e8bb3137a38bc75c8b27051e35ea6bccabd13ce2a1419e89bd18ba38bc589828f1af216441ce8ca113da1cac1f890029af30a3c55e8c5d1636279c5ab8a85067a276c1af8c43189214a464a8cef176a210465083f11d623ad467a8a64a0370ba45258b529c932e447248e7a96af0cf44f38a7d16ae13ec1478de5157a276c1af8c43189214a464a8c2d1bde39dc6e5901b1b8e35e40918a1b1ff220046788d43183a2dbc62e8c2316f22d845258c031fb1406e4f38a7d051e0cf44ed835f188631242948c9512ae125c80d8b311c32350c5108b11137a260c19e89db06be310c6248529192a30b46f78e771b9637941b6880509f60a3c6bc8dc712ae125c57d4b57957a26fc7a1501b993637344ed835f07fa406c5ab4b3193ce2af462e89bb18462de45408b3116af2af462e859119420ff44ed835f1936373463087b5003a2e8c19e89bd188631242948c951c5e27b47588eb514ca2d5c6128d4317ea26946ff900f19b52cc64f38abd18ba26ec6118a8116f2125c4ab8b6f067a276c1af8c43189214a464a8eb71c3233bc5da8ff91a86293c5b08c031fb1288655e89bd13060cf475b8ff916c2293c5478e2f144229f45b78c5d16623b046118b7918063f626bcc7391af13b064eb8ec09c3326945948e99025239a470c8805162a369275bcbb3157a26f47178a1b1d7232b27fcc9db06be310c7c88cab1ff12cc664d8dcd157a26f44ed835f149629f44c18c5d05a2195c6d28b3316623184611828f05d233bc5da8841194228142778b531736195475b8c9c9b4b36944fb8d6896af2d0455e89bd1c5e27b453e8b6716ae373464d4b5796de276c1af8c611a2a2dec3da8a05167a3ac4759815516ae285c585803b1b25403e55e89bd1c5e31742c88ca113da0ff453e8a4f16c6276c1af8af30c4628146308dcd1ed128165bd87b51d793b06598817f1d81351608b8bd495eb2bd46a24cdf940a337a655ca0519553e465028f909ccb28147324a35940a28d279eca051e793cde5028f369e6328147984e3f940a38fa728ca051ca133ee5028cfa994332846a24c49940a31226ebca051bad38365028e0c9ba328146e84c239846351259cca05167128be5028a2e9c0b28147024c87940a321a67bca0519ed3fe66128f1b14c938ae5428ebc92ab273c6774c7789c6) (ReplayFast.packedGroup 6 0x37dc6fc8ed51c3e2af462e8ca11b7e3ebc4cd8c971c2e3f445b58b369c2f37946fb8df91daa387c4bb8ce69c2b385470b89db06be2af44de8e2f08ea2ddc5b98c61177a003c58189e29fef3ebc55e8a510d6e29c47a14ce793363ebc4ed835f188631242948c95185a2dac77d8631165a25ec7b54c9793363ebc6f28df71bf23b5470f8977137a276c1af8c43189214a464a8c2d1cee372c7b48dc71b9a2dac64b8abd137a266c7178ce71f5e29f47fb83f1202d3fde7d78b73118e10a46f28df713b60d7c6218c490a5232546168e771b96371c4cd84ef093e3fdc6ba8d43163237ca673cce71965325e61e8c97130629f45b989d7198e0a1c4bb89db06be310c6248529192a30b45cd86550d6e32747b5880f1c8e0cd47bb4cc7998e3dac52882951fe5325e5b58abd1ed237346fc89bd1c5e11d46598bbd13b2325c14a872b18dd331e3e589a712a6085c1fa8da3198e3a6a637c99b1f5e2af46ba86311cc6302c3fe8dbd15563d0c53d8f3918dd275e79882611d5d37de4ed835f188631242948c95185a258c6fb4dbf88ea2af44de8e2f19b236fc4e38abd18ba328423a8abd137a38bc4ec8bbd18ba275c6118b7907e22b426dfca590546392c23a8abd137a38bc66c8c5d194237e476a8dbf1b9e279c3e581231c4a392c55e8c5d19423f245bc84fb051e35245d3898b1c553f2655e8f429b9f260c7118dcf1f922cbc4b08c9b033e34d264dcc9b13b60d7c6218c3d1a2233c475b49618f96258468889db06be310c6248529192a30b473b8dcb1bca3da46e3828712fe1c8c73381231c4a2c9c6fc89a716560cf46568d7b070e27244e883b5034a3afc4c98e2112b614542b48dae92ff30f44bf8a4b157a26f471789ed14da2d441488c1717ad25fe6788d429b7f296423a8abd137a38bc66c8c5d194237e470a8e171bca3b5470f8dbf13ce2d5c4bf8e1d1a2233c270ece1d16362de46118bf312463b1c5808dc29c3b279c1f88ad09b7f2af44de8e2f1daa260c71185631b9d36f66de8a3f1b7d3ade5368abd137a38bc4f689db06be310c6248529192a350c5258b510522305c5eb49c79a2233c2715c4fb13ce2af44de8e2f13da269c39583f11c560b8432789c71b722e8c75b4dc388ee27746e14ff794fa2af44de8e2f13da406c7fb4ad194fa2af44de8e2f13da3af42778ad11c3a3fde55e8f4295a3276c1af8c43189214a464a8d4292ff279c3518b5717e53876395901a97e72af44de8e2f13da276c1af8c431936373461e8bf318c1296623a8abd137a38bc66c8b271bf2269c6f28ed514b2286c74e87cb1c46387c4ec8b2f12fe387264bc9db06be2af44de8e2f08ea2c6c5bb8b7318c22ef41de8e1c9ddb2af44de8e2f04da080c6594efb852a2af46ba8b751e8537e66fc8faf1336276c1af8c43189214a464a8c2d1df63bb43e58cb89ddb3bb45918c971df610d44d38abd137a31747178a591d2a2adc6508ad112ee3e3414a8b6b0e5629fc4ed835f188631242948c95185a3fdc5288fd51ed52b4655e8c5d137a38bc55b8ca1164634444ed835f188631242948c95185a3b645688c77184a2fd46038c8716be30f4463842914fe3fdc5288c051a2537e64ed835f188631242948c95185a3bec21a89a714b21f2c65c4ff7957a26f47178ff316a63fdc6594eed93b60d7c6218c490a5232546168efb086a3bb45928cb89ddb276c1af8c43189214a464a8c2d1df63bb43e58cb89ddb2af462e8eed1bf2328477d8435134e276c1af8c43189214a464a8e9314b22c6459b8ad1189e292c7358f42966f0a5455e89bd1c5e25dc59b89db06be310c624852918192cde6598b7314fa35d45aa849e9bf32af44de89db06be310c6248529192a30b477d8df7086a269c7178de51daa2adc7138e9d1d3625cc58980f31bf13bb677d8435157a26f44ed835f188631242948c95185a31747178eed1df62cdc55e89db06be310c6248529192a30b42768435134e2ea402189770f9629645b582951e8632d4735863114a22e32776cca1156e389c6874a59957a26f4717847519b23ae452c4c979a22325c5c28abd137a38bc21a8f2b1d7231744dd8c2316ea00c47768ca1163a34341988efb09da1d044ed835f188631242948c9516d626047c68ad1189e292c735498193b60d7c6218c490a5232545b5804312ee26045fc8bb115852e365968f6a9df73bec55e89bd1c5e3ae462e8ab719422ed47a189a314f6266c318849f1cc6302c63787fd171a266c73c8abd137a38bc29a82c3202e32cc14a89ca971b1cac5a94c59957a276c1af8c43189214a464a8d4314963d0c735c2950e5629c24bdcb6b052a2af452886b714e23d0a77dc975086a269c6888b2b157a26f44ed835f188631242948c95185a317471784751e5639bc6508efb070625fc4bd8e6b1d2a31645c68983191e2ef47828e6b12f625fc1c1897512c62cac55e89bd13b60d7c6218c490a52325471784751e363364597902313be2c5c4c78f3d1272350c4938a490e8a3752782cf051ed63e3c4ba896313b60d7c6218c490a522af44de8c5d1c5e2cbc81189df162e263c5848a6f18461d144f682e91a393e3e66c826d052a3e3c4ed835f188631242948b8912a237f27c7cc151f1d3c6e4ed835f188631242948f1b184a36a46034f1b9cea2f2c78d4da984da10741c18975052a1cec49c8eb51e7a)))) (q (q (ReplayFast.packedGroup 6 0x286c5e04ac59e763b8c5628f2e951f2a3c54a8bc4995f29fc2e78b529e731ff479c4e2f995e38ba7bfc9bd1efd2eb65d68e2e9e3b26f478e4f619ec238ba76fc9bd1dbd324e6498e2ea04b26f48124fe9937a3fa2802c9bd20092f164de8bc4977b2ef47174c63937a318a770cee11c5d2ace4de8ab298f310742858c78973b2dcc54283f11d5d2a5e59389af1d3936ae2b18f73965e3dca6fac739066637d25a3cf3b1b562d1a717c9bd0c3638ba7afc9bd1ebd29de1558adc99c7254c6714f0f93523c3a72ec87d1d4d3b765e38bff1cca3b7253ecc17078a36124c3c06d198526164c28e9c99672dac08b8d74955b371c66f8e7e930b261474a4bd9926224da796c44d1b39370673a8bcb1733357c5cc4dc592a6085c66e4fe189ae09b46744b2599b2233c5924fd7984a33640968c951fad3a5e66c812d134a2ca474b4c8b94f63d0a67dca25144633ea704ca2514462ce2505ca0b140e3822771c9bd14ce3b8c6454fef949e3fe63b78b5293cb310c1af8bc913ca3fe45bc8a8108c609847588a4f14223fba7fcc2cd18860d7c7bc81c10712293c7fc49e593ca0b34621835f13b604b47f0846318860d7c5e48a8116f22a3c5298b4313820b341f88ebd1d62193c25f84ef149e39040a38dc5068e3a1c6e04fe19ef23cbc0e0838916c63fe45238fe1086e328c6678f2d1337266c62849e598860d7c16689ef1ef2070453389bd13ca31d47f48a4f1ff334dc5ee87fd1fc1266e6788c329f5f2c9c00f89c294cf299c5e44ebd96f20fc475e50199cea2f2c6974b71944a288c5b84f799792299c64589bd195e31d47978f7918c52f265e48f429cdf18245e48f4299b333647374abd870a2d4a66cccd916ca2af4527901918163ebc4cd89bd1c5e3fe40038ca31d1e2f645568cb29ff333645b28abd149e40646058faf133626f47178ff91966261c6bb8b751e853fe666c8b651ff229f480c4ff9949e40646058cd91f5e266c53f8b52a0332af466c89bd1c5e002c7378b65203139be7378ff894fb293c66c8a7d1f5e266c6058e5d1b762dcc547853305ae40bc743849f14ee35da556caad152d2f6655e8f4319b22dcc53e899b17b213bc81782c319852f6666c8b7314fa293c529899b17b22e724c3cabd19b23ebc4cd8aa51e8629ec6dd4c1d80da36da4c1cd69139e359266cc475157a26f47178cd91e862af47378ff9149e294c4de8e2f130632cc53d8c1d14e62d8c6018d9a983b29ec5a18e6f1ff230745278a53130e002c5ab8b4d17b22d4c14884ef1c82237c6614bd99686051c1c28bd8930f29ec5a18c1d149e294c6058e5f028e2d4a5abcabd1cde3fe44de90191c5d260e55e89bd13062d5c4ed835f1886261c7b48c3d18f63d0a73dce7b0fc9261e7378ff896ab293c5eb8c1705222d4251fca3f16a935766ae89871add3f065268af29cdf39bc7e08a591f5e266c55e89bd1c5e3ae455b8df91bee276c1af8de51daa11d47258e1f1c9602440918e251f8229647d7899b157a26f47178eb9156e37e47098e11134e31746f28ed50f9609946478eb904ca1f2c4bb80911f8229647d7899b157a26f47178ab713b60d7c6218c490a52325461689e71e26162453e8ba31ab634ac5cd84fb1a922ec46748631093e302c8178b5314a20dfc7b54c8f991e388c4ec8d7120462c6c59a8c2314f62b3c1f7825f131626e44ca8a591d722e6c1cf8f151f5e266c4ed84ef093e36f455286ad19d2013c73849959aba2e8c4ca8b9116d62f524cac45d132a0c944e68606959f3f0452c8faf13362af44de8e2f1d722adc6ad8d6d17360e7c5d18f1509de127c5678dbc9c3f387c4ac81fd1c362b6458a90231ed22dac5de8dcd16e6318408b8d75093e16348174e6f957a26f47178eb9156e37e46fb8de51daa389c7378e1e9e2b29ec52c899b13b60d7c6618eeb00da3c527e0ca591f5e266c55e89bd1c5e3ae455b8df91bee379476a8475174a16e43a688ab177a387c5b9902f1c4e09947e0849f17462dac6ba4a59957a26f47178eb9156e37e46fb8de51daa11d466c8a591c96271c70f87cb1f1616e4711858916f53e2e75c8abd137a38bc55b847519b237dc52c87cb1c9637e47c5858916f713ec1478d489f172af44de8e2f1daa260c7c58e22938f2af44de8e2f1d722adc6fb8a591c9611d466c8df913b60d7c6218c490a52325476a897512b222ac0fe8ad91c362c5458290231ed22ef47118dcd16de29f45ab89c718c230f46a18b7b0fda29b446d8b4114962d9c741863318fe3cf47058759142e3ab46c88e070e7a05045038c529d7337dc55e89bd1c5e3ae464b8c5915fe266c55e8c5d19423bb44ac8df91df631646fc8abd18ba328464b829516d6373470a8aff13363bb44ac897513b60d7c6218c490a5232546168d75000e127c6738e1b07063fdc75a8f6a9df739945b58efb12f6127c6898ce70706386a75cceb91b7d339e55e89bd1c5e11d45d28563205e2ef262ccabd18ba32847768df713b60d7c6218c490a5232546168e771b9637946e38b6b18b22c8c6f94c97957a31746508df91bee26f47178de51daa387c4bb8c97176a3ae46738de51bee276c1af8c43189214a464a8c2d1cee372c70b8de51bee37e476a8e1f133625dc55e89db06be310c62485291fa22dac77d8631165a29bc5258e6b1e85385e6e38b6b18b22c8c6f94c979bca) (q (ReplayFast.packedGroup 6 0x14a464a8c4f1e5a299c1af8c43189214a464a8c4f184a2a4454a8f5f025a3f5c6098b5d1de6299c1af8c4317ea321c61e870d057a373454689a515222a547af812d15122a1c5358b871d223a8c74b8e59175627546494a8d890e294c5ae89a514ce0d7c6218c490a5232546168a91152a3d7c0968659151a2a245438ea31d2e2eac6498d9f0c62001c24f8e091e6238dc6518bd31ed63dec5c589530ee2320c7058c6114763be45fd8e7f15ea20e466e4c1398263e42796cfd717ea321c7968b8716ba3bcc533835f188630f471d80071a012eb65488a951ebe233c5d68f2a9f273bcc533835f18862fd46438c3d1f26292c6444f939de6299c1af8c4317ea321c61e88db16ce2a4454a8c9314963e4c7798a6706be310c5fa8c87187a236c5fb8ef314ce0d7c6218bf5190e30f4658871715d2236c5b38c490a5232546168c7f0eb2002c65d8fed1ed6404c7c88ae30bb6345a65dcc7f00160c2c65d86331de6299c1af8c4317ea321c61e8cb115d22d9c6248529192a30b45468a89171628547028a1f1ed6404c7c888e51a6d2fde2658fa89f272bd45decb4114ce0d7c6218a91152a3d7c4678a8d150e402c5de8bc114363e4452984cb14fe3a0c3198e0b1416284c7024cb191b62d9c5128a230e7632c459c875895d33bcc533835f18862fd46438c3d11b62d9c624852915222a547af88cf149232246498ae914a63bcc533835f18862fd46438c3d1492236c5a08f93141e29fc5fb4ae99f22269c5938bad143626147958bc1180e2ef45748a91152a3d7c4678a1b1782402c5de4ae995ea2ba4635873b196233ec4154c6b94ce0d7c6218c490a5232546168a91152a3d7c6358dab15ad322646d8b6715122a1c2de87c51b3e32247414d01934a2a4454a8f5f025a2a245438ea31d2e2eac64985bd1b3d38ee5358e3b1d213cb65488a951ebe04b47968b5d1de6299c1af8c4317ea321c61e85bd1a022d745fa8c87151a2a243188007093e33ac6328e371c7a2f4c5668b8b1c123cc45c18a151c0a3a2c5f68a4d140d2fb6533835f188631242948c95185a3dec7798c3d1b9a2a4454a8f5f025a19647b5895317da2a2c78f8b11175605746c08d8517262e446ef8e7f09ce378a545ca91152a3d7c32c8a6706be37347798c43187a254c5f6812d15163c3c5578f3717563be46c282c3196d3a2e7048a951d153cb66788c929a032a245438d9f01123402754ca111d51320e5438a8b1e5a320a779cef3155a299c1af8c871b9a31845488a951e922bd46488c9316d62a245438b3d022e35fc6ce80891a013bce7798bf51abe374a6ceca871516127c5e98c83058636726bfcb6b15122a1c54581171b3e127c5e98c8305863672648ca91152a3d7c186900b0b222ef45e0833d19212ab64308f4915ea130c5488a951ebe0e7c0638aad15222a5477c8f5e955b2ab439c8d609e93299c1af8a91152a3d7c0638f491afe2e8c14a81cb19260cf455690190e7230945fa8c871b9a31844308d649aff3d24533835f18862a4454a8f5f048e031c0968d7f19260cf46248529192a3eac5c08aad20321ce46128bf5190e37347fd8d4316ce1d146ab8a6b167a3d543ac8e6102a9355e630886116660ff46ab8ec714822c140cf8d309f5735fc533835f188631242948c95185a39dc6e58fab202634bc5b18f4915222a547af8a6706be310c6248529192a30b473b8dcb1f5637bc32c8f6d1796337c6688e75176e371467a4f6d9e922a4454a8f5f1afe324c533835f188631242948c95185a39dc6e58fab202634bc5298217067a2e540638a8d150e2a2c73f8f6d0e7237346b38d5507fa2e446308b3d1b3a12ec3eb8411173e395461b8b411a0538fe19e830d018e218459983fd13053fee19e8b290c323a92556ca6706be310c6248529192a30b473b8dcb1bde2ab2681cd031ea934be533835f18863e446558c251a5d404e5488a9519263d7c4678bad135d3eae6898b7119a23dac7688a1f126d26be59389af152e26147d54eb59bba3ad47b59013152d35fe7a48b6b1afe29447fd8b6b15122a1c3a28a490eaa3404318800719d630dc68b8a07142a38fa7fdcb6b14ce0d7c6218ffb1b6218c40038c3715b628246128c491f2214a464a8d4309c6394a6bfca89150e35fc533835f18862a4454a8f5f0cb218c40038f311c123cdc56d8c490a5232546168f6b1b8a33d26bfcd9f01123402504ca09142635fa6d8cb6b15122a1c3aa8d00941333ac59c8a07940e28246d84f4995222a547af8f491f593fee5448a871ff5290664a8c2d151a2a1c6bf875902aa33ac5208e0b147a290c5b68f0b1a261adc56e4a41968228ec5208c4f14ee33fa7a4cf4914ce0d7c5488a95160a2c0c6c48c93178e37346308a87151636645b58a89150e2ffc07e4d99897636625ffce631b3e02246804bc7978e2ffc7328f01126d36266c48b11092e2a4454a8f5f067a0c3458a80c7130600745338d1506be2c0c6308b051e9212ec62a4d899b9a2f1c5ff8e651e0224da62aca91152a3d7c19e80c714ce0d7c5448a8b19060cec5e98c550c9e36245cd81b1193a36326c4cd55172614946c48c9d868e32727a4c49715222a547af830d018e2e8c14a8c93067a3d2458a8b1113053d265488a951f5a3d7a7fdcbfb0bda3fec48f4bad95222a546498f4917593da662e8ca096af33644678c631566) (ReplayFast.packedGroup 6 0x3c0c80283f1150238247578b79179126f66e58de7989214a464a8c2d1ced29e66e58a791cee379c1af8f3b12ce31d476f81fd115626f46284de79b9639dc6168c950a52310c6244e9d9d3a3a6c5898b1101e62a440568de7133a37ea53ccdcb14f23ca464a85291446372c4b38c7517923cec73b8a83204a2f247628ef71dc63b3c55f8bc4a04b28bc2bf902512ce2afc63d8f2ea04b3b8c5b28b751cde40942de8bd494470d7c6218c4894f330b473b4e81985e344a509ca131ba129f640e85e314f93c967148a7f1e4a35d41c2849f19862f2253eca7d1d0530966128dc09b7731a476e4d4596fa2dac7bf847d1a893aa636b8ea8a05f007c5484a4596862a0c5224ec596722d1c7178ec51aee2f22762cb61149e29fc762902f1b7618cc53c8e8096732ce4771833d1b82288c6278c950a5231245128c331da631f462689f315de2d6459c8ee3067a37045118c4f192a14a46248a25179238bc5278a53190e29cc5bc8db71a49321e5118dc1189a0cf46278c950a5231245128bc914f630cc6438ed318ea318c7178a4f14a6300c74788311ef22f0414784fb19de37d44208f371e663cea4f9cb21076a00c46778d6913e62c346968a909b6f3de47d8c29110623ec2692ca7b168634945a98abb070a051c2928db717962dfa6dbce411b6e31a259cc9bb1671321e6438b111f59321e64389bf1791321e6e08a23189e32542948c4916723b8c5128c8696732f247c38e2f1c5235de5ba8a7b1686293c5298d76990f125c19e8fad162a321a512ca251885288e7178a4f144632542948c4918862ce45e484e3092e3eb45888ea51bd60bcc4e98ba315de35545ac8b9b073e29c479d8ee313ca00745634b3996722ca47718e29162638bc5278a5314fe31045e48f8716862dd46bb4b39944638bc52784e31f6a2ce40058ea505e62bbc5ac8af2957b29ec1488abd1b91288e6e084e31e3e33d2512c01d0b222b1c4f28f3a9ed73dac5128a2317b13dae7b58a1f143a2f624c4ca0f131139d64208cee9d0f28bc2944aa98a5232546164df3964637ca714c47d1791383e33c86e31ef1389e4b68c751dbe389a817c3a714fe2d4c6dd8533116640bc7074ec598163b126bbcd771c52330a6bbcb65149e29fc31184bf09de127c7478d251b7635dc5548e869a5311f477584ef1a513b6e29e8edb1ce93e4e3b78bc89c5f3bdc0a6807f1c5e31d25a3c2e9179135760a6807f1c1d3d2e36d8f4a94cf008c5e44d2994fe04ac7378b529673016c6948b3897333b8c5ab801f151d276e7948f2b15dd253e50a894e9f6b28547da4b039606276a71fce3f13b53fee50a8ffa935f2e644d74eb597323ad25abca6716ad37ae50a8bcb1bd53bce7798d5c9b9b37347c98b469b2328544cd498597322612787ca151e1d368e6c88da299c736446714df59bea276a6e2cd911b893a6650a8e989ee73dcc4ed4c87990e2f2c4c14f2b97323caa6b9ca151ae5310662089da9e3f285478f4ec997323b2250dcb991435389e5cc8e269eff299c7bf4f899f12276a7d9cfb313b53c765338f1c9def299c77b4ae5942a2b924a2c94513b534666c88d189f1b2e647c64c019b2230027b2cd911ec93b7e5338ede9f5b3eb44ed49bd973226f468d502594ce40927f4ca671fd127f65cc89fc9f072e647c14f7197323dc276bced713b53d2e6c88f4aa017402c4ed4f759eea276a7c2cf8513b53efe7df89daa00b299c8024991932204941258c1a978b299c5e24cdd9b22337277ccef913b53bf677e89da9bcf379c4ed4c6198c237326ecca671bb1383e5338e0e9baf299c6eb4e0d94ce3832678ca1519e134b666c8d2c9dbb30f476e4c6394ce318a777cef31ddd37ee6fd89da9567299c5594ced9b2233b260aca151829270e64389c293f33bcc4fc4ea5942a3a92751ca151d453a7e5cc8e9e9d3b2e6474e4e9b97323a6a75dca151d313a565cc8e949e5b3cb422e4cef990e33ba6b7cef31add35b67798d6c9ad73e4c6b54d3b9f2634ea6b4cc871ad1359e5e58d669acb2f2c6b24d639796358a6b0cbcb1ac135565e58d549aa336446a84a8195022f224b8ced912e136ae53389db17662d5c547801f1b5538a675d8e28994b3e4c5898b111949268e3aa89a296972d2c4ed4dcd9b9a3b72548ca6715223172749cb991d263a6c5938ae719420b8c2638ee095cf299c5598c5c9d9f2d0c53f8b6f16f23b3c52582e91d62390446f834b1c893b3e50a8c511d9e30ca758cb791b920b0c7584ed992ce25b476c49e98ede27a463a8a67200a3cec7bf8ee318c62b9c5da8a7b157e3cbc5478a9d178237241478b2f0afe28ba597cc870b220cf46774faf990e2cbc7d74a979732116454b4e5d94222cfc72e4a959f66276a548cc63175b2a3c5e04e05943e28747024c8996e6080c6ba4c87861a276a779c86b13b53e4e12389da9e5b0f644ed4bcb818e276a5ccc8cf13b533662e989da942b04b44ed4d918cb2276a509ca13142a36424edc9db06be310c6248529192a336467a8dc09ceb2d9429e8af2929f2c8c4d58c149f6b18642718ea496072c0c4a78fb494cf299c73a8bcb17313f065b18fc094cf299c1af8c43189214a464a8cf5184a3cb4533835f188631242948f93180e3bcc5fa8c87187a292c6448bad1f222a4454a8c9311b62d9c2658b5511ca2ef457a4f2d94ce0d7c6218c251892))) (q (q (ReplayFast.packedGroup 6 0x354253dc29114f60ba47b08eb10e562af45a88f3b16ea3b8c54b900b1e5d3c0e5fa8c2492c732e4621835f16723a1c4b14cb992c63124294496392d23254616496992d2258c65c4e739e0639ca623cf03188d25964b2852919be310c1af8b39145d25964b28c951859337e66f8d269ec32ed47b08f3b1efe26dc4d98e0f1dc63b647bf8e2f176a2ce48028c950a5228bc7c98c5113b625c46c8812b16b6331276cced918d22ccc3e08d6b1622270a76ccc490a5232546168970952f2ce45178529192a30b47694cc591b63312628cc511672401464a8529145e3e4c6248f611e762ed47178f29152e3dfc76c8d1314a2283c5e48a7f16862df460e8a1516de390250aca1514fe1dbc2bf8cc309de04ac621835f1ef2220c55186e31e7634fc7718a4b157e266c797896712da343a802cf7f185a25c27bfcdc118fa31d47bf8ee31ec23cec55f8a911c5e2ed480289e9164e3b246e08c751efe3b8c7b08f3b157e2a3c4f48b5719ea32542948bb5152e38bc63e8a91200a2a047974ec99d9226ac4fe898503fa343a4f4cc751efe3b8c7b08f3b157e3cbc5e48c251b8238bc7948cf519e2313c5258b3917ea336c5178f931b4218cc5eb4a81967228bc73b8dcb15022dbc5a08a4b179227a47208a0f1bdd40166168c5114363ca26f7cdef1ed53d867b0900518e92ce659c839f1e763b147b08eee9d8b3b144e28e291dc640bc6c88970938b27146f58c950a52312459c81b115760e7c79d8b9b1b7a29fc27789c5130e2f226decdbd0d5a2f2453d8b7d00da12ec7228f78930f2df44c349c5938a3e244f08ac513e23de48178eef16720e7c79d8b9b07e20a546c74f899bd632542948c49138a31d46318f89205e38a47778c29167206c455d839f1e762f044d186ad1cf13e264e28deb192a14a46248c691f122ce41cf8f3b17363bbc8178f2f158a0fc414a8d8e958b40bc5d98f2f18522ce41cf8f3b0c9e0fc45624b399bd63b1459c8f29192a14a462489c518fa27bc7918a911d7a32944e2902f1e463cbc5b98e291dde30a42c68eaf1e822f22652cc6910c2130c2138ca51a7627e46b78ef312be07f44ff80dd1d2a27744cc8997093a3cb44a689729e4727bc4e2902f1c523bbc6f58c950a5231247c48c6917923c8c7a086309e472ddc65949ef938a31d46f58ec516723ca476f8f3b1d7a27bc7bc8f23134640bc5ba8e291dde30a473c8aab154a0a5467486311cc63ce473e49a39bd640bc7918c751d8a2ce47948edf1e761f9462289a29d7b3cec4e2902f1e5e3bbc6148f230e563af41f8864f052a363a817cc7d1bd63b1459c8f291dc640bc7718deb1d8a2ce47948b2717923bbc63e8c950a5231246218e0918d22cbc79d8cef13de3dcc7d78f79174a2e8c00e8ac703821cac6dc864f17a629e2677cc7d1dc62cbc79d8bc91bd632542948c491d8a2ce47948b271c1231a45be833d1dde30a45488f2f051e1ed46778eb31746320459e8ef0a05f05948174b2f957e2cba777cc7d18ea2ed47bf90051dc63cec55f8b2f95220a3c59749c59bd63b1459c8f291da6253c6194ec5979237ac64a852918923b1477189c517360e7c79d8eef168e29ec80d829119463f647948b271c7e3c9463449c59d8a3b8c19e8deb192a14a46248b47149627145298e2f144a34946b38d6305221ce424b8f36938b3b147718b471bd632542948c491e522c9c71f8c69138a0cf42c883ff1ace273c67749c59e763c94777c82511063de2792ca4b1cf729ec5be806d1cf62f82762cdeb1d8a3ca45ba8b69192a14a46248a4b1c1e29ec7928ba3052a3cec1cf8eef18ea27145c888611a8a31a24e2cd63138a35826f5cdc11bd630b473b8dcb1bde25946e38739126a2e8c7da8c25126a24f45d18deb185a39dc6e58def12ca371c769873912d62f245ba8c751d8a241c5258f7f157a305c7c8896b052a24d27c8cf3b073e35844308ca918d23dac68c8f909f6b313c2718d66926b37046168ed312d62f245ba8c75126a25ac5e48b75185a37ac7698e771b9637bc4b28dc718ea3ed430c84e316323a8c4d08956926b313c5b48a4b12af3dfc792493d822e25aa6f5cbc91b8237ac4b5893d189e292c5a38b6b12ae24d46168e771b962dd47078abd1e4a305c7418745052a3ecc7b58f3b19da343a6f5ccf51b8124f661284971d8a25145e48b11129e138c5ba8c15127a3a946f589a11c1e0bcc5d18c0716be3c924b5cdc11dc625ac6e08c2d1ff625c463a8e751e7624d45e48e771b960ba48028fb31a1e257460089a919e925ae6278cf119e925764ae8f6a9ceb125c771833d0b220e7c6b14ffb9b823b8c19e8c2d1cee372c7698def18fa25946e38ffb189e39d46168ed318ea401473b8dcb1bde25946e38c2917920ba4525896b1b8a3dac35b8b530522305c654496b99ea370273acf3b0b222afc548828f1ce925964b2896b1971359e6b383e51ac9333e0b88ea29c132ccc1fe89c294f32cf47784f039b963c0c1af8c431bcd3c0e4b389751e0629e47048dcb1cee30b47948c950a52333c7718c751fd23cf43118fd91b21333e63a8fe916ca3b145178e6f0852333c7bc8b7319123b6c51f849e999f2d94667891f194631146ba8fe116ea375a704c9751e0629e470489bd18860d7c4b38b791ef2372c73b8c75200a31e46288dab1dc52de64de8c4306be259c63a8a7912ea) (ReplayFast.packedGroup 6 0x26a40118c490a5232546168b55148e344c7408a8311ca3cf465088391e962f5c68786330ce23efc4c349a993523b724c3c98718c12d566238c490a5232546168b551dba26a46898b61148e3f043a2800b123e2f746758ae1140d26a66e289a9152a337a5aac4cb16a93cf677b8c5c96e32dc46248f3d1e06253c66d4b719e7a2dc45fd8eb118923c0c66d8bb515662da4524874518fe02247d44ab395663cac67a4eb1988e312479e8f0319b62dc45da8d13189214a464a8c2d19ea3ac47b88b4b1a1e067c7c24f2b989214a45248f2b180e2d6c3a28c7f12663a0a63fcc7f17ce31c43ac8013140d2dc65fd8b71185e2acc4998bfb149232a460b8291195d32a66548bfa940f281c7728dd0985f069c5248caf0522305c6544b7197f62dc45598933189214a464a8f3d17f62d4467a4b7197f62dc467a4d13988e31242948d13185e33447004b71988e312479e8f0319b614a45b887c51dba3dac64a8c2c96e331242948c9516a13a066238c490a52254c5b88e8096a3311c6248f0319b630b47b58edd14962d441488c1717ad2d2e4a989a71b46343c5a583831aa2337a7b5cf6b042e37144a98da319be2d2c6874f3d9e3a3cf467a8f1f175626942d48edd0256293c53f8b530522328c69b49a59e7a312429489a519ea3c7c5d58ae71846138c5418a4f1dba2d8c63d812b19262d4c7d88d72934b3c746238cf51e7a26945268b6517563f040058c0b195d26966238cf51e7a269479e8cf51e3e2e546248529192a293c6238c2d1ed633d47b28bab1a6e002c6058b38934b3b7427189a496cb29344d28b651db933d66248529192a33d24d2c9a5128a333c66f4b6596ca3f0415e85bd0016247c5708a089e7b3c746238c490a523cf464a8c2d17f62d046238c490a5232545598c011dba322c4df8f4299172b9c611802316a92d067b58ab3148e2d04529893319153cf65fd8f1d034e311c624852916ca291c79e8c2f1416291c5094a0b9dba282c6898ca9179a3f0265cccb912b9310e6218de69ed732e47b54cfd988633f26b9cd7318492ce659c8ca69957310c6554a35988628d2630cb3918c124c665c89309893310c6244dc1989e370276ecc431db9337e66f8cb91b8d301e6038c2499eb33d46e04c8b991637a2505cc43189214a464a8c019b8232e466f8c2d19ea26a46e28dc7152b2a546008d0e97f7310c6e08c490a5232546274a138f8a2d045b28a5317ae16f446d863318fe31c43ac800b14262fec5058a83150a3bd454188db16ce38340b38a7c9deb18cc5eb87c51dea3d0c5e2900b156532ce5bb8cb2928b25145888e989973310c65c4cdf99be310e6218b3986be370459c8a7b1f2628bc2948c951dbe313a7c9cf9317913b7e6e08edf1dc633c467a4f939b823e4c0958a7f1dbe3d847718c331b8204ac53f8edf1ec23b8c53d8b19164e2c845948c4f1e522bbc5278c7b1b6e3fba619cc3319e206e460a8ea5134218647fc829109de3cdc4c38ef918d231242948c9519e930ce6e08f93025629fc7b08a7b189e30cc5288dc114f6313c619857f1e763e4c0958edf1dc60a4427787e51b4231b46c289711e5e3ad47c9857f14fe13bc6618b4d0522328c7b08a4f15e53ad6794801f057a3ad2528cb531fde29447948c4d1cee372c4b48edf1dc625c47b58c75173226ba79dcdc11dbe3b8c53d8bc90e2e3cec5d18b271652313c7948c7b189a33c48058c331da63cba5d1cdc10e2e3cec5e48ba31dbe3b8c53d89c3179215fc7c9812b14fe3b7c7b08ee3037235a458d8cc309de2d4c4d08eba9ad33b7c77181b9174635a44e88ea49387313c61989c31b8229ec6278c950a52312476f8ee316661fb463449c39386240c7698c7d1dbe3b8c7978a9118f605947944edf9792309459c8edf17ea389c66d8a2f1ec239bc775849f196a309476f8e2716722fd466d85bd145d389e7138bc91f0e3d847148d769c4f26fc5e44edf9b8229ec59c8edf1c4e2dd42148dbb12ca258c5178529192a30b46278e771b9637ca5bace27134e3b7c3958e291ec22f245ba8b9d1b8229fc53d8b391e3228bc2948c95189e2c8c60a4b9d8a1618c45ce8ce91bb22a9c6ca4df39be63be46e34e27929e389a6ddc63f085236ea713cdc114f6313276fcedf14f630cc59189ab18293b7e6e08e771b9625a479d8f6114f62ce44b88c7518fa3b7c7138ab512e231d476f8c7d1cee372c4b48e2903fa22ac7ba8f8516d62c545888f6b1dae3a7c52885cf15223cbc4ff8ff3174635b255acd0f156a27f45488ed71dfa2c4c7b58bc91f0629446948e8693fb370453d89fd1899389e4b88c751dbe31f44d38e271a1e07f474e4eb187ea0e0c6874a7b94f63ac45258b471ec239045f087e5188a2da414a8d749d6330947588bf51672299c5178cdb1dc62c9c4d38529192a30b44b88c75173236ac4c28d0e94f7370459c8a67145e14a464a8cf494cf299c53d8a4b169d39066128f3b1d622fd459c8b471c82292c72f8a4b168e3d8459c8c950a5228bc5a88291182e2f5a72fcc2d14f6397c73b8dcb12d234647b54e5f99b62f5c5174a7b949629fc7b08c1705222d4c53d8bc89c8332a45248f61182e0a445a38cae9aeb35d45ba8bc89bd3283c2e78e411bd13cf679e862315e53ac65238f6114a62d045e48a831d62002c6058e5f028e406a758cf6116c2291c5794d5189ce)) (q (ReplayFast.packedGroup 4 0x338c7498b1316222c9c48d819f09962ed46598dcc92eb25d46248aa91a1d39ce50f89c1126e33f410b89531b4639cc7b58c49155133f650e8cfd126214a47a88dca9d532dc459d8ea893832dc44e08f311c0a32ac005892716762844753837f19ea2e945268fc11312366c78e82bd19262b9476e4ba5974a310c6e54ba5943e2dc450e8f311676284475386d7174a39745c2893713823b444a98a3516e23cc472e8ef918c128d651a8cdf02e237147878cdd1d2e2c4c58888391236373278ecbb31e3932ae5b88cab1abd27065b88a1f143a27046248f0317f637746e88cdb13222dc45b68a11148e29146eb497592ea2dc250eca1d16e12db65b68b70943f287c5b8ccf516e233c44dd8a53192a30b467a4c95989214a464a8dc0985b31242948c95185a2e3c4c28bb516e2286c00f8c63188e2e044998cb8930b2dc44d38b27189214a44c28c95185a343c6d58f2a971f2dc450d8c47171e3b7468989af176a0ffc00f8c631ed2292c6e28cdf16062a444998c611cf6308a5c7cb8f189214a468989af176a132c64a8b50935f2dc46248529135e32546164a539376294a631cbad18c5294e67a8c491e062fec66d8a5318462d5477b8c5c94a72d545298b61148e3574493815513521d145038991141e29124d4cc47189214a464a8c2d1a26) (ReplayFast.packedGroup 2 0x16462dc460a8b7113562702591cb71164627025b8cb711c0a249c5fd8f3114222cec50e8a490e8a26247534a1d96e2287450f89c11ca233d44ba8b251d522fec3e5896d134e3cc4318893719fa39cc4a983f51f1a04046d18edd1d36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050200004000000480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050200004000000480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,34,58,66,77,103,106,134,153,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b67,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
