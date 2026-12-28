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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 140204444672215)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4276601) (leaf 4555199))) (.fork (.fork (.fork (leaf 4506029) (leaf 112713163448397)) (leaf 70926889394241)) (.fork (leaf 53332287348809) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 990414902064898750246649167888)) (leaf 629)) (.fork (leaf 4571549) (leaf 470624609051))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 673482905652448238364382052360)) (.fork (leaf 123709622493385) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 67627817787491)) (leaf 69827243532351)) (.fork (leaf 57662313) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 33538661785629)) (leaf 139104127393965)) (.fork (leaf 4473315) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140202699514015)) (leaf 134705544077493)) (.fork (leaf 120406926319643) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 5021748)) (.fork (leaf 5014110) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4538849)) (leaf 4522397)) (.fork (leaf 812149115309177476872504115208) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4260113)) (leaf 4473301)) (.fork (leaf 1223161534422098876556561989742) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 112707257475149)) (leaf 124802288115811)) (.fork (leaf 127007083520135) (leaf 4440549))) (.fork (.fork (leaf 4391269) (leaf 57731139264581)) (.fork (leaf 55401045) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 136904835915945)) (leaf 46843117578)) (.fork (leaf 4276565) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4473257)) (leaf 4506085)) (.fork (leaf 4391247) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4374849)) (leaf 95115071070253)) (.fork (leaf 121509793800269) (leaf 43354087511))) (.fork (.fork (leaf 53565813) (leaf 4235779)) (.fork (leaf 827006209981051255601953816590) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66524279136309)) (leaf 44535388905541)) (.fork (leaf 42334217707533) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 99517815234611)) (leaf 69823350956087)) (.fork (leaf 53959077) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 125908377215173)) (leaf 752720740753933180650568089616)) (.fork (leaf 45636067449) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 122) (leaf 43488321625)) (.fork (leaf 4424161) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 140200686117047)) (leaf 53332555767885)) (.fork (leaf 990414902064898750246514917392) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 57285435) (leaf 4489665)) (leaf 4301323)) (.fork (leaf 747768374289135386171611070478) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 99509896421429)) (leaf 990414901474535384244131266576)) (.fork (leaf 58384693) (leaf 62127843418185))) (.fork (.fork (leaf 4424109) (leaf 62129722466349)) (.fork (leaf 141304358985975) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4292989)) (leaf 45501833335)) (.fork (leaf 58203051) (leaf 4227345))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4555255)) (leaf 4456945)) (.fork (leaf 4424105) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4366867)) (leaf 140204578889919)) (.fork (leaf 132503030833297) (leaf 53328528777233))) (.fork (.fork (leaf 138003407790235) (leaf 4325717)) (.fork (leaf 114912724033613) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 577)) (leaf 130304007577645)) (.fork (leaf 99516339658901) (leaf 4522489))) (.fork (.fork (leaf 106115288719541) (leaf 122606218076311)) (.fork (leaf 455456154355) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 34637770743847)) (leaf 123709890928845)) (.fork (leaf 76425118900227) (leaf 38521659407))) (.fork (.fork (leaf 130307497500845) (leaf 138005152948451)) (.fork (leaf 1015176725534081272640691126410) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4522453)) (leaf 140204578857083)) (.fork (leaf 51407077454) (leaf 4374825))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4489631)) (leaf 56138415)) (.fork (leaf 132506789388457) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 1049843277800703140339202981928)) (leaf 67627683438675)) (.fork (leaf 35737416622125) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 450892194535) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4292891)) (leaf 140202833862815)) (.fork (leaf 4440475) (leaf 55990941))) (.fork (.fork (.fork (leaf 42145980485) (leaf 138003542139035)) (leaf 4522465)) (.fork (leaf 138003407855771) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 138005287166179)) (leaf 4571547)) (.fork (leaf 448207512287) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 44964896879) (leaf 66526963769417)) (.fork (leaf 53331750395977) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4325753)) (leaf 4358447)) (.fork (leaf 70927023349823) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4227393) (leaf 54499815)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 68726792429613)) (leaf 931005867666333555936184696888)) (.fork (leaf 123709890896077) (leaf 41743278143))) (.fork (.fork (leaf 4538769) (leaf 1247920940039705221737177612408)) (.fork (leaf 615) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 30239724216359)) (leaf 4276521)) (.fork (leaf 70926889607261) (leaf 4424081))) (.fork (.fork (leaf 140204578889951) (leaf 110510650499207)) (.fork (leaf 66527500755017) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 132506252353737)) (leaf 4571537)) (.fork (leaf 4227417) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4325683) (leaf 66524279119913)) (.fork (leaf 68725718556749) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374835)) (leaf 53332690001951)) (.fork (leaf 53330676293661) (leaf 42414448713))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4309321)) (leaf 74225826193411)) (.fork (leaf 583) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440501)) (leaf 66527500640329)) (.fork (leaf 44535523123217) (leaf 132506252353743))) (.fork (.fork (leaf 95111044505613) (leaf 38655893521)) (.fork (leaf 72019286728707) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 58219437)) (leaf 136904835801289)) (.fork (leaf 1247920940039705221736103870584) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4325659) (leaf 95115071037483)) (leaf 4407803)) (.fork (leaf 101716973658265) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 140203907735783)) (leaf 1049843277800734667185996464168)) (.fork (leaf 52212482138) (leaf 141304358985967))) (.fork (.fork (leaf 135805190037703) (leaf 681)) (.fork (leaf 4456887) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 625)) (leaf 58006419)) (.fork (leaf 4522423) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4489723) (leaf 136904835899561)) (leaf 136903762026697)) (.fork (leaf 140204713140347) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4268551)) (leaf 101717107974313)) (.fork (leaf 136904298930329) (leaf 26941055115281))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 61029808365607)) (.fork (leaf 812149115899509316028228730888) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4522395)) (leaf 121510330736837)) (.fork (leaf 4456839) (leaf 64328208916533))) (.fork (.fork (leaf 139104664330421) (leaf 119311441764553)) (.fork (leaf 121509793341517) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 118207768879239)) (leaf 4424093)) (.fork (leaf 1188499817268455153417153937504) (leaf 140203907735759))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 18144022454295)) (.fork (leaf 4210987) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4489645)) (leaf 98)) (.fork (leaf 4292909) (leaf 4358465))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4292941)) (leaf 132506789159081)) (.fork (leaf 747768376060085868192602570766) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 137996964618331)) (leaf 110512261111943)) (.fork (leaf 4374789) (leaf 136904298930389))) (.fork (.fork (leaf 55530505183301) (leaf 54335955)) (.fork (leaf 4391241) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 851768033450251791294591041560)) (leaf 639)) (.fork (leaf 575) (leaf 4407751))) (.fork (.fork (.fork (leaf 55450203) (leaf 103916265447477)) (leaf 125909315919971)) (.fork (leaf 101716973494325) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 29138736029701) (leaf 56335047))) (.fork (.fork (leaf 136901614280873) (leaf 53002939)) (.fork (leaf 4407759) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4227369)) (leaf 4309253)) (.fork (leaf 461496689413) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1105924)) (leaf 57731273269289)) (.fork (leaf 4424129) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4473303)) (leaf 445254361817)) (.fork (leaf 641) (leaf 24740957921293))) (.fork (.fork (leaf 55531042021381) (leaf 55024167)) (.fork (leaf 4522421) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4571575)) (leaf 4588001)) (.fork (leaf 95115071037453) (leaf 4243813))) (.fork (.fork (leaf 476933612333) (leaf 24740957888517)) (.fork (leaf 1059748007188411278803332268172) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 54843921)) (leaf 61029942616163)) (.fork (leaf 1228113899115946189564484649072) (leaf 29140078338053))) (.fork (.fork (leaf 67626206978075) (leaf 55777923)) (.fork (leaf 57645927) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 97318390276241)) (leaf 98416693764227)) (.fork (leaf 623) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 470893077275) (leaf 51129505521691)) (leaf 140204444672231)) (.fork (leaf 4211023) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 117110136348821)) (leaf 4358529)) (.fork (leaf 113809185431687) (leaf 4456929))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 136905641074869)) (.fork (leaf 732911281978543928618877485064) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 445120127705)) (leaf 136904298930377)) (.fork (leaf 137997233119323) (leaf 442032743119))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4407779)) (leaf 58384669)) (.fork (leaf 136905372803273) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 18144022454287)) (leaf 4391251)) (.fork (leaf 1158785629363652716749034520660) (leaf 125906229502117))) (.fork (.fork (leaf 4440533) (leaf 460288582399)) (.fork (leaf 136905372803303) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 454113813233)) (leaf 87420906365063)) (.fork (leaf 4391295) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 58384681) (leaf 70926889590881)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 140204310323383)) (leaf 136905372803301)) (.fork (leaf 4522497) (leaf 57252663))) (.fork (.fork (leaf 112706183635021) (leaf 4538835)) (.fork (leaf 35737416605737) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 34636696870927)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53332689936415) (leaf 58384765))) (.fork (.fork (leaf 94018647187587) (leaf 141304224751809)) (.fork (leaf 35737953558581) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 70927023824991)) (leaf 112707257376845)) (.fork (leaf 4260169) (leaf 17044242358287))) (.fork (.fork (leaf 56548065) (leaf 99513654485043)) (.fork (leaf 46732801122309) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55630449)) (leaf 70926889607285)) (.fork (leaf 4473317) (leaf 4506023))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4276569)) (leaf 871577492225609516479488393296)) (.fork (leaf 655) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 138005018534011)) (leaf 122608365592731)) (.fork (leaf 56187573) (leaf 463107498759))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55827081)) (.fork (leaf 1104319288879598739917588643902) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 461630923525)) (leaf 4530727)) (.fork (leaf 99515801968661) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 112705378295877)) (leaf 732911280207620468745741565960)) (.fork (leaf 37934560485379) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53332555702301)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709085556881) (leaf 54319569))) (.fork (.fork (leaf 44535523156041) (leaf 26941189365777)) (.fork (leaf 58186665) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4440571)) (leaf 119307280490633)) (.fork (leaf 4489679) (leaf 4571545))) (.fork (.fork (.fork (leaf 54696447) (leaf 123709085573321)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1010224360840251973481320742936)) (leaf 4399639)) (.fork (leaf 4588017) (leaf 84122371432583))) (.fork (.fork (leaf 40132468775) (leaf 172)) (.fork (leaf 139103053652125) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 139104664461493)) (leaf 4391289)) (.fork (leaf 61029808365639) (leaf 95110776053773))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 121510062301261)) (.fork (leaf 131407143526567) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 836910939368709853920291733522)) (leaf 103915996749877)) (.fork (leaf 4292913) (leaf 4440499))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53746059)) (.fork (leaf 52229017165851) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4243741)) (leaf 965653078595662189055595044870)) (.fork (leaf 141304224751841) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 87421711769627)) (leaf 846815668756404478836625424406)) (.fork (leaf 83022322917507) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 121510330736797)) (leaf 461765157637)) (.fork (leaf 4235779) (leaf 58384657))) (.fork (.fork (leaf 47832447049751) (leaf 1168690358751333830316596461656)) (.fork (leaf 940910596906454227163330347068) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 135804116164807)) (leaf 45631544647683)) (.fork (leaf 58384725) (leaf 4587993))) (.fork (.fork (.fork (leaf 56367819) (leaf 841863304062557166928214392852)) (leaf 4268551)) (.fork (leaf 665) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 29139004465157)) (leaf 1054795642494563965795006758954)) (.fork (leaf 631) (leaf 54628696190))) (.fork (.fork (leaf 31339772813353) (leaf 66528440164439)) (.fork (leaf 29140078370853) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 92919001325703)) (leaf 4440573)) (.fork (leaf 55528894341157) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4325757) (leaf 871577492225609516479219892256)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4555201) (leaf 4210947)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555261)) (leaf 53942691)) (.fork (leaf 4374813) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 452771472107)) (.fork (leaf 139100905971885) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1109271653573455062323789299776)) (leaf 87421443301511)) (.fork (leaf 112713566101581) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 52228882915343) (leaf 812149115899509319876720771140)) (.fork (leaf 1228113899115955198964373258352) (leaf 4260151)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 110512261243017)) (leaf 4210991)) (.fork (leaf 931005867408065628105368862776) (leaf 54893079))) (.fork (.fork (leaf 54663675) (leaf 4391243)) (.fork (leaf 137997233119347) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 57990033)) (leaf 58384717)) (.fork (leaf 1252872095844639916863203786938) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4538837) (leaf 66528305913909)) (leaf 85218258313243)) (.fork (leaf 140204578824383) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 55040553)) (leaf 4210999)) (.fork (leaf 57105189) (leaf 4276531))) (.fork (.fork (leaf 48453926946) (leaf 106115691372703)) (.fork (leaf 1129071441495703231432567619656) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 105014032031887)) (leaf 43432789811215)) (.fork (leaf 4473267) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 4588005) (leaf 473711993635)) (leaf 463241732871)) (.fork (leaf 4506001) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53762445)) (leaf 99513654485013)) (.fork (leaf 464449839883) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 136905372803241) (leaf 139103053717709)) (.fork (leaf 54303183) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 447939044063)) (leaf 57088803)) (.fork (leaf 1010214688548219814063071363096) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4243787) (leaf 140200551833759)) (leaf 69827243728959)) (.fork (leaf 56908557) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 141304358904033)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53823291506) (leaf 55417431))) (.fork (.fork (leaf 49796268086) (leaf 48185458718)) (.fork (leaf 24740152582149) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 457335431929)) (leaf 4260161)) (.fork (leaf 140204578660475) (leaf 4456897))) (.fork (.fork (leaf 100616656707719) (leaf 55433817)) (.fork (leaf 473846227747) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 125909316690019)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 440556167885))) (.fork (.fork (leaf 4424177) (leaf 57731139051561)) (.fork (leaf 138005018599603) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4489713)) (leaf 134705812644067)) (.fork (leaf 4571573) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4506097) (leaf 119311441666201)) (leaf 53331750412365)) (.fork (leaf 56628540153895) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 65427854876743)) (leaf 123709622509769)) (.fork (leaf 69823216672815) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4571561) (leaf 827006209390692394298373619726)) (.fork (leaf 54532587) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4260159)) (leaf 4456961)) (.fork (leaf 4292907) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 49259331630)) (leaf 1044890913106887354728030945318)) (.fork (leaf 48933703852101) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4465183)) (leaf 55056939)) (.fork (leaf 4588027) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1010224360840251973481186525208)) (.fork (leaf 54494462076) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4555237)) (leaf 69823350956063)) (.fork (leaf 141304358985951) (leaf 133))) (.fork (.fork (.fork (leaf 4358521) (leaf 7129)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 46173003905)) (leaf 85214231765019)) (.fork (leaf 53332555767837) (leaf 4334095))) (.fork (.fork (leaf 109411004637315) (leaf 742796666782183246296282071052)) (.fork (leaf 141304358772929) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4563499)) (leaf 4522491)) (.fork (leaf 1079557465668652625655670014100) (leaf 4456873))) (.fork (.fork (leaf 43756789853) (leaf 57269049)) (.fork (leaf 635) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 1158785629363652716749034913876)) (leaf 91819355463811)) (.fork (leaf 18143888236565) (leaf 99513654517813))) (.fork (.fork (leaf 120407060602907) (leaf 68725987057741)) (.fork (leaf 464718308107) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53286355050)) (leaf 4440531)) (.fork (leaf 47834058006599) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 57432909)) (leaf 136901614280857)) (.fork (leaf 136901614297269) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 58384737)) (leaf 822024830477183337389646970892)) (.fork (leaf 4407767) (leaf 139104127590573))) (.fork (.fork (leaf 4424185) (leaf 141304358985919)) (.fork (leaf 4309265) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4424089)) (leaf 4342049)) (.fork (leaf 464852542219) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 109410601984131)) (leaf 54680061)) (.fork (leaf 91818818592899) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 57629541)) (leaf 56892171)) (.fork (leaf 4358441) (leaf 113810124955783))) (.fork (.fork (leaf 35738356211743) (leaf 141304358969537)) (.fork (leaf 99517413531813) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 103915728511021)) (leaf 70926620958785)) (.fork (leaf 444985893593) (leaf 4276553))) (.fork (.fork (.fork (leaf 4563499) (leaf 732911281978543932467369508872)) (leaf 123710025162911)) (.fork (leaf 55073325) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 812149115899509319876720754696)) (leaf 58383297)) (.fork (leaf 69827109511271) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 134702591025205) (leaf 58384727)) (.fork (leaf 767577834835439090877182820374) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 827006209981051255601953849414)) (leaf 114912724066449)) (.fork (leaf 117111747322053) (leaf 451160662759))) (.fork (.fork (leaf 70927023808577) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 137997098901595)) (leaf 452368769771)) (.fork (leaf 141303956250817) (leaf 139104933028021))) (.fork (.fork (leaf 123709622493337) (leaf 140202699579551)) (.fork (leaf 99509627953173) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 119311307448473)) (leaf 139103322218701)) (.fork (leaf 851768033450251791294590943256) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 132507057823917)) (leaf 4440493)) (.fork (leaf 101716972740661) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 5021876)) (leaf 4473241)) (.fork (leaf 58022805) (leaf 4260217))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 99513654550581)) (.fork (leaf 4227373) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 140204578889967)) (leaf 120407194820635)) (.fork (leaf 1049843277800734667185862017064) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4456857) (leaf 140204577906811)) (leaf 4309293)) (.fork (leaf 871577492225609516479488393248) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 464584073995)) (leaf 250)) (.fork (leaf 118208171548823) (leaf 66527500509225))) (.fork (.fork (leaf 118208171532423) (leaf 475322802985)) (.fork (leaf 645) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 767577834835439091427274276902)) (leaf 4555181)) (.fork (leaf 647) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 106115288703129)) (leaf 4227357)) (.fork (leaf 4243835) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4211031)) (leaf 653)) (.fork (leaf 4432411) (leaf 4587991))) (.fork (.fork (leaf 57056031) (leaf 117110136316053)) (.fork (leaf 1010224360840251973481320841240) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 56875785)) (leaf 51944013910)) (.fork (leaf 53330676293663) (leaf 4391245))) (.fork (.fork (leaf 99513654485029) (leaf 4243739)) (.fork (leaf 68727329169461) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 633)) (leaf 53332287332425)) (.fork (leaf 132505178595533) (leaf 133606166782051))) (.fork (.fork (leaf 4489697) (leaf 4473289)) (.fork (leaf 132505178546321) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1257824460501553204927940493436)) (leaf 4489643)) (.fork (leaf 4243837) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1228113899115955198962762645616)) (leaf 119309428007063)) (.fork (leaf 70927023611969) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1247920940039705221737177874552)) (leaf 53330676293649)) (.fork (leaf 141304358969569) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4506063)) (.fork (leaf 132507057627309) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 141304224686305)) (leaf 35737953542169)) (.fork (leaf 4530727) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 585)) (leaf 792339655980340863884071403552)) (.fork (leaf 4276533) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 69827109511223)) (leaf 52231030431771)) (.fork (leaf 4325697) (leaf 5014111))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 467805692693)) (.fork (leaf 70926621122649) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 123709085556937)) (leaf 66526426865737)) (.fork (leaf 673482905652448238364382035976) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1188490447982663666200514658400)) (leaf 455590388467)) (.fork (leaf 48856629288) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 86322064891931)) (leaf 114912858317001)) (.fork (leaf 128106594902153) (leaf 4555189))) (.fork (.fork (leaf 4506083) (leaf 4309291)) (.fork (leaf 69825364418591) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 649)) (leaf 448073278175)) (.fork (leaf 4522451) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 48934106603593) (leaf 41877512257)) (.fork (leaf 4424149) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 737863646672391243276268879882)) (leaf 4555235)) (.fork (leaf 4407711) (leaf 66528440148023))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 43085619283)) (.fork (leaf 4407731) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 67626072694811)) (leaf 134702322458677)) (.fork (leaf 92918464454791) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 1129071441495734758279226654792)) (leaf 473980461859)) (.fork (leaf 473577759523) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 23641312026627)) (leaf 4342043)) (.fork (leaf 443643552467) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 139105067229307) (leaf 68725718491165)) (.fork (leaf 4227449) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53331750395921)) (leaf 4325661)) (.fork (leaf 4243795) (leaf 57826173))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4456849)) (leaf 97318390243373)) (.fork (leaf 101715094462601) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4506057)) (leaf 4456953)) (.fork (leaf 70927023825015) (leaf 476665144109))) (.fork (.fork (leaf 66527500754985) (leaf 4342113)) (.fork (leaf 457066963705) (leaf 65427989127267))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 42334217674757)) (leaf 443509318355)) (.fork (leaf 457201197817) (leaf 54483429))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 85218258296859)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 58039191)) (leaf 55958169)) (.fork (leaf 99509359501333) (leaf 141304224751857))) (.fork (.fork (leaf 4407791) (leaf 125907840344261)) (.fork (leaf 68726792233005) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 112706183602251)) (leaf 4358525)) (.fork (leaf 139103322218653) (leaf 70925010083873))) (.fork (.fork (leaf 53926305) (leaf 35737416605713)) (.fork (leaf 123710025162959) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 135805726941411)) (leaf 4456943)) (.fork (leaf 4538777) (leaf 112705109844037))) (.fork (.fork (leaf 4374801) (leaf 136903761928345)) (.fork (leaf 54876693) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1084509830141125496230477217846)) (leaf 57731273482279)) (.fork (leaf 453979579121) (leaf 58384695))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 141303419248833)) (leaf 671)) (.fork (leaf 112711552868493) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 97318389293101)) (leaf 141304224555201)) (.fork (leaf 4325729) (leaf 4342033))) (.fork (.fork (leaf 58384741) (leaf 4555191)) (.fork (leaf 792339658304644129070137081888) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 673482905652448238364382052364)) (leaf 106114751766673)) (.fork (leaf 48051224604) (leaf 44025258081))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 56924943)) (leaf 132505178595473)) (.fork (leaf 4432411) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4588033)) (leaf 42336097181701)) (.fork (leaf 137997098901619) (leaf 4456911))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 698225385127853240133640929290)) (.fork (leaf 4301323) (leaf 4407723))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4358445)) (leaf 56171187)) (.fork (leaf 44535388905489) (leaf 56498907))) (.fork (.fork (.fork (leaf 4260137) (leaf 931005867666333557036501762104)) (leaf 4260129)) (.fork (leaf 4497955) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 106115557138605)) (leaf 66526426882133)) (.fork (leaf 57613155) (leaf 53188935))) (.fork (.fork (leaf 4325685) (leaf 4571563)) (.fork (leaf 35736342732817) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4571571)) (leaf 58384685)) (.fork (leaf 50601672770) (leaf 139105066262651))) (.fork (.fork (leaf 128108608430249) (leaf 132507191877809)) (.fork (leaf 100615985488007) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 58384705)) (leaf 599)) (.fork (leaf 123709622509721) (leaf 51132995575837))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 69827109511255)) (.fork (leaf 4587977) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 104, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127008827564131)) (leaf 35736342749201)) (.fork (leaf 4210971) (leaf 4243789))) (.fork (.fork (.fork (leaf 4292893) (leaf 56515293)) (leaf 34637770743823)) (.fork (leaf 4210975) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4505991)) (leaf 673482905652376172523805573128)) (.fork (leaf 4489725) (leaf 4243757))) (.fork (.fork (leaf 4571585) (leaf 1109271653573446052925511303232)) (.fork (leaf 56631493189671) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70927023808609)) (leaf 4407743)) (.fork (leaf 44) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4555257)) (leaf 56630151028807)) (.fork (leaf 35738356211759) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 47380054034)) (leaf 841863303177095435342177665044)) (.fork (leaf 437334549187) (leaf 55810695))) (.fork (.fork (leaf 140202833862871) (leaf 4522493)) (.fork (leaf 66528440279095) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 130306155323469)) (leaf 4587989)) (.fork (leaf 136905641205941) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 51809779796) (leaf 657)) (leaf 69826438291503)) (.fork (leaf 55530505150469) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 643)) (leaf 56628003282983)) (.fork (leaf 4456905) (leaf 120406925860891))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69825498701855)) (.fork (leaf 124801482793059) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 46734412161093)) (leaf 454248047345)) (.fork (leaf 112707257344069) (leaf 4571551))) (.fork (.fork (leaf 4538779) (leaf 56351433)) (.fork (leaf 4243763) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 437468783299)) (leaf 1163737994057491022557568221270)) (.fork (leaf 58399683) (leaf 132506252353681))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 56711925)) (.fork (leaf 48934106603603) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e0e4368ae0970316545704b7f847e2b825bec6eb15c12dee57083bd0b592de6570809b0b5929c65388ae096ef142c5704b75838a2b825b9c35915c12dc60158ae096df24ec5704b6d8c962b825b5c30b15c12da63d48ae096cf12e45704b6582e22b825b1c27315c12d86570871b15c52d7e570841715c52d7657080df15c52d6e57087dd15c52d6657084ed15c52d5e57081ab15c52d56570834515c52d4e570801715c52d46570894515c52d3e57086d50b592d3657083cb0b592d2e44a8ae0969316ec5704b4784e22b825a2c67915c52d0e1bd8ae2968301245714b3f92062b8a59ec61d15c52cee1718ae296732b8c018825e9397272c5714b3795c6194412f4b358bd22b8a599c75115c52cc62238ae2965f043c5714b2d90222b8a595c1dd15c52ca61ba8ae2964f2b8432d8ae2964b2b8418d8ae296471ed45714b2195c6130c5704b1f95c605ec5704b1d95c6166c5704b1b95c61bcc5704b1995c20fac5714b1795c623445704b1595c617d45704b1395c60adc5704b1195c624445704b0f95c608f412f4b0d95c61b9412f49a7934e2b8a585cae3049a2b82584c3f515c52c1e05f8ae2960b23745714b03858a2b8a580c63303792bfe45f85e701912bf62f284b70a121b1411287f7027e1e9c40d83d700f52bee3a5826e95e7005457cc32f09352b5e56b8ad3126600d428b829b054608c40b2863d15b52a1e40585ff09962bdc543853307ca2be4569893315ae2a1c541823102ca2bc431e82d915b60fcc15183230a2e090408a815115e52be614d836313ae0a8a579c5c715e52bde541857315eb1c9c579c9d506d52bc656989331412281411881650c7a2b62577c8710b320942576cad3126608c40b2863d15bd2bae2f68ae983c22ba4575896312492bae5108a2308c2237c2e282df0d5d2ba64b2892495cf0a6c1b183e495cb168c4c0824e95c3226c5704ae38b822b8636383c095bf2abc5598add87a6280436e4adb9406281c56cc3d3155a1b7256bc8b715ab2164569c93305fd2b4632084da959f0c0c26d4acd8f42136a565c4b109b52b260b484da958f216c26d4ac58b16136a561c23309b52b0636c84da957f0f4426d4abd8072136a55dc61109b52ae610184da956f136c4468190956b136c13181909567136c20481909563136c3e98190955f136c0cb8190955b136c19c81909557136c1f187069553136c0598706954f136c4648706954b136c2f88706954715042d64aa183e216b254fc68b0b592a761c385ac953701742d64a99923616b254bc1d90e0d2a561b68706952723dc3834a918c2a1c1a547c7770e0d2a3638a87069517104c3834a898cce1c1a543c7070f861012542c7070df61012541c70711c61012540c7070c0e101253fc7070eca101253ec4db0362033a53dc4db0692033a53cc4db0036033a53bc4db1292033a53ac7070e1e0cd2539c70701b20cd2538c8af0b5929be15885ac94db1d642d64a6b889e16b2534c1170b59299e40a85ac94cb14d42d64a6386ca16b2530c5ad006e097a52fc5ad0ede097a52ec5ad08e2097a52dc5ad026e097a52cc5ad1056097a52bc5ad0aae097a52ac48d019d294e42180ce94a315c40674a4f87e2033a526c0cf05821f32525c0cf08b61f32524c0cf03e61f32523c0cf123a1f32522c0cf0e2e0cd2521c0cf082a0cd2520c6530b5928fe18785ac947b1eb42d64a3b866a05d40674a3981ce0cd251bc7e7066928d62798334946706cc19a4a3186960cd2517c01d066928b64a583349457197c19a4a29863a0cd2513c7b70669289619a80570001288e19a86270001288619a82f10001287e2208190943b148c0c84a1b807a064250cc8f50321285e16b8190942b09a40c84a13881a0642508c19112b6136a507c1910cde136a506c32d0321282e0c8888509b528260c8825509b5281e0c883fd09b528160c888eb09b5280e0c882cf09b528060c8876d09b527fe0c88781080927f60c88489080927ee0c88841080927e61db825e93ef024412f49f59152097a4f9c5d104bd27c61cf840493df01e420249ed912610124f5c5b9080927a6136840493cf1c4420249e5881e10124f1c0db080927863eb840493bf139420249dd8b4210124edc405103e1c1a4ecc4050a8a1c1a4ebc40509421c1a4eac405077e1c1a4e9c19102321f324e8c191102e1f324e7c1910a6e1f324e6c19103ca1f324e5c94104bd27262bb825e938f1ae412f49c5876a097a4e1c5cd04bd2706144825e937f1cb412f49bd84be01d42d649bb84be223c2d649b98b66097a4dbc25f04ca16b24dac25f01a616b24d9c25f09c216b24d8c25f033216b24d7c25f001216b24d6c25f12b216b24d5c25f0cda16b24d4c25f018a16b24d3c3dd04bd269626387cc934705f43e649a190ea1f324cfc6f50f9926761f687cc933702e43e6499991aa1f324cbc5f90f99265648a87cc932718a43e6499185e61f324c7c7cd0d7e033a4c6c7cd011e033a4c5c7cd114e033a4c4c5cf0f99261e3e68503019d26163e68937019d260e3e687a3019d26063e684b3019d25fe3e6845d000125f63e68125000125ee0a3825e92f320dc12f49778aca097a4bac21104bd25ce352825e92e30e8c12f496f800201fc3e6496d8002225c3e6496b869a00024b4c0010a320cd24b3c1cf0001259600083990669258e00080710669) (q (ReplayFast.packedGroup 6 0x2f2e5388b990f7d2bc65058af117960a8a5e1c06b16361e5a569cab5156208c45698bc315b933ee5c581090e421e3a619c0dd186533e661487d899ef11341a14bd797ae1f2a67ac77f17e533ce2008b57110d26965cc8b37133a26942a34cf197261dfc6774b3197322cdc3f48b310a8d33be5a687cb17ae2bba634cc6903a933b641a871299d708c42ed4ce982de1e744444ce794e2167c09387be99cb0aec4aa8a88989b29c41d9879103012a1e19787c895f70b6457681f502ba0a34014858d101a2bec36f8a871899338e5568ab315cf0f4c57382a299c3258c5d04cdf87161acc1634c15982a1f2266ec26b199a245c657cc670f1932ae5cc8a71121e32ac6574cdb87ee119a66ccc130019335e21b8bc10b45335657c895099a7009c2db8916990b27546424cad973229c4247841b195933462a88260994305bc6504c6590162adc2998c6507c931561fb8c55064d333e1a780a898cb2ad46324ccd9692206c2e94c6598ca280450186dd05462f0c61cc36304620a6a632cc651871332e40d8c4499932d0c4ae4cc788720f342c4879f15b933163ad88ac99871b140794cc1853a002c5064cbf8fde132a65eca7117321efa65dc5b7194932e65d4895c996f13140cf4cb588fe1c4a659cbbb0da532c62bf87310411317e62f880a995f243c2514cad894632ae5fa859e99531f6438c84d2994f02941e98ad30bb532965bf86471831328e3538b6299430a8402c4c9f8a420cbc0574c9d88721b7464dc79f07992b7e25582310536195c1b1843905460f342c4879f15bd32162118c2d0ae60dac5408c8499032f1c2b98423064617fc1f984cb05b21fbc64086b498f32ea463c4c2989d630a2613c189184d30964118c2495af2b5c00f4aeb84562baa576caed049530b661685c698f731ec4014c999196250c1514bff97fe1a8c2938a2504dd325e001844d0ce1325613785270d45324e5528aa905a932465bd8aa3170a201c5fd829f191f0cbc2904c8d96e629942e987cb19171e34644c44d000528665d9864d1432071a643c3c5069e0e42642c2a310160d8c62f4c8398e63112640cab1156e0f4c151880b0b121a0421c8943119531fe3d383d698b7316c3504c7d893a1cc263dc6dd0f3e1b5a63cc9fb13fa001263bc12b066d31d65a48b87012e0b5447c8c73974e29125ffcbff15d531c619785fa98cb281c5588ab507a61b74632880a95b712ac1e685890f3e2b6a56cc439079a16243cf8ad898332d3c60c4ba197421a22635c89118d5318e19788a4978f2f1c1518aaf101614cc63183d298df0a5c32a4c39956e30e41514c6d893a10ba635cb4f170e1e9460c4c698e821a52624c649189130066008aea98cf091c46b4c65978614cc631c58907ca10e432b4c618d021ad262fc3e50a652ff65fe888298bb2dec4034c5b8e8214c2600cbf318020c9a5f9cb4d17e531661a7828a98af019c2c24c55825a314e033885495c72e545714ae191b6247a571c3ab0d562b8c08d8ae098a32eac0e94aed929e2b5e1418c2d82a230b4120803515ae2bb414d4c45814e1e9c62287f6989f192436f4c3d987a1612626c6490712312e2bf842e95eb2bd43de803e989308dc03d4ad586c62b540524c4790e61d5a622c57f109a10bc09f8649188208dc135807a988713143164c4191e62d843094c3f8dfa1d9a61ec0670fb204b438c84d307ed30ee1fb812d00cd30e655883d315cf202c5698ae70a652ffe5ff822a94eb2dec53881e6948b291453a8a7b1552066a61bc0ed10f530d657c81fa9867220c618c6cd0186152c4944c2f8e4e132a616c115101530ae0e88a62983301f448b8c190d4130a62d28c2791ca07f4612c63707862baa611c13f00f621341eb87f70f4d30862628192983f2c345c98b2f183b24ac4f2854c98372e4c25f8b2f0a9930663a082be982f2e7c267855f0d8130561978812982711340894bf1947e2fc2608cb4d0319303e3ec81a30e321f1a606ca0f0739302e26c8a2b04b530260af8999044d301e36687d9125203742a58883018530165108460980714b4371824e980308ac5ffc9290a96030c4418bfd81ba1f625ebcbd712c12fee5d4826b10362d2409d4bf997da204a5fbc0a9069e0cc25fac33d025620825f9cb730f952fc6305818697c32f843aa4bef960a26bc4bd89cb1316155403780f503da1c8c5804bed865e25825f5c74111892fa6089844d0a912f9e0dc87ed11a61a542514be5869e0f125f1c87306792f86462874112ad2f7e26284e897bb0afc5edc74103a92f660ea874109ad2f5e197801497ab0d0c226800c97a70cbc4a84bd1918614b25e7cae9097a10dc0c14aeb83061ff40bb8aea95eb15cc57a4bcd87a60a8c5698bcb85360d8a5e4cbc30db92f1e118829b06c60f94299880a978b10e42c483d2978724cc31e4ad395a6059256acad501412f063d78aea95d302b45744bbf813e22ca5dec5d905212eee39a8430977303e43fc4bb78a1e07225dac35d005d2ece49f864e97630c343d54baf897605ca5d6c8670b212eae11d86e097530f6c0554ba7917e179a5d2c2a50e9d2e8e222810c97430dcc0214b9f91f618625cec2dd0ef52e6e2408148973320e42b34b97842a1aa25cac3a901092e4e07187e0972313bc0d64b8f928e19625c6c3190f652e2e4388598971309143784b8789822b825c2c17915c1) (ReplayFast.packedGroup 6 0x1252743c8b102653a1645886049d0722c41654e8189c6084c5b14e7f89c61cfc5314ddd89c619fc6ee4a4f89c613245274e7d89c6219273dc34f0ab22ae273cc34f05ce377273bc34f0e3e36aa73ac34f036d39ce1a780d49ce30d3c3224e6f869e117a6bcc5e1063e35e2736c5e1043e26224b3c5e10e7a259a735c5e1117539a62f083149ccf17843804e658bc2120a731c5e109f928362ae833b141939862ae80191645397e2ae857b131139762ae82071819396e2ae881d1a3d39662ae87f11601395e2ae870a9cab157412b4e538aba187a68dc55d0245301646f86031a363012728c741105a2ae2727c74100262a22726c74111322d8a725c7410a36298a724c7410492293a723c741081535c611a8d709c8b1dd46064e4390623032720c13d181938fe33a8c0c9c7b035c5064e3b835e2c8a71cc2d1164538de10289b89c6b0e6c4dc4e3388de26e2718c11f1a3d38be22b8d1e9c5b1d7468f4e2b8a76347a714c5551a3d389e42489889c4b05644c44e23892e2622710c7291601387e0378b009c3b04e455c4e1b85a62ae270cc4731571385e3ed8a889c2b0e945b14e13900a298a708c9091bb9383e0bf8a4e9c1b21e45274e0b84f236aa704c7b11195381e48586b49c0b06ec43d4e038f4e029a680c6fd05912bae4948aea9a2b34546804cad976632b2695cbb31a55334e5cf8cd2998b2e3c6624c17839a305a6a7cb3f1a9d32ee5cf89d9154232ea604cb8b181138065d98926999b2e3c6664cc9975233226ffcbab0a3937f65d480049bf72ee44834df9977219f26fbcbb90c4137d65dc837c9be72efc0f34df1976601926f7cbb305f12e8e5d187389bdb2e8c3ff4deb971613426f4cb8b1101379e5c587c49bcb26ec2484de3975a21126f0cbad0435377e5d68152972b2e540854ddd931a1e126edcb8b0f1d37665ca880e9baf2e542944dd5977a12a26e9cba908e937465bc81b89b9f2ef43814dcd97521dca6e5cba9027537265d482d49b8f2ecc31a4dc597661e4a6e1cb8f077537065c780969b7f2ecc2514dbd9766249a6ddcbab09fd36e65d580f09b6f2eac0e04db5973e0e0a6d9cb9f122d36c65cf81ee9b5f2e7c02c4dad971e174a6d5c969083936a65de892e9b4f2e540a54da5977a16a26d1cbbd019536865d6859c9b3f2ecc49e4d9d9766071a6cdcbb30a1936665d9835a9b2f2ea40ca4d95977a0bf26c9cbbd0c7536465cf80929b1f2e7c1dc4d8d973e22aa6c5cb9f044136265d183e09b0f2ecc3264d85976600b26c1cb8b044d36065cf857c9aff2e7c3604d7d93b21f026bdcb8b109d35e64c687b89aef2e2c24f4d75971616026b9cb8b02bd35c650887429adf2e8c2c94d6d974621aa6b5cba30dd135a65a7807c9acf2e7c3434d65977201326b1cb8b030d352e59b8d4a9a5b29c46964c5b9732316a6b0c9c71839347e4e58d1e95b72e4c56d4cbd96de32f2673cb9919cd29d65df8a74983f271c60f4bf397262fca649cba9192531065d48c4099e72ef46794d5f971e3472580cb0d1601303659c8c0c97872ef45e14d5d97521f4459084de9ab726fc25f8cfc99eb299c67a4c8193ae32026accba9139a27441948b0909bd355e5388b6f1a5935565dc82e49aa704fc42687f69aa311342c34d4f975221fc213895c9a9b283c5bd81d50a421d041978663053e34b452e88069a972e6403182290a8d3526537860b147e2bba69bcc330d46149c69b4bd397a61f22598c7fb13822cc26a3c47b0fee1a343624a3b8cd2255c1a787410f9e146c5318a3b135213726a2ca3b09b92b7653687a517722a844ec8b8302aa2b72602c5c5180a258c4924d3d80520a34569c15d190b07d4576caed017a0c8c642829b15a6108c69e8572985330a43ec4d4386460fca619c7d918662f3a6a0c62f1a7f026457dc50919f312dc2f28d399a720e8467c4af7828a34ee69d8af7178e2bea69ecbc705b134ee6328af69a730dc4512826e95bf195c56f84389a6f28941374d3592c62492699cb95052620ea698c9bf1726269c4348b2b0a9934be5de82589a5b2e642cf4d2b8e42215c0164c8593ae32125ebcb93169a2e2c5eb87c49a5316f41954d27936e26cc09a806f161a307458c8b00978f282c5048a05178d34964b289630c620a7410f89889a472e5441d4ae5977e1af2574cae9049d2f065c782229a2b27645868b1b1a29316e59b80fb138207e256ec13115ba316c1724c01977a12a44f0863a97ff289413785270d462ffc600883d064d2f3e0c18a4b149210dc5e78bc115c9309e06e8c269a432ef45908b19125d29165d387d51489311e62381a89a3f262c0f64d1d8d862d5445649f393a627344f984cf0915346e47f856a9a33209c56e86a10e8216dc68bc2bf19fd34563e08b1903422c0425682849a2722e434f89b89a232094234829d079e087c3b181f900c6266c4c989889a1f15442344d0d88d215443b14d0b8ec2247a684c6c50fed2b6e4d381fe95ab2b541514cf5972633d257bc57308460c8c05e81f502ba0a34014858d101a1d2c36f826f0c922bdc21784cb0afe17fc1c44bc7978e338c5e44adf95b62b7a683c6b307153416293820e9a0724a43664d0193b22e4c586892b025e22e43f8866516022c843e04c3b9876161267fcb9f122e28b429e4c1d9726269c60e4cfd9726269c0eb8b3503fd2b765a785b700f9))) (q (q (ReplayFast.packedGroup 6 0x3e8669d8ca89f3f292c73d4f9d96222aac197824301693e6e6d18c151aa93e662ff89d5185a30bc63285729f2f0aac5e44be196e6085c53382cd147e2adc5128cef15de1e745188957002a393c5f68be1151a3b3a5f0cb8b14fa29dc5508a3f059a2f843e24f9598fe34242ff8ae1071234dc6258c489f2725c44a68c089bc332e46fe8de107fe0ba47338ba69bc332e46fe83ff1bc13e465e08f8f95f23bda7c6cc6f15d13e2e278882704d636c4620874518e5308e7618cd7148e2ba269ccd390022133c6114afd95fa34e2645cc8b17813e2664c8c609f0f3424661810518fd3e165a18f629f071d6c0f58f819aa631fa7bfc5bf1b313df65978ee29ef73c640448d129ef329047864f779d8a300a7bace030022354a7b9cb7518153dc666b8ec313022ba27b7c965124935066858d411a12380c69b4f6d91de27e42f984871c7e2c6c7744c0d8b2e30327b5c9791612387a7b4c86915c5331e2558cc69ecf2f145038bc89ecb275467c4f639bfa33241ff8ba69ec32ff46184f5b98c23d6a7afc8ef09563a445e28ceb004a2cec7224f5d93aa30ba7adc9d5186d3d667968c609eaf2a046308c369e5b3cb45058a09140a382464c8aaf156631ea7aacb8700ee13c46e54f53939a273c6ce86771b353d464c38cd7130a291c7618ae89e9f289464a4f4d968e36b27a5ca251c9d3d067a08bcc9e9326145748987144a313c637856318793d1e4e689cf1b0a36745df842b175a3d145bf8da29e8b28245028f4399d6329c7a0caad17913cbe7978c6e980b288c6024f3f9aba31b279ecaa114753cee21a847d1e73379c79bcaf3178133c65a38a6714822fcc67886731e6b15b47864f3394822de45508a3b1462379a798cb6d1da53cbe7628a4718053a1e2e489cd139e366c2eb828f1d0e3ad45e189ed1b013cb65048a0509562b6263acba9171e31d266ecb9f103633725f3c98b16f22f9a646cb93169a323260cc9d9173e3062677ca67172633ba68ccaa113b23462655ca6d176632aa652cb9f13b23292635c9d9153231aa678ca6716e633c2795cb3717320d7c2a34ca1890a2e7c6504d7d961e1acc0078d7c9e5326a435985a711cd3c9e58885510d06189262eca0f025622f462e4f25889a1c246a24f239622030440c86249e432aac271886f016937464c584e30502374278fcaab069e0f9c05a4f1d869e1f3c6a24f1b9622178402986249e3326a42f083f911cd3c5e587855d0cca35f278acb110aba0dfc3124f13941e1d0421e8c5c9e232aac3a086ed01693c3e3a080d11a893c364c587410fda3742785cb0f034235f2784cb0f031e35f2783cb1103d21892782c9a904a6239a781ca0f053e3172780ca0f0146317277fca0f0bbe317277ec4071a893bee4c584f91ba13be64c587251ba13bde4c580eb1ba13bd64c584211ba134765c786ad08fa34724f9c6d112f227ca674cb4d172612146744c4d9732313260dc9a7138a306a648ca0f0b863242659caa719653bce5538bbb02c129ce5ce8a7302d93bc64d38b9307293bbe4d38b930d2d2e864e98ba09ddb2e5c3644eeb966e2e643494ee9966e2e640314ee7966e2e641c74ee5934e2e4c4954ee3934e2e4c2a64ee1966e2e640fc4edf966e2e642a34edd973229c42664edb973229c443e4ed9972e0e3276bcb970d213b565cc8a7103012ede5db83209da72d345c987ca98232e4c6084ed1969a2e4c4444c0b97262d346054ecf97262d3412d4ecd97262d3426c4bf194de2e2c5f84ba7974e25fc4764aff92fe2bfa670c9d319c135a64ec812b106635a2765c9d9089a15846b44ec993b20cbc1068d6895d727643a086a11ad134064ec81431ad12bde3ec81a315ee16f43354c278fb2309c0d14d298fb22bdc6944c5392a60c9c6808c5299b7254c1938cdb15d5315e4a98d0118ad340e4a98cdb1a0530964a980c3184930fe1938c3f07261292763c32715d6030c2a54c6f830631bc2d14cd799ae060a762c183052e0c42761c183086e12f261ccc39054534161518317055d350e1b5803f0e4e1ef2616c36b05b230b46a14cf986d600fc6168660985f30bc1b54c37986e0daa69fc2d908f634fc46d805e95af0b6401f8ad707e531f616c84231a852b8657082d89a83350416182d8990b04fc1048c8518f92bee57d8225027d31b609f8c8518d92b4e56985d50411330e1048cc319f134f6137807b1a7a218c0834c2984de1c4c6828c28989f09bc62781069d830f4c05285890e7531ee63d83d29937029436e8c9b0e7533ae67580a495db2bb42a1847a9d7f1a3423d4c7f80f631fc69c4c6198c2202a75ec80b009e022a75dc03f0846198265ac03f0fde1ef269dcd3b196926e6359855b13712c06359842516013ae6359875e9d6f1acc0254eb58d662462759c6b30ed12c8e2a8834716453ac62a880ef16013abe2a882009d5b15444864eab8aa218aa55cc12b0ee22ae2544c12b09ce2a22651c12b1945298e095843b14c53aa6095895e9d4f04ac4984ea582561802751c12b0b1d3a8622681a715113a7e226810114c536ae226889f1b553a7622680e89d3711343064e99865e0d045444b63865e02045b14e97865e1c3274ac0c10fc62c8a4c4c0c10f16262268fc0c1057a347a749c0c1050a2c02748c0c111c13a3e06086089d1b03040fb4e8b916220bc4dc4c0d916211dc6064e899162) (ReplayFast.packedGroup 6 0x39cc6e98a451b95437e4e38f92a1bb195c62f50db96da302a66cccd91bf5435659590d4a0472824502902294c72de45a38a4114c5436620d900ea0372d1c80d50d78e3a3be266cccd91db943564348adaa1a73a4404e50d1843209ec7c650cf883e0ebc7c650cd9736387a6bcc7210d62397a5c6cb4902121cdc5c68dc102ae3afc0ce84191af12e365c688f91af2106475f4c8d96922e3c0f58c8ca0bb270c82e50c79386292c5248d090bfe0e245d290bb1812431c862505593862e942539054a19712fc2928eeea1931c84863c6b11f19431655a8ab1198e419e6858cb5156e31844eb8c989e570d7c8338f2a9a1b37f45938b45186e2a842db80271a01429e8538677137e0d7c6988d0d1dc1326e5058f2d19363d5c6824d5996123562861c3531c3d43065d68d0907120c0427d8ebf1aa623e454bcb491b8129ce520871d20272d1c8098ef69cef2f4485f8985130232a45708c3b149631ba738ce71199e39dc6eb8a9714e5326e2558a09140a326c5568ec0a17f42fc5708987195230ec79750bf949230f47bb4cd3890a334c6508f4aa17b1e646c18d9d1d1a02726acc3291ab23a4c03950bb974a1e5482a4f2f9e5e2f4285cc1db0a5639e285bd06115c2301c5e750b588ca36fa7f6c9c312e23fb2856cb6d215942ce56f8c5ea16324e46058c211a0127ee4fd89ff164542b68568f30a15f3b4c856c2a71d993e2e1c08f8aa157372c3ea8dd2a15329045a5889d1e1942868508de6a14f2cbc4df8d311a1a3caa852ca3f059a2bba851ca3f1ec6428667b8b6f213f00345e5509d978a00946754f6388d62bba6d3c81b04d633fa688caa10b6e35a284dc507146e36ba7b7cb09165e34d47b78f6120c2270459b832921362da4613835f10d234c4412812f1a1e39947338e6d1cae39643b18c791a2241e44cb8da715c62c5450b8f631981426e5978b471e9a2f045d68b8d0c2e309c1af88691a6220940978e651cae369c58a8cb8a133357c51b8db0a12f28a46e1508b93023254845509594820eb45518a6394c63be2840cb092101424e66a8bc09e232c447884e15954a2aac70a5039953a40e282dca410e3a209c82d4f619ec241aa848cc0720d5423e5e88f611d85423641e8bf2a117301c66b508997fa3b1a843cb09210b0ca470f5083969207ac6d650818652396283fca9d05f6355282ec74d20b941f66878060a0f705ac64e507996523caa70ece1d1eaf27547ab5077826a387c7728b9b176a36ca836cb0920d941d66e282a91b8d41ce5708bb1022214ac6618d3f0e9a0a641058d6ea0e32b7c12e865718f232e46648b3f194e2abc56a4e3993f627fc71c506f82d62f22836c3291cb204bc60e506b9d862ba2817cb73205d41a676f90678cee3b82832c6ad1a3a2bcc6f35063992a30145e88bfd18623b0a602cf6f180941866038f50a0bf32545fe505d853235ca7b5c0111ed5416e5d9875b168e2f9a82cc9c3174a1a6482a50579aaa2ed46c650559962414e3a68d729e131d1c4fb8f08a0a30acc714504f88ca37ba826ce9f1e4b26a4792504b8efe3b3a824cc431999411e2f98b3b126a3972822c9bf0a4a2b6a68ac5e31a29410e6a98e02a0833c344ab503f966a1b6c772503d94da34b46738155198d40ee5808e2ea06729b45b68505206634b281cc1310a0a355281bc5c910be367a81acda7181d40ce66c8d54a0633c3415f5009a012355a817c77f17ad40b653b8a791bdd2fe65fc8d54a05725ec4e08ee91dce2c6c58c80fb1a3e38ac660902993f23912813cd49188f311c6aa4c0d8b2e25ec58d8b19181a38b2812c8a3108e331a811c8a3108e3f127d5c9f91f5540863bf8cf0a03f27e47af4f4198720c1c2808f40a03b27145978d4aa0371c745208be6a03330e40aa808d1fa9405e61c85cb0aea3f5280ac2751b09404e57c8f4ca0232a6c807cb7d1e2540366e8843ea0173aa4697500997c63be2803c74d1af538fe2f989f9126a2cec71f500597be11927ffcfff18713fbe7f78c0ea00736fc62e8820a003208454d8b7d18b93f9e4bd8fe69fff211c4518fd49ffb21fc6644ffb959237127fbcff718713fe665b8dd116aa34b27fbc3b3091e3f527fac4491b893fce6338db09fe32db46964fef9a6231527f6c1091bb53fae046815505d63f427f4c1291d0a175c6cf8d870b7e17cc6604fe7960e1bbc7144fe588a232e27f1c81b1aa53f8665b8edc9fbf25e47dc4fdd9f4230ea64fcc9f188135de58c8e1e9aeb35d44d88d769fb70fa45a18e3e9fb327e471f4fd79dd227146548c549f9723bc55a8ab11f8e3f2a7eacfcf17993f4e63789811eed3f466538ceb1f9f28045e44fcd92f623347144fcb9f963b9c77589b1163223347144fcb9f8e222c477897b119a38a46c28b211632287c7748bc913663eac5e24fc993821fec7734fc78a020c1c7e2cbc917893f0e09a8d0f15b21d8c7744bdd97ba36c27e0c97518113dee4508f7a95b312ac280830715b13efe26b8da29f7b00447b54fbb96063ee26a2c9c3021235ea73fce7f1352138c2d78d449f73133c70f4f1f96223c7a7adcf0d12ae379a541ca831eb53ede4ea8c2e9f6b2a8403b8eca9f6713c43ca8df09f63275c67185729f5f2f1c2b94fad85c20ec46f84fab8be6140471f4fa995023e627d3c985130e31bc5744fa5964a2dbc5b48fa115ee27047d1c35f1dc1)) (q (ReplayFast.packedGroup 6 0x2c647584c458c2e2dbc7018d531692312c624814d103637040ad8bdb188944a68948ce3180a249464a8f611a6e4184570910321d22ff461850e996de34dc570892519ae43a487d8b6f1482270c4bc90e7178e30247ca8ba5036a03f40a68f8721ca2c2487e50e9a1122d3441e8a6521d1440e61491012112440c8865129992a446258bcb17183932861f78daf1942009c70b512790ae35ea892cc8919d2302c0138ea0a247444c0978d30a2432f2c88fc00d12a232246748c0b004e3a6268ac4cf12f227dc68a511d992a4462806ca41168e22748068bfaa23704a41638f19137144665fe8c24a22f290487e51159242444c6668afaa22725e40088b091cb1414e4e180fd20a544466668caf995e36c2887cc0b004e2bd2886d061221a25e434789211d0a396458c91071a4944367f68cd717fa30c2885c75b14e53fb620f8feca213413477a510793861fec882c41f1dbd440e41e8b731482133c0088afd15f62274809510199be335c5fe8c3099bf2cbc4e187fb083e3b7c66f8feca1ff43fc59789c30ff6107c86f8cdf1dbd43fe66b8bfd1861277e4bc8e2113be22c421449df9d0612fc01189df1ddd43f657d8afd16bd43960a68a41168e25e47108b011d0616c46988c270c2e2f043c6815b18ce42a47868afb05c236c46b38bad176a32e458d8ee4a1cf1a3c4908e831cb22c646b050fb96de290426780111f2a2bec57e814d16bd338e64a908e9c73133c58050dd9b96374c2bc8c72a05f325484750f38ce62fb46448e151ca22a8c7258efd93523bf2875c69d12f638a43dd8d82978f25d41178c089427284c5e38c6515c2342470190eb192a2ff46188ec317a242cc8798c05086a1ab451f8ab3205e284c5e38c6515c2342470190eb192a2ff46188ec317a242cc8798c0514de34247018c9517fa30c421a86ad147e2494523906b160a272c859825d161a379c83281a9175a2f8c86e8e3919c6165c87d8b5116a62a7451d50fb9e762d2457d8011199140be7638b4d16e6299c8178f3b1bce1e745ac86691e7a3392879cc31148e41ac23e90f31849284e5e38c6515c2342470190eb192a2ff46188ec317a22acc8458ae916f229045099089169a2dcc41e90fb178e31945708d091c0632545fe8c25178e31945708d091c063254509908914d2270c5e38c6515c2342470190eb192a2ff46188ec31426422441e8b73169a422c5748a41168e2de466b90b311de439c023904d0f1a00345e08d3f0c2e30a48728c26a1f730145338cf121ce1e7479980471cfe385a87cc0fd088635ea872c41f20f1284e5e38c6515c2342470190eb192a2ff46188ec321162ba45e88a1317fa42cc8728c249427301435690f7184a34247018c9517fa30c47618925216604d48458ae90d5a3da46148bfd18623b0c4928b0d216626fc59b8c5f19ae2cbc47787fb1dbe09ec7708ae90d5a290412e8ab3171e2f1c71c8ce3142a00945098ad50c1635245bb90f1002a227457c8afb00223dbc6f050f7968e29ac87a8d3e9ed32d1c5848afb1a6242a4613815b21c32da48704d3f96de339a87aca41001a198c67b8f0d20db15b457750eb978e31945708d091c0632545fe90eb1849376e6ed89a11dbd43b65d685f719722cfc7e850eb978e31945708d091c0632545fe8c311d862f4485990eb148e11f483590f3180a29bc8758bc718ca2b846848e03192a2ff46188ec317a242cc23e8a4720d643cc60284350d5a28fc6f3801515f243b45e38c6515c234247018c9517fa30c47618bd121d642cc23e8a4720d643cc60284350d5a28fc6f381a917c6005457c9065175a24945828979137e43748368b5116a62a7451d506da0da2f02876cec7169a2dcc5e08b59153a28ea836cb4915f6317c377906d002241c42fb8f94a1bb32545958b2f184e30a42c18cbca1e72f1c6328ae1124a2c144bc869d13863dac70f8fb915fa2e6c4a68f951ae605343a68d5f19863e1c7f9c78d094e3fca875cbc718ca2b846848e03192a2ff46188ec317a2422c57490eb180a1ab48798bc718ca2b846848e03192a2ff46188ec317a243ac6028a6f137e2f1c6328ae11a12380c64a8bfd18623b0c8458ae917a243ac60290dd168e335c85988ef21da2f1c6328ae10d5a2d1c49290b3026a2dbc7b58d3115f6309c854861702b62f02876cc290ff62cbc76f8ee1132e2efc77c90ed137e2f1c6328ae10d5a29045a38925216604d487a8bc718ca1ab4859860f1ec6005457c8bc11b5a23e430b85f71a7e309c7e886e71ed143d67ca903f1ed63f448718afaa1e742245a68b7314ce43a27b3ca031ecd43c63568b471dea3c3467b815b1bd643be5178bc0a1db2ddc7e8816b004a3f125afc89d20253be65208aa3075a425477c8b5f18b943ae5e38c6515c234247018c95216643948448a69178e31945708d091c0632545fe8c311d8642cc8729089107a2dcc5a6908b15d243a65208b4716f2425487380471cfe386c8268e14a1cf2d1c77c8f0d18ee056c5ff8a351781298e5208b470ada20fc77a8f2514c542565208b79075a42547928ef4a1cb2ff46188cd70d3a2f1c6328ae1124a270c7c98979026a2e3c7b58e1f181234c457d8b19174a08bc6138ee51f2a2da45da814d19b9438e44e811d2025428e5b786ad21463d8c33480151cde2be476c90e18c2e2f02522c41f1a8939ce4ab8bdb0cd2) (ReplayFast.packedGroup 6 0x1d6c6de854908ca33dc6218deb145e3742709ca3f1c25428e51f8a6b14e21ab48518f6316ba2a7451d50a7a1ce34c2802cdbd200a3bf2709ce13214e28c46f3502d9c7a17cc8144e39960625e471c50a796da29c45a68669002a3cf45f68ce50f3a3b4a84ad095196135ae5c482951962144c13a901510ee17cc6b5812118f5431e8638c95223131165b08f0c9f1332d46228f88a18f44a464a9061218e32547b091291a6e41845708a1319c6429c84450c79f2a29bc76b4eab85c236c279ac3070a0231ea80ac51320293bce5978edf058e3acc60e4ed7992a3d8451e86ad1a6e41845708ea718523b5c5a38a3d0d5a3bcc79a8b5314c53bce2b68f5a9daf3bf47b7cf61168e255c7868baf002a2be45bc889d008e2bec7b79089169a28ea753cb470d5a2dbc7538b6f168e28f43568f350ada3d6a753cefd0cd200540d48e6f15f22f8c8708ed917953cd65a38a3d0d5a28bc5e08f3502b53a965188a33145e11ac5a38a3d16f21ab45e090f10f1a056c17b82e1075a319c7518ea51d4e359c6d88ed708b2244c7798dd71e2239345528e509de72a3c7795123968e1ab45b7846b1dfa19a400a81a91cde2be45f190e11db22f2a671ca3d16f21ab45a68a6716e6298c8788f63008e28ea853ca3d0d5a350464a8d37214e2d1c51e8a6b2145429e61490a708d637ac5198ce316ae2da48068c2722462bea671c46b137e2e7c51e86ad21e2445c5d78011161243927c7cb471ba21c747c750a7965e2d1c3348957002a3c3457c90e1184e34c4853812f22262bec0728087188a39ea890cb6d224131165408af49dfb28fc57750af82c62d9c8574e1396da2d345358f3119de2fb441f8efd1c2544a649291290bfe0e246258c4f188a338c7018d090bfe0e246258c4f0ac639dc60289c3130a380c6848ae10bfe0e246258c4f0ac632a461d90b7160a25ec4c58eab045e133c72c89211b06433c3588ced218a431c4878a6d20593aae4e189851c06342457085ff0712312c6278563195230ec53e8a7b14f229dc85b8b0512f6262c624814d1d56433c3588ced218a2dbc87e875b227a24848298d7319622e24082892d1746321c6de4eab938640ea671c563195226046818cd6988b422c89450e9921e1dac816d02d17ea355a89ed113227a354c824d049087d42560828ba2a27b444c72c8d531736206c6204dd1829a1d6c6af503b960a25ec81d8d83124239643918e5aa26f04bc86550e79cb204ba81dcb0512f606d44a6903aa25324948948e031a1217fc1c48c4b189e158c73b8c0521ce3d446548d030bfe0e246258f491c06342462790b7226e08bc4bc89c31a12342c7ac8f2d1eae158c6548f51140a28245058dd118aa45044908d83107a2dcc702913d169a2d1c532909518f6341475e513d99da121c8a38cb4a26f380c68485ff0712312c627856319523d247ac8f51216e312489b913d0712312c6248e031eb243a40a68a0913a627344c3838917322dbc89c50e9a27633b289ed13d18a9439e8948e031a1217fc1c48c4b189e158c5708a4915d232a461d8c6f1c06342457085ff0712312c627856319522ac46638bcf1a06380c6848ae114ee17fc1c48c4b189e158c73b8c0512f242dc4e190e71c0634242ff83891896313c2b18e77180a270c5708d0b13ae2adc64c8c61195230ec5e78c3114f629dc5248979216e18c4347892100c23a148898d5321d22484889868f1d0601844e1856312f2337c6988ced181e31142678ce3183943a662a90e91a122b842ff83891896313c2b18e77107a3aac7328bcf186230144bc91031f2a133c7588b1316324524390899b132e43146468b9102c640d28a4c22f14ca20f45b98d09179e30c42ff91491cca398c08489c30e6e2e345c8830513ce348a5c6ca65107a2dcc2ff908d191a3224862878d171945266078163211a323464490c50f1a43046c689e31b1543a667690cf220e41e458c8c0f1cb2058c5348b9b099e0cfc8468c49186e30842828b8721d1439e7f68cfb18122f1c67690c5174a31245b790e6962f271c4bc89630c621a3c4908f191d062c5c72c8b191ac12c5e7418979161a09fc58b8e8aa28f29cc8a2cbad03d6450e6ac8d52a2832d342678b7913a627344bc8d091a16394c840848b1aa629044de89f7186e01dc5c38a69061244fe73f8d009ba3133c11789c3168e34246858f5712f2381468a8c371d7a12fc2928d051dde31ec0978e831706420402d8d531b1a290403b83ad175a374421f8dcaa27b2dcc0a689cd13a225e46848d0b226a354c0088b09160216c46fe8d5d164e2d145d68c371e9a009c68882f6a27725e48298cb1020a05345a38a4120aa277c6a9881b04d622746d88dd107dd277e889812f183544e64e18d091a1629048858cb510ae44e47768d5316bf206c5af4eed92f22c248898eb1025e214c4828d3109163bb44d689dea27334246858011067e354c61b8b87201944de70185ff0712312c6278563189232a47a88921226631548898c4b1892380c6a9913596e6053466690a902b544ce490868f1d0605345a385631ea230c46989113181e354c5b4861710363704854815aa26332846108c0aa25f0c1c2808cc0a25b209c895c75b1b7943f65b78a77174a215c87390c49997380c6a98c4b19963122873c75b195543a654c8d00a207299441e8b73156e44943c68ccc99c7)))) (q (q (ReplayFast.packedGroup 6 0x30a45b786b1160a272c23e84ab192a41846a090a70f1a0bdc5f18a6d1d362e4c0a68b9f08fa32544bc8cbd14a6160c6138d311d061a3c82989db1f0e38ea887cec714ca443c65e8a551e6e209c3ad8dd10f1a310c6448c6708ca42b48968a391d553cde5b789d7207a3e22749cc7f045e133c7498eb10cf60d842fe806120a6330c670848b137a27dc7a48ec7169a299479b90730f2a243c8944f3794ca15cc4eb8f891a86331c81e815506123cdc006512994e2355c0068cb72252413279bcc1320fd3d264bc84cf1386388474190caa21f053423e800d12a2322457c8cc5221d38ee6d58b910aa5429e4bc8b0d12ca33146668d5f13ae2bec2fb8f89002233ac8538b01166a2cfc7838e3aa25311941bc8dee9a1b3434492513792f244da83cc9c120f1448653291209ad70e245d28639076232c46208bad02ae362c1058ebea01b42a40ad814d201a2d5c6664d0d9a1a35ac2ff83891896313c2b1912915c22f3c6548d02a253158c7a88ca91a0534366b58d0d1e9244a2879cb7f15d53d267a48ab716e6299c5a686ad147e352400a8bed19ea1e7451a8e991e7a2d6457c8bc09e932dcc5338b4d0d5a17fc1c48c4b15c23d245bc8a3d168e43cc5318a351e6e3bf2879cb4d21e64232703c93910c2393a894cd6b0bfe0e246258c4f0ac6343485b8c9512f244a409a8e07142644a42ff83891896313c6b58d0d0ac61ab485b8c951a1604d451f846b21fa158c5248ae11ea232a46188c55214629ac89150a3a1462d1c524846b147e1ab45118b6921c21e3467b8efd1bd6295c75250a39a62303a87ecf4915c229dc53c8ab1179e43f465490a318763154676904921a2419c23586ad1af63f442fb8cbb15e941264df85ff0712312c7a48ae1179e30c453d8a7711de41e489a8c0f1dae2da47f390489c0f31247038f4915c22f3c6548c55137e3ee458c8c1c9c0f1ab4701856312f204d42ff838914922d1c5708f51195230c462a8fb9161234c46a98c0f21c242a40ad4d7b826a356a89ac9bf165e1fec76f4d0d9ad642dc64a8e030bfe0e246258c4f0ac639dc4bc9129019a1a7460289c31a1a17fc1c48c4b189e158c6b590b7192a44a40a691351e922b8453b8a7b179e30c46548d7b18aa2dcc7b590489a1b312411784cf178e387c7b58cd716162c146a98ed7148222748548d2702b619cc41e8b7320262f045d68a351b1a2ed47684ed795d230f46374d2792f2133c2018a4915c227344e98ca90916349c62a5049973e380c6a9904919953e3681d8f8c9af705345cf8e03026a34c47b58c0f1aa6332c5b486171692206c5afc43f1886370289ac14d216e32547018d0b0bfe0e246258c4f0ac609745248b79168e290457089d1139a28145048a0b1ea232a45e48c31226a290409a8d311ed6303c6a98b6916bd44d662a8b4d16e644d46a98011161235ec6fe8ed70f1a056c6218b27167e404c6338d0d1c9a15b417083ad1c0e2aac67f8d050fea3b0276bc9cd13a22eb440d8d5d1aa535ee5248f4d15c22eb44e889cd1ab93a9e29c8b811b9135ae6848e03192a44646b58d091c06422c64a8f6120c244a47538c291af642245338ce31dae3e526bdc13518353a9e5358ea69ad734247018c9522323424701908b205e301464a8f6120c23504894869d1426270c6b58c291af63e545e38cd717fa30c26bdcb4711de1a740a68d7b12f204d47b490ff1c3d35ee8448b73221635ec20f8cd717fa30c26bdcb73029a2e7c4e1897920f2401c6138f870c2e43840b1878d191236ac7688b89004e35ec42b8af4a26f08bc6c14be196323b7a803c9c301fa401a6b5c9c31ec2418434e8d6b16de2e7c0a68f6b222d35ae7ca8bc719ae2ff46185129924a275c8948d6b1302335c2ff83891896313c2b18ca91a0543165c98b2f1fad44a66b5898119ae261458285ff0712312c627856312f244a48458ca91c0634245708a7714f228fc8628be1059a43f462a8f95137e133c89b50c5a25225e42ff83891896313c6b58b051302335c6188bfd2116380c684898515c22adc6a08e051d7a34145588563195230ec4c590c5119a3cd455b86ad12f2428c7ca84cf1c2631544df91379cb244da709ca6b14e2384a79acced21a23cd472d8463205535ae2ff83891896313c2b189d71ad6431c7a88ca91a05431e8638e031a12275c6b585ff0712312c627856315c22f3c6548d029ad744a48638e031a1217fc1c48c4b0d5a342c7028d6b140a28247968f491d7a3d5c51e8b471a0a31ec1d68ef519ee35226b5d0c71c0634242ff83891896313c2b18d0b12f244a45708a7714f22ac455b8bcf198e32646548c611ad628fc1668be118aa26fc87e8f95099e345461b84bf0a4a3bbc09791131cb2354c58581eb227935ae8638e031a122b845248ae90bfe0e246258c4f0ac632a461d8c6f156e342c7028ebd1a0a2ac45e78a7d14f629e453b91290d5a42dc8628d6b218e380c6848ae10bfe0e246258c4f0ac632a45e78ab722521ab45388a6b17ca44a45358a71218e380c6848ae11a162ac46638ab71932318435689bf147e428c7ca8d15186e2d3c79e8d4897cb384c62a4d6b99da27043fd90d11e6a3f240948e851cd2175c51f860b1ad637ac3348957002a2f945ed8af91de6380c5cf8ccb08a2405484a4ef39f2a0f247798fe918aa2dcc860513d9eaa31a46de50fd8d5a) (q (ReplayFast.packedGroup 6 0x11ac40d8af29f7731247dc8fbb13e62c2c58c86ad1b5631545338b731e7536ae356847d099e28fc21a8d090ac626344df8d311dc6303c5c88b6921c23cec3c6815b05ee212c5358cf71b562f6c7518ced1bd63a2431c856d1ad62e5c738885d1bad2bce6f58af31a39282e5058a09140a380c6848d0b1c0a3cb47ab8ebd1a0a31ec7018f59147e10d42b18ca91ea2340c6258e8d147e10d42b18ca91ea2340c701856908d6358c62a8f371bd629ac00a8ced15f2277c7f18d1c9d1b31243568e8d099e34246858979137e345461b8b83219604bc8898e591aa62c2c2e180771ce62fc2746cc55169a299c71d8de69ac72a8c5bd8a3f169a299c51d8d6299a73744413875b19a5415668685ff0712312c627856314963a4c7018d0915c232a47a88d03138628245e489d3139a42dc685897914264154624822f099e3a342ff838918963a4c82a8c49099e08bc6868c4f0ac6292c7018d0915c232a47a88d031386274c4e6897914e211f45b78e070d3a04d42018fb920a635cc2458b0b163232c45c489bd195a2952703cb6f1a1a17fc1c48c4b189e158c7498e031a1211f42678a4b15c232a47a88d03141628245028d0b1c0a25e44c68f2d1eb23d5c75e8d0518f6381c6848d0b16de2e642678a0913a6273468a8eed186e354c03b8b831692170c86585251d06016c6c68bad02aa3532703cc5514ca20f46508cb519221e340ad82f719122f8c6058d2d176a381c5df8e8719353a36676847d1d1a1a7409a84031f723dac8298ff309162c2c58c8d53196226f44fb911118aa20f45b98bc1188638f450285731f12350c5e2807717060c246804e8d88fa08bc4e18f511416282450289cd139e34246858e0512f20e247968f571d7a341463d8aa31d1a3cb44e18d091a1625e468a89df225a354c7f98b49196a07ac5294e8d98aa20f45b98e8d1546270c4bc841b228a444c6a98b852106211c789815aa28b248482990bb196204448a28c349d1b32d42438ff3217a324474684fb0b92056c04e8d53193636142e18bbf201d38f64e184f1217607ac0888c34a223270c60e4c359abe30d46de4cad93863072648c389178243045a4914299432a8c5b7848f0836355c33189511e262be4819cb61178135366a68dcaa0ab34342ff83891896313c2b18a4b1d26380c6848ae119523d4468189c313a6273c85b8d0b12f239a482a8c55206633b423e8b73195e3cb47ab8ca11922121c65a4ca1890a3744413875b18863282648ca0b141228144e689cf1a12342c70289791e5a3d5c65a8ebd1a0a215c7f98c7b12423a34889809d1aa636145df8c90a06734342ff83891896313c2b18e931c0634245258ae11ea232a485b905518aa340c5048a051a162db46579032a0ab25e44e789d30ac632a47a88d031cd2270c23e814d20aa05344bc89cf13a639a450489cd1a12342c4c68b9916de32bc56d885714da32b282acced165e277c6a9881b04d6357c3c68c671b6236d482a8bb50d1e3a0c7724adb938604c456d8eed1aa6206c13591109cd32e740828e6919612b6e5cd80111aa6206c8884caf829a25e434e8f6b20a641546a98cb1103609ac6668105195d32b65b78a0b141228147028f2d1eae32d475e8d05104e1d6c6568c7a93f73dac6a94cbd8d1e3a0c60e4f9597062baa529c4f1141628245028e051e5a3d647ab8c371d7a34145508f55170e31ec081884718b9388665a8f2d026a307a7f9c857090e360a856c76b1aa939a607e874d20a635bc7348630a25b1a3c7418c1e9d27325488c8d0d192a2ff4749912d138226fc61490ad1d8d44b67498a3f1a1a32545fe8435225a3a4c6868c951fe62c1485b8d0920c225e45098e211d26343464a8ff320c2294c7ca8a6b147e10d42b48cbc9c4330a4710847d165e28fc58284351a8215cc5cf856908d637ac00a81a915f234746e88bad15fa004437789fb026a09747f38cb904322c9c5a28d43154216dc6b484bf15b527ee37780110ad228fc23584351bd6005457c8d1d175a11f46e88b0512f22c344fd8a6f1e6d27ee59789cb1a82331c7c482191c62396c68f8cd113f6118c664901d1c79388663f84cf1c423a0c865512d9d8e2d3453382171bce2dcc79d8b59153a28ea856c21714ce2d3421a8a9d1c112b6e5da8ada9e6f15a451f846b086a37ac5ae8e3b96f62a8c51d4b5d96a62d7479d4a53960a25e42678e211d06432a65ecb6f1e762d7454e8e089d37031c6e88af31df9443e3238da2996b318465a4ff39a1a3254523906b17fa30c2704ca3f14e228ec6f34ae596a2302a744cb2f1dbe3b8433b804508963a246ad8ae49d27325474991189f13275c7c44e939d261a7483189c3192a42dc83089791c122c1470f8fb91ed6414c87583af18522dbc7f94e099a1a3254523906b17fa30c2669c78d02b6319c6694a5598aa2d3441e8a6517821e3417b8c891aa241345f18f31029e09f45e58a3914aa2e8a7f9ccc315f63e5457e8f87029a33341358ff29d27418c6868c951d26291c8358bfd1861387623e81110f2a05343ad8dd1020a1e346218c6708ca36c41708dbca067299454e81310a0a40cc605815517da31ec7048e1c9d2734344e18c95216e34248308d4112f2292c5098b0520762ff435883af132a30a45b78e93138640ec1d78c2916de1ac464a8bfd08fa41846a0814d221e05344e1903b075e) (ReplayFast.packedGroup 6 0x158c85f89d3180a42dc6768a6b1dae1e4421a86ad2142298452f8e0893a7343455a8e9315c217fc1c48c4b189e158c6548f511a06270c76b85ff0712312c6868ab51d262b844928c4f0ac632a485b8c951c0625e47a889d3139a342c5098573223a31548908ced08fa20f45b98cb51a1a2ad47498ae11ea217fc1c48c4b124a313c2b18ca9216e325476b911d18aa2dcc8444cb5989208bc2678cb50d3a100c7b58fb920a63fcc2458d53161632c44de89f7178238f43c68d4300ee2e1c1848eca996b2dcc41e847d1a160e247968cb5089230d426789791a16381475e89cd13a22c246ac8b01175a059c21385b11abe3afc64d8dfd11460bdc4008b27201530d66a984f103d61dac61a4cb596e620f44e189791ea230c465a848719222f843c6835f14d2322460781632119448676b8d0d156a3a4c57085ff0712312c49290b7192a380c4bc8ab30f2244845b68a651892339c4a88af908fa20f45e08d5f16922eb48a1511d9386380c4bc8d0b0712312c88e89df1aa611f489689d3139e0534734881b04d6357c3c68c67026236c2896cc49045e44b48298ff31ae632c47108b8911821e5427881eb1c7a36f4516854908ca35446ee8acf1bd944767018d0b14220e246258ced0f222dbc88e897913a627344c389cf029a39a46578f2d15b6215c07e8cb51c3a32c288ecc49138625e454e90cb1d061a3c8298cb1011a29b437c82fb19b13cae5948f2a9daf3a4c2ff83891896343455a8ae1189e158c6548f511a063a4c2ff83891896343455a8ae1124a313c2b18987130a3b5c88e8a3d195242dc64a8f5115661ab487b8ced19e217fc1c48e030d5a277c6a990a9228d33c662a8b4d14ce33c45318aef0f3a3ccc6728668a28f255c6a4511d9d2617fc1c48c4b1a1a2ad45708c4f0ac632a47a88d031d2617fc1c48c4b1a1a2ad45708925189e158c4c389851dae2d1c85f8c0516f232a485b8c951c0625e47a889d3139a342c4e1911d1482451c7498d0d156a2b842ff83891896313c2b18ca91ea244ec62a8b732111451e624822f099e451c26789791ea21a7434789211eb23a0c72c91411632307462a51479fe6451c4e189791fe629045a38ab515c2342c2ff838913be354c710889d03d642ec4518be6a28f31545a6883d16e6451c65a8f2d08063dac2458d53137a22745349108a277343474985ff0712312c55a8ae1124a313c85b8c95223a380c899913aa23b2d1c5bc8ab515c2158c6548f51216e28446768b6f1482447452089c3168e380c7a889d3139a261c68585ff0712312c5c98eed13a627344c3814d195e3d6489c4eed989208bc2678d151dda354c44e8d271dee3d6474b8c8f186e01dc5c38dcb1ba6055c639511da23a3152749c9251a12380c64a8e9322313da62db8754980f2a745378f6f947e2d7451d8b5116b23cea749cd091c0634348178e931ede301464a8979180e1ab421a8a6b0f2242845308a5f1c11301e6148f4b221a301c5828f690d5a10d45cf8a3f08d637ac00a8af91a3a2bf4889812f18353da663f84cf1cb204bc60d4c07948e301c8354f4b8d5a10d45598b4d14ce2dcc51f8bd71bce3cec3ce895716b23cf47a54f6f9d26342470189c3148e3dbc6868d091c0632547b4910d223e3a4c23e906115661e4453291211a7e31fc00683251a4a322473c8a3117e53dbe6148f6f20d6417c6185089953a04c42828a69181630841569039158235927b4cd091c063a4c4e18f69223e3a4c6848e031a1a284c8448b6f0f2211f44e18d091c0632548308d4112f23d244e58b0520761ac485382f715f23a8c5f18ed515862afc70886cb1462330c6eb9053184e2cac65e50a7973e2dbc6af90a715fa3dac2554f499a12380c523906b20be30c2844cc7f21122c147a44f6998523dbc6848e032111440657c8e10a23f34247018c95107a44347498d091c06053463f9089160a3d227b7c3af207544365fe8ec6a113291c835905f186134962678979131a23046619053124239645828d24994b17dc6524ce387d23e127adca3d0d5a3d6a749cd091c06325488c89251a1a3424701908b192a3d848178e93180a28f46718c7f0d5a43dc614908913821ab4597910d16122bec85489571a9142268448b4d14ce298c7b78efca21b133c4bc8e59025e3072671cd0d1a12380c492902f1d26301464a908b1ec215a467190f7211240346148afb222604bc60d4be1899e25e489b868f12423a145f08e589d2734247018c95223234247018d0d124a3a4c63f84cf192a422c8868f61168e29045bc911f1ec2270c267910116de25e434789211d06444c72c8d3115f63da461390a9145628a442883d90cc6375c55f8ed4a2032f1c66b8bfd1861447e88e9088a21b4434614511d969a299469f800d0cc641340238f0c9d2734247018c951d2634346848e03211644744928c951ec20534559911f1a12380c845911d138624940a68b9f192a3d848308979220230a487d8b6f222e2c24889892120a630247c38ba5036a439288fd08916e6447c614910d1fda004488a8afb0f1a056c425889d19122f6c6748bfb170e3392749ccd717fa30c288fcb731566299488f8d3e9a1b24942ff83891a1a312c6278e931c06342485b8a4b15c2158c73b9055180a282c20180cd11de04d451f8ca91ea2340c6188a09140a26144bc8f6b1aa63eec51f84350ad2))) (q (q (ReplayFast.packedGroup 6 0x342c6328bad156e34344eb8c99186a0ccc2b98d591d7638846004fc7956a2ac442f89351f89434659a8c35026a3072843c971189e30d43ad81eb1a7a421c636511d938625c461a869d1b05413e35890509ab3313c61a8f6b03d631b2734cfbd18d9324661a8333156a2ac46484beb9bba30d409a8bcf187631547028b351ac230126eecd0b156e34344eb8c99186a0ccc5e78ab5156237745d68beb14de39a47e88d5918aa2cd40eb860b1922342c6328ab713ae326451f8573177e38848278eba992330045e18b3b192135666328d0d1eba085c55a8a6f1bda0cc46108bed1cea0ab400a8d5914fe44726accab718ca34345378f5d042e37b433989db1c9d3cee5c38f3a9ebb15cc1848f5c9cd339a46868d5917d637745e78c550a4a17dc69e8d0b0ac62ef45378ab718ca275c64c857321a230ca6accd0b1a1a31942b98ab713ae2ef45378beb1bba32646198bcf1ab239a462a85f71a7a158c868c2b90d5a2ddc75d90d11f8e33b4696800d19ee3522734cc651a1a15cc4ea8c2f096a29bc5ba8c0b17da005461082ad156a276c1988e75223935666868c650ae6275461784b513b629bc5f58bcf156a35644928c35026a39a44928ddd175a30d40668135136240147dc8d8f1632327a734cc1d16323f7a6accc5516ea302c1988c2117da39d41568015223b085c54c8a6f0c162fc46b28295176d327e4f88ef097d732a42b18c4f1bba2eb461a80cd124a2fac5d283fb0a9e34f456984cf0abe362a5f5cca90ac6313c6258389131e3e646868c651952158c6278c4b071215cc5f58ebb193e431454e8925186a2dfc88e80771ed631b288ed11d1ab1327e6858a9d124a312c1c48ddd175a2adc4eb8c99186a0ccc12e8ab515623f447f28e211c7e31b45e28bc9193e2e1c03b8d59055602bc5e18bb51d91327e4c78f98a18b263c8624beb9a1629bc6328ca90ac6313c6ee8ab71a1a275c64c8573156a2ac451f8a9d17d624946278ddd186a1a147b58c6c97d73f446f4904f12ae2efc4878beb1f4235645998c9f18962eb461a8333156a2ac4249838115da31b459f8fdb1b262f142f78bc8993f27546178077193d431625a8f98a09f29e453b904f1bd13f1e6548c3b186a23bc5e78ab51562292c5248fc7218943462b18ca9187630d44778c33179e292c5248bbf1fd633b4862d0d1218937763058ddca00b133c4924ddd9bba29bc3569004a25b31b4624500594f229dc8024c9f986a0ccc6548fa10ac62ccc6278d3d18da109c59f8c009bbb3434632857313aa30bc6ee8ebb193e44b47348c6ca25b34dc8968d0b189e158c6548c3b16fe12d45de8d51153229bc55b89d7193230d44778bcf1862292c52483c916ee3e6c7f58a1321a23f2c5748c6f1f92340a896d12d189137766858d0d18ca15cc75d89d5185e354464f8ab713ae326461a833304ba34dc55a8ab11fa238fc5e28bc9055624947f28c6d1bba2ed43d28bc30b9231226eecd0b18ca327c61a825d1a1a15cc75d8ab515622adc4eb8c991fa227546178d511c7e2f145e482ab124a3f946368d371c06354c54c8ddd17d63da46278563195229bc61a83331a6e2f3c55b8b2116323484600836903ae18fc3568c4918aa2bb45b9874522613da64bc8c351a6e29f453b8fb9189228fc7b44ddd94de2ad4558815b057e14c42298d551be6377458586ad16de36b26f6cb731d9d37764928979186a34dc70f8fb9173633fc6244fe5961200447f24d519a162efc54c8a6f193e2adc6328d0d13ae32642b98bcf18622ad45588e6918da35445378a7914ee37c42a48cf71935354675d8fc7142638847e884b516fe2dc47cd4e21986a2ad4558885f1c7e3f12734c9251ed630d27f2cb3f0fe63f92896c569197537a66f48a2715dd2a3e6978a8f1b45327e4ea8c651a1a15cc617860b193d450e155885f17852f862af8d80993f29ec53b80771542327c6ac4c919f2e2f12805c4b516ee368a64dc6ad1df9356653e8a77147e1d5275ececb101138165e88a4b14923f4a61acd0b156e2ad45588cc713ae32625eecb9f156e29ec53b8c4117ba20241508c6b1d412f7653d8a7717ba31026a1cb710c4634b27a7cb7f0d0a3ed4830c6711b45350674b8c8f18e63102684cbd1142630c47614cbf98fa317c2b94c619502275467c4a83a11632547b04d0b9a162a0c6868c61197d342e6858d091c0635047a790609c7b25944924cb59d923c0a890caeb09ad447676480ae9d3f2d3c5508e9e94272ff46278cec9edf33b45fe4f3b96923932827cbdf209d277e5b48c26a16f25ec5828fb896b32d645e05001977e41ec8008dbe9fb727e47ed507b895642746758aad20f538266758b3f178a42741f4902893a72d0c81450bf9cb23b5e17a8d8c9f472ca47d14ae19202392a6f0cc791bc13a4e3958cc697eb2ccc6a58ee9004a3302875c9c912f22c141d790ea9bdf2fd46f74ddb9392107c6ed50eba1d6387a5f4cbe91b7d34362ff83891896343455a8e9315c23d4462785631952340c76b8d0d156a3a4c57085ff0712312c62785631952261485f89d3180a3d447048f4b18a938266868ab51d262b842ff83891896249462785631dae261485f89d3180a382485b8c951c06277c6a98a6f147e2d2435684351bce3cec7b78b57008e186c7394a5f947e11ac6f54e099d2634342ff838918962ad45708985189e) (ReplayFast.packedGroup 6 0x447468150d199222db45328ddd149a158c6548c3b1c0a30146868c650ae63d748688a9d1026355448788571d7529e66488b6d14ca29342b18ca9187638144928ddd180a2adc6328d0d0ae62f3c53c8a77224a1524098912b1d76432442b911d1a053c262db8aea951329ec53b8b49170204746e44a4d9a1624944bc8a4d18ca313c6488b4d156e34344eb8c99186a15cc55a8ab11ed631b45448fd11e12313c61a89251ed631b440d8c91124a313c61a8f6b18da29ec53b8b7314b2324455b8c8919d23a840138fb494b320241358c409e1334f42678fb916422c2c5898b1916e620f47e38f09185e2e1c52c8d509f8f342c55b8c6513ae32642b981eb1f8e3aea7dacb871f692a266278c35124a3dac6368979192234345448b5f16ea25e45a68c3514f629dc5268fb916162c4c41e811d14b237225afcd3d0fea14e42428b7514f629dc5a48b5f1d4e28d44048c891da12966404843f1912310c6e08a350c2e42347908a591d0141866449060a1632dd45bf90b097d72a746fa50ad953a42b2868cc651a1a32447ae8a6917da302a864ca4b14924322648cd291a162ad45588ab713ae32646488fd1179e434462a8ca90ac6313c6258389187e38146ee8c0517d6263c8628c17210e26ec4e48fa116e23fac8028f98a10f34a460b8c9121a230fc7028c65179e31546548563189e37746028beb1a1a15cc8438d291a16305c6868ab515622adc4eb8c9919223f445e790d118aa32a42b18c4f18960e248628c3f1c0a24946ee8c0512e22fac5448bd31c4230d4367822d17b631c46a890cd19fd3886710898f14fa29e40828ba3144e32ec7cc4e2181fa2b4a843cd3d210e2f4c71087991d75305e6948d0d1922434461f8e05179e31546548563189e37746028beb174a2f4c6948d0b156a2ac455b8d0d13ae32646488fd121a230fc70289251bba30144b88bcf18aa32a42b18c4f17d630d406689c91f4204c417d8b711fd634f45698f69182d2f4e6858ab515622adc4eb8c991fa2312c1c490c5124a25c461a869d149629245448d83219e3e845b88feb14da368c5e98d2c992343444928bcf18aa32a42b18c4f186a03346488fdd1a7a0da460b82fb15a53f766488d0d18ca15cc4ea8c2f179e434462a8ca90ac6313c625838917d629ec53b88271d763f746368b871122310440491211f953f764928c3504ba3f92648cd291a1a31942b989d5185e2f3c8688c551952158c6488d3d1fba30fc70289251bba30144b88c4f17d630d470f8b9b17ba24947b58c3497bb31b40a68bdc9fbb43444928bcf18aa32a42b18c4f17d62c24636814d11222f72648cd291a16319468690d1187e38144928ddd180a25c45e78c5517d62adc4eb8c99186a15cc8438e1f16323f1c7108eba9f8f0da47e385c91921421e26789249c4324944b88c3511de1a7453b8a4b1492387c58c8b0515d231bc6ed8fa119572dbc65550d19a162adc4eb8c99156a2ac48688beb124a31946868c351c420cfc09a90871fba30745978573185e2dfc5cd8bcf186229ec53b8d59154212d41758ecb142620244ee50d19fa234a46ee90d1138e26fc6028c571c0944864c787a51f3127766208c6c9fbb37744e389c5180a0bac7ee8e049c4325e48438ddd186a35dc6028e051876388461a8b191c3d388671089c505d63e82710cc35026a3072896c4a719752d7e5bb8a7b14ee2d245af8ea69aef04d46bb8d60a1ab26fc86a50879bba31946868c35026a15cc8438c05138e25c48968e21176a2e6c4ee8c2f16fe402c54c91209c43387c58c8c1ca25b2ddc843912d1bba30144b88c351a6e29ec53b8e2116322cac70f8b9b1ab244c45bb8d371c062f3c618814d221e2adc53d8a77151d443e6368d53189e0e242b18c0f0c2e443c0038c431abd443e4c7910f1f3144c66248c4b18da0e245c08c4102063aa48628da29ed32ed461a8c650ae62a246d1867109ae2f6c6a88e1f173627746178fcb95323b2a6a8ca7b14ee2c2c5848dc918d92a2661a8c650ae62e045bf8c6d185e2c240d28e1e951f2e0462081031d52368c5478647151139a68908da2a25b37746028971186a14947108b191f71421e7028c3b1952158c6278c4b0712421c6368b8114f629dc5bb8b491b92040c75490c51b4540165bf8a991f35443e5bf910e97d7342c55b89d719322ad45588beb1fa2401458c912d187632a42b18c4f023a31b48438924a25b377461a8d371c0a17dc602811d124a25c47b58fb92259421e7b58c349ab33dac61a50059a162ad45588ab713ae32645f58fd1200a35646ee89251c42381461d8ca90ac6313c61a8f6b023a31b26accd0b1a52401455a8ab1156e319468689d719322fac7e88bad1bba30d40668573179e315461f8ca91c0a158c6028c4f124a356475d8857210e34f429c8e689c4330d409a8c05138e3b92843c4cf1b1940166858d29156a2ac455b89d719322fac7e88ddd200a30147028c3b187e32a42b185250bee34f2802cd0b124a2ad45588ab713ae32645f58fd1186a2f3c8028c35026a3582802cc551952158c6278f6b023a31b25f5c9251a5237746868c3504ba31942b98beb1952158c627900516322cd461f8e05180a25c48438ebb1fca31b440d8fb91a7940166858c65175a2fac6548563189e2adc68689d7193215cc6ac90051d762cfc7108c6d19220da440d8d3ca00b)) (q (ReplayFast.packedGroup 6 0x27e46878d351e0a2acc59b8925161a38dc4e48c050c16412c8028c151c9e19ca4fad0b319b527a65128c9522312ad64fc813515be275c4d28e8f15b217cc7224c1587aa3052859d0b3124944d615c900aa16727144d389d71a1e2cdc4b190b31a1a44d409a8adf095634dc4d28c9d156a317c4f48ebb204a27d484e8f15144a0ae409a8adf1e5a29241c48c4b1a1e018454c84b5201619c47548c1310422bfc6248c7f205e2ac46f14f1593aa30ba4facd0d026a2b7c4d291351a6e12ac5e28c9d18be27a475d90251e5a29241c48ab512ca258c59789c5134e343c3b18eb3025e2cdc7708fa313ea1fec78a8c2f1c4a2c147308b3b168633ac25a8b770ed63d3c53c8f80a1673c144bc8e3704fe25944b189c5134e04d456f8d0f1e5a3acc0978825166e3c144bc8e3713f227dc8598cc1155e317c64c8c511a1a2cbc4e28d0f0ec6352c09a843304f63b8475d907b0ed6106c15c900098a338945828e5895631a6437f8ab11961378e6fc8acd1b892bfe4748a789cd72c1473049e992ca258c59789c5026a3cb47598fc304f6086471249f5968227d44b28963165e27146878763026a3cb47598ee11c861fec2cb8e24934b343464c8a811f6f317c7db4d37955a2abc64e8c98a26b280450389d51a1a2cbc6878763026a2b7c4128f2d18b644bc5df8c91095642cc5578a9b18be32646178ebb19d62e0c15c900b09ae106c7894ab1a0a6301255ac96512c62cbc4e289a71d1e0e1475980511a1e1d8c09a8f2d025e209459b8ab512ca258c09a8f2d1d6604bc55889791d1e0e142928d0f0ec62cbc4e287fb1dc2133c89a827b1332209409a84bf166234dc4d288251cc627a418249a59b1e265c4d28eb300a239ac7338e63025e420472c8aff1bc631444f381bf104a399c097908115fe25944b68f191a1e1d8c76f8e8f070a3acc0288e631e5a25ac5828b031cda26944cc899714f620947358e63028231444f3830494f7378c6c789e906092ac67128b0512ee133c72c4ab59e0a25e426791131c6e39644fc84f5160a2c0c2928cc11b1a35fc7368d4b08661d2413d8ee11bc634de796802502d6330267dccfb180931ae5028e3f15be292275fca0514123f124fecbad0fe633fc1358c6c9e4f2a6c0aa8a6d1aa927fe0068b7114da34b286ec80904ce43724e7c9cf139a366a7a2cad51e8a2922583c6ef160e32e252bcc5318aa32447d04f859a1a2a1453f8c2f185a2bc462f4ce38f4a16dc7654fe9930e3fa2501ca03140a338a74dc6ad1d35406e5d9901a9e7b2d3c79e4c7998f228147c24b5d8d5a295c5ae4ff3939225d47f94f6d939214047b6497392e6413a795c9c11e55412e5b98a6720953c8e4ff8f229e432c447904f0f93523c3a4bec97d1e4d3c564ff8f149e0f27fc7834f1b92fa3c6a788ca431e213e765218f9c974f27444fe8ba695ff27f44e88afe98bf317c2b94cc39d7e330a57dcebf15f533765c78cdc9ff70a1c7fd4d298d6e34a2802c4b5200933665368cd8a1370d5c84d4e8786d23a1a5ebca6717ad409e30590269e772d3c79d500b96fe402a7adcb471eb53e3e5208f8ea1f325d487c50f1947a43c2832c43520c9428653590a09ec728fc7b14cfb938633ea5cfcb9f18d5413e583904e956f29ac6965051960e4142865c9bf2195414e4ba9052a00f25d4803503994d240e2606c9f91819411625f90449f4727047d149d387d2274a80cd0190cad3fc65328ff0a0231adc8084f7d938a3df2798ca651e6129e654e8a250bee1cac5598c1521d233945bf900b09ae16dc57550e98e56078c0c58df91f532b1c6794c158e56236428a8df9182a33ca714c6b11c513f4e7e98bd09ef32d1c1d68f7895cf275c63e85731f522b9a859cd0d095642cc5e2857319322a0461750c9a1a241ac6548c54a1a326046548c5519ad31961c48d529a1b28946864f8d8a0a30d2648cb3302d6316a6d0c5eb1b42357a7fec3e91ff93c764d48f1c98672f8c7074e059ff23c026eecb331dc130d647e8dec949733546e1502794de2a748134fd598721cac35b8fd49ff7204c6098a870a923fec6794d2996fa2a6c7cd4cbf937e12fc7774a49949232fa685caa11f312b5e524898704f62b5a7d7ca490bfe2b5c7d78eba985b29246164f2d9e5a342a527ca49149d38365248e0c987f34a461f4ab994922ae270cca491c31386e5248e1a9cf7292473d4e5194923942707ca491c1d39265248e4898fb292463e4c539a52314a62bcd2918ad326664c8d0a9f7325e47dc4a4d965e27147724f6782aa331a7f5cd0b1fd6326280cd01902aa02347b34a49944a29245268563195230ec5258c351bba381460289251866324467690cf139225c434e8d831f1a2c644a68e1e9f1b37745268563195230ec7028c051866324467689c914962924867892512e230d4477869d1bb63e32648cc9114ca29342b18ca9187638146ee8c0518ca34342b990d1219243a475d50d19a1643445268563195230ec70289251bba30145d283b114f232445b68a6512e22adc6328d0d13ae326461a869d1a6e380c55a8ab114f629dc5258a491aea360c7b58bef15d231bc7ae82fb0886302c5698c850ce631245ed8fb918822c647e38a891fa143466488a4d0ac632a461d8e0514ca37746028c651a1a15cc8688bcf219243a475d4bcf949a158c6548c3b1c0a24946ee8c05179e) (ReplayFast.packedGroup 6 0x1ccc6aa8d290a622eb47898baf1efe38c455a4d139dce10cc55a897b1a253bae686813515be317c8598ebb13ae26944f48a11198e1adc5be8993136a2a8c68787330ec63ba477589bb0866287c55a88cd16ee36646c28bad174a3e6a5facceb16662fd477589af136226ec2198511156a3c6c7358983119a38c4582896912cd39ae75d841b108e1dac6aa85311e2624945938e6a9a27233471650b3826a2b7c4eb89a513d2284466390631327289468689b5132604d456f89d7134a27a47968a490712312c6278563195242cc62f8eb31052343c3b184ab176a3c5483d8ceb16663bac50e8da9167a30bc1848cda936b343409a8adf13ae26944f48a11198e2a8c62f8eb3105212ac4da8ebb0836344c5da88471e2a1dac83d8ceb16660aac8014d139a1a04d456f8c5f136a3aec4eb89a513d2284466388471a1a28944c9813515be275c4d290b31e5a29241c48c4b189e158c65489e91422331c62f89b51d76106c5518d131a1a3f0c4c8899312f6260c09a84ab15be275c4d289e91422331c62f89b51d76418c6758b3320f6106c6878d351e0a3acc414812f166e2c9c5c18c2f161e27dc7308f07118e36a46c9876b15622eb45f44d139e2614c43b590131aa9400e6d48bc3164e2eb4801501394d2336a7e1cd0d144a04d42558adf13ae26947968a490712312c4f48a11198e317c4da8ebb20c633ac599907b08362a8c75988291a1e1d8c55a898d13363b844dd88470ed635542988c131e2615245938b831b7e30bc5d6875b1ef237545418747189126d613d82191569418e5bb8b7d1546087420d900f09ae0ae46d149939a1a04d456f84ab13ae26944f48d0f0ec632446758f2d16ee264c78a8c5f104a44bc75d8bbf1422331c5be90631a1a04d456f89d7134a27a45088cc713262a6c62f88251e5a44bc75d8bbf0956343c3b18c9119d62df426b841b1e25418e15c8da297f32fe46054993826a12ac56f89d7134a27a46878763192233ac07d89c118b63b9c59289931a1a27044f480fb1a1e1d8c7738c5b164a04d456f89d7134a284466384ab192233ac62f827b1d76106c7df49939e2a2894686813515be275c4d289e91422331c62f8ab504323aec10e83af13262df47968a490712312c6278563195230ec8599061144a04d456f8f2d14920e24625812f0572368c0038c43124a11f468e8dd11b86418c6248b491c06300e8408d52a0c3262c8688fd3180a0ae4830904a9d8b30ec7628da50ce2001c6448c430572425c60190c92096301284bcb47212e3d327dfc21d16fa3c5480882b91f7d27a65128d0d026a2b7c4eb8f2d14920e246258c4f0ac642cc62f89a51a1e1d8c4128c9d198227a44da8b771f862ebc50a8fa30e563c548098d0d026a3c5456f8c5f016e344c75d5013956a3f2413d841f1d760ae457f8c051cce41ac51e86ad2025399e6548c3118aa303c82580ff191219c46794aff995230ec5e88f771d8630c462a8c0f01fe33cc0038c43107a3d327e1ca251a1a3f0c55a898d026a2b7c4eb8f2d14920e246258c4f0ac642cc4da8b77134a327462f8f1515fe09ec60a8eba95ff3f0c55a8a251a1a04d456f8c5f104a275c7968d0f0ec627a47e4912f1d7626d478a89a5193a26348598a490712312c627856316ee3052874cec317a2301260aca2505721cac5598a9d0ed6305480d90e92192339453490049f8734344da89e9138204d456f89d71e5a209466089a5193a317c6878eb31f86343409a8adf18be2bfc686813515be275c4d28c5f04323aec64e89b5050e0ebc4c890b31e5a29241c48b77104a33040978e571cce2dfc25a8a99175619c47658b9b18f23d3a5d5c9b5026a2b7c4eb89a5193a0a1c89a4aff93aa30ba7e1cf151a263aec56c8fc316362c6472089b71c613c566868adf18be12d44ea8c2e9a273434143813515be317c6898d0d026a2b7c62f8a9913aa30ba689c9d5185e2dfc68986711d52304c76588211c8a2b3415c8fac9a270a1c89a49f594d2302a722c76b1bf13d3e51284b51e9e354c7018c95221a418c3bf9026936b27a44e0813515be275c796882519822694687876309563a3c0978b3720f633ac7d18b3316762fd478d8ee113362ad44c889951cc226d47224ab5826a3cb469a88251c7a39b24f4ca251a1a2e3c09a8adf13ae3cb44128cc1134a327469b8a490712312c6278563195242cc62f8d351a1e12ac7478b371e0a27e44f48e03156a27a4701813513ae3cb44128cc11a2627d255ad07b19d638245998b3b1aa62ad48148ebb175e1c8c0448f1515fe2eac24c80211e16351c61781df154201dc5c390250ed637c42a48ecb0612336a5d5cd0d026a2b7c7968a490712380c6a98c5f1d762bfc78a8c4b1d6620a40288c491bbe209c1358bab0bba35046d48813176a2ac46178aa1170e35a42da810319052ac65da813515be275c4d28d0f161e38dc4dd8a9d204a355257fceb31052300278aceb310522eb46004d139a1a04d456f8c5f1e5a29241c489d7134a3a3c15c811d1d76354c56c89d293eb289409a8adf1e5a29241c48c4b189e158c65489f517a2340c76149f5944a04d456f8f2d14920e246258c4f0ac632a44fa8979124927d609a89d71e5a209466089f91a1e34d4782812f166e27d44dd8d13161a24924faca2513ea04d456f8b770386275c4d28c9d0e562a7479688251982))))) (q (q (q (ReplayFast.packedGroup 6 0x217c75d841b1e063104873892509ea08bc3f58d351f8e04bc17a8d8f13e23ac47788e3705da3792873c9251f8e0bd46c64a439442288c80d8a4ea17f0c245348d5498832e6c8978ec899d3281c6748c411366281c54d82ab06d22b7c4eb8c5f134a2eb42e4842700423aec81290bf15be317c2e48ebb0042109c5d68a43140d42fe85f90e71ece3f141c48c4b105211b47598e911ab632446284f679ece2492620ca0705562b7c62f892519d23d9c5d685c9084e008475d8a4315be275c4d2902515360da485f8c409ecf2b7c62f8f670b923aec5038021084e2eb45118a4315be275c4d28c5f1ece172475d8a0713aa30bc54f90250042109c5d684cf12f20da47e283891896313c85f8bef137e3c6c82284bf21ce20940978ced1cca39647ae8b131a66309a5f7ca0715be317c4ea8c2f153e2e0c5a78b7b177a275c7e283891896313c2b189a51d8e2ff464a8e031aa62fbc3f28b49181e3c047908e8116de284c648907b1a2604a285fcfc50712312c6278563166a2cb47638bfd181e32545f78e029ecf281c674c9d71a6e0da46748f6706d21a6c78b90be9ecf296450b8b3d217d296656f8b2514b227647db4a5994d22a6c1b48adf13ae34dc62f8c2f05562e0c1848bc314b2302c42f86731d76106c7894f1793ee3c5a85fcce906d22b7c62f8c2f17062a6c534830914b22dcc60586731e260b845754ce993ae34dc1b4892512f2133c6748cc11f8a0e246258c4f0ac632a462a8ec7142642fc7b3882918823acc75a89b322393d9e4eb8fc50712312c6278563195234dc1b4892512f2133c6748c551d8e330450990bf15be275c69b8369124a25e42678ce91d8e2ff464a8e0319823f141c48c4b142629b455689a51ece313c2b18ca918aa3b0c5e88a9b18be285c5908b27167e354c1558bc310be3aec3f28a891dfe04bc17a911d138636346028ba5179d42fe56f89d714da2ab44d28f671d862f4449284cf12f20da458c8d57001a42fc5d2822f179e3012674c9bf166a3b940978eb31cb220a45908a1694b324942678adf13ae34dc1558c5f134a2efc8128bc31d7620a41e48eb51b1933065de8adf13ae2694648907b198144ae5b68a6915360c245c18c0b0ce63c4c1708aea942f375450b8d94a23b2b7c55689d71f8a0e246258c4f0ac632a44d284cf1dca31547638ec314262f447b38a6d1b1a2e941178c05179e00346ab4bcf99ee28fc6f44a89924a3f1e4bc84cf1cb1310656f8a9b13ae34dc5568fc50712312c62f89a510521a6c2368eb31cae3c5c7488c2f192241145c18ec7124a2ff45098c951ece29b47018d570cc63c4c5d78ef90b86354a77ccb091a9d290e5348b4d15be275c4d2902515362dcc5218e03216a2a0c5a38ef8a16b20f423e8d5f18861dac20d90b494872dec7e283891aa6351c5c287e514ee2d247808f0302b62d8c5218f210082370a7aecfc517de380c64a8c291e3644325f7cb690712354c6a38a77169201040ad8dc2a1cf2b7c4eb89a518be172475d90250042109c5d68a9b14da2dbc7e283891a5a198c4a88af914ee354c57d8e03192a24948868979099e23e46e18ee51616439a53bcb850fca3c4a78bcb3d030a3c5a53dcc891e6125b659e833f1e2d40067e2838918962dc45ba8c5194263b1a558cadf156128965328d57001a32246054d0d823a39a2630cc611a192a0e5128a829a1328946844a13944a284a817ca25205d44965129124a11728948454cf999f2343275dcebb1a19313e5128c4e9c2f289470b4ce5944a3392727ca251c9d3a865128ea0985f30bc6864d3d944a34f264aca25192930a65128c2896873f141c485f7023a34e275ecd0d15be317c5cd833f1b963af46174c8396923ed403b88091b953c2e5518f129e9f2ff46188c2298f327b45e14bab8a4a3c6a5f4c6ad18092ac63238fb69f872b7c3d28fb69b271fcc6c94cc18ec63abc09489d71e5a2ccc5e18dd516760aac6604f5b97a23d6c602496791222baa7cacaa30b6e3e524b4c8b51bad3a4e56f89d71d262692735ca251f8a0e246258c4f0ac632a45e8902f1d8631242928c549e3727a45978ee4935f08748074e9988fa3742784caa116fe3c22718cadf12723eda689ce65165a275c796803307be36a458a8b3b1a663302775caa1170e3402859c3091f6d3f2613d8fc89d271adc7494bf595be275c4d2808d1ecd343e35887211845418e51f8a3b1bd144be3d28925144a3f141c48c4b099e312464a9118949b27a452649b59e2a2dfc7654fcd960a08647e64993842e301e21a8c0717e13f1656f8f2d14912bc65388a2515661c745208ef51d423c9474f4edb8f223b6a64cc9d7193137ae2b484351bd6296c77e4f659eca3432616ca0913aa30b27e9cfd31809282632b8a0514122bc45578ab31f8930f661e8fd29f6f3edc6864a07940e2844782cadf198e269271bcf051c6d27a6686813515be275c4d289e91422331c7968c5f104a264c4da912f20f6418c75d49b59a1a264c4da813515be275c4d289e91422331c5518f2d18be34d46878763095604bc4128b3717ea34344c989b513d204d456f8c5f1a1e1d8c74190b31d763bac5928b191a26289409a8adf13ae26945088cc70d6e2df45518aaf137638c41d8856d20223c0c29884d71d9237d46d28a931d3138c64dd89b1026a2b7c4eb89a51422331c35b8b7d1a1e) (q (ReplayFast.packedGroup 6 0x41ec6ee8b3319223e8c77487fb1a6e24944c48e271c462f14586897912fa27e459d90291d162c8c2f9851f160606d46b980449a532b7c4eb89a51a5235547fd8cc69d63265c7e283891896313c2b18ca9181a38f42318d351e5a3ac45988925184638946188c551c722ff46078b6714d2302c64a8c2118920ab481c4eb195be275c7e283891896313c2b18ca9181a24844e089a51d623b1481680fb0ff632744928c23226e30c462a8bfd16e632548448c48a05b2b7c62f8eb1205a3aec606846313823f141c48c4b189e158c6548edf1bba2c9486c8c2318aa29a44c08fb6a1b30ae456f89d7134a263486c8fc50712312c6278563182943666638b7d1536368c86c84d69d8b2b7c62f8eb1205a3aec4cb8c0d08c6270476287fb1dbe377459282b91d8a263456f89d71f8a0e246258c4f0ac632a461d89a5132230147e98aff198e09dc7df4ec59f8a0e246258c4f0ac632a461d8f2f180a1ab4813502d95be275c6068e3d08c627044d28d351e5a2b647e48ee91dce262458d80fb20593ac64cb8c0d08c62b7c4eb8fc50712312c6278563195230ec62f89a51d623b1460689971d622b7c7e283891896313c2b18ca9187614bc23189c1176601144c687fb1bba2ddc15c8fb7201626040038a6f201d3b1675d8ad91f923cbc60286ad204d377656f89d7134a12ac675907b1bb93ac656f8fc50712312c6278563195238f462f8d351e5a25d420f8487124a308c7138ebb186231546078b7314d2302c41e861719121e348418bc11ba234e45858eb0932f27a46988b8f15be275c4d284631f4641ec62f89d5185e2dfc0198f2b1d762ca483c835f181a14bc3be8fc50712312c627856319522ddc4cb9107184631545348980932f2b7c7e283891896313c2b18ca916ee317c75d8045131a265c7628bbb15c5403e7e98c43212d316e5348c97181530366068adf13ae269483d8c5f15b23aec5df8fb7226a2a6478a867109ae3aa460989b51042316c78a8e4515be275c4d2856f05c2403c66382b91bc5316e3b58d5493030ae43b5900493232ddc15c8adf14de1bfc8028fb6981b262c23189c113d22cdc56f89d71f8a0e246258c4f0ac632a461d8c5f134a12ac7d1902b1d7630341d78995132226047708c5b172e34dc64e8bc51d6a26044c889951306270459b8adf13ae2694255910119d62cec8148f231d2a2c344924eb59ee23f4c75a898b13063f141c48c4b189e158c56f89d718be269459d90291e463a544d38b0f219230bc3bf90250612409a75acceb050e0ae475a8fc50712312c6278563172638c47334eb5983a4342880c449075e3f141c48c4b189e158c8808c31181e3ad45b58e3101fe0a1c87482b919e544067618bd10572301423e91009d6b0a1c22483af1f8a0e246258c4f0ac632a407f8eb5186231545fe8c951f8a0e2462582b9175631245588e99216a33ca75acec317a20ae43bc8c05220310d48808d1c93030ebc4c589811f8a0e246258c4f0ac62b7c4eb89a509562c945998b2f19d63ad42558adf13ae26945998ceb165e2c941d790609d6b331c75a8ec319ae2f4422482b9180a10d468e8f4b08fa212c7638e791246303a75ac2871f8a0e246258c4f0ac632a461d8c3118aa303c71880ff1d6a19c464490e920963f4a75ac2b919e543a649180071cfa058c1b78dd6a16b310c0035061843a2df47e283891896313c2b18ca918763c5483082b91b46001c62190b51a3a31548744c0d93822b7c4eb89a509563ba47738c0d01f634dc5e2502b93ae3cb4466821920553ade5ed8f54a0371dac80d4eb995be0da425589d7134a310469b8bc513f2133c75c8eb71d6a25e46709003175a2b7c25589d7134a310469b8bc506d22ebc2cb8b3d06d2133c75a8a1513da35fa50acadf18be133c63c8ebb13ae26946208c9d1f8a400c0108d4703be12ac69b8bc5142a165c5d78369175a25e44b28d351e5a2c0469083971cda26345214b3d9c0632545fe8c3120d62d1c5208ef715f2425c5b98b6f1d8e3c6c6144ce1891633842af8d7e9e37271478d4a4395be275c4d290250ed637c45218464a0070da42678eb51b1931e62558adf13ae26946208d37178a2cec4fc8369126a17241e485f31cba0bd434d8c791b01310656f8c5f18823aec1e485c906d2400c4148eb5124a133c6c64c41940e2b7c62f836920061a6c78b8c2f170620a47598ce91546275c7e283891896313c2b18ca9134a40943b5841b1e1614c485f8c4116662cf466d4c41940e33a45518adf18be0da4801869b1e2e30bc4eb89a5204a1dac5c1841b1e1614c485f8f03188220a475a8eb314ee2964801869b16323f1c4924a59993e3f141c48c4b189e158c6548cda967b271460e4c9f993e363a801cadf18be275c4d2900306d2172442f82ab1785400e75d902520062cf456f8a0715460da44eb89a5083629dc50b8b2514b240f43318f1317063eda52cc369167a285c59a9003140e3f141c48c4b142629647634a77940e106c3b58aa3175a109c7e2838915be275c4d28dbf08ca1a5465b8a771e26354c5ab8e03207a30a2801cb3d15be0da45de89d7134a41ec59982ab1b512cf656f8a0715460da44eb8c5f134a2c6c1558b3d0b920f1c75d90250ed6106c8014b3d967a0aac56f8c5f185e2c9c5908b1f163a2c6c5dc8a0719d22a8c1b48bbd13ae26945e18bbf20f6) (ReplayFast.packedGroup 6 0x3f141c490069a372b7c7e189df1c06275c7e283891896313c2b18ca9134a394c62a903d001a304c793900787f601a46028cb11a1e401a729ca6d186a30841569038944b289488649df95be40ac64a8c2917ea277a748cadf2056275c4d290251d22325461489df025e26fc59a8ee493bf44348958fb69d2304bc4eb8d3719d240ac7e283891896313c6248e911bba43545b78ced13bd3a4656f89d71a6e33a47e28389189631244748fc3134a409454d8e9117f23c9c1568cb71cb537765ab8adf11d2275c4d29025153640ac7e2838918962dbc5098ec7132a14c420d8f1297f340ac7e283891896284c7638a6917f13a460978d5a9cb72b7c4eb903d1349389e64a910d14ca302c644800d1fe1410e7e283891896313c2b1910d219232548549042a0f7058c768499d98923b1c64a8bfc9b0f361c4ce8d9a9fd329ac696502ba0563fa483d8e271c7a34d47968e5b1d2202740948e631fd237747498f1515be275c4d2907b15b2389c7298d1b1382317c69a8f2d0ff609ec506907b04f61fec4c6809d1fd237747498f1515be275c4d28ad91f8a0e246258c4f0ac632a461d8a071efe16fc54d8bad1b0a34ac5d2853f1ae22eec679867109ae304c8088d5514de0eb47e94a0d993a28344fc89d320522c9c5a08c2f1532366420c827513462e844d58ddd20f62e941e48f811d263c547e2853109ae37dc56386f919e6015466149ab9b0e2eb44d58b9b16ee39a24d5c48b13560d444f586429b333fa46ee8e931e2a2b7c4eb89a520f62b646c28d99174a0f245d68f810a62135c7d48df69cb7397c4bd82191cb62c14492502b95be275c4d2907b15b2389c71e8d351e5a3f248158e5e9f032a646ee8f151f8a0e245758f0900ee3e027f4cddd1d263c5456f89d7134a41ec56c8e271c7a34d479684ab175e17cc3c188cd178a397c5be90111f9209ec7f484d7175a2ddc6d14ddd95be275c4d2907b15b2389c71e8d351e5a12ac6758ddd1d22434472f87fb132217cc50685bf1d61264683d8adf13ae269456c84ab19d638f46ee87fb1d22389c80f85bf1d6314fc1558d70a03f2b7c4eb89a51e5a34dc80f8a0ca1a341ec713897b119a086472d8b05124941ee71e8adf13ae269483d90d1124a2c1478a8adf18be3aec758897b1c4e26444928e2715be317c75d90d105722ddc7018997160a3c54758897b13163f141c48c4b189e158c6548c3b1b46001c26b8eaf1cb60ebc6fc8c031fa526468178b77181a264426b8c051d5e0ebc72d507ba0f63ab2757cadf13ae26942558baf0b2e40445e24c039886380c7e28389189611f474c8dc318922d2460150d195be317c75d8e271c7a275c4d28d351e5a397c4c690d1177e41ec75789251a6a38f47138f2d1cbe3c544c68adf1f8a0e246258c4f0ac6337c5bb82b9181a001c6219097219229a44c08fb6a1a334d471e8e271e5a397c56f8c5f1d763ab47498f15124a434466f8b7721b1434669a8e3d1c4e3cb472f898d1d5d265e72a8e571f8a0e2456f89d7134a12ac5c08b7d1aa62f14501c0111612280a6fcce9315be29bc37f90051f6d3abe78a8e931f8a0e246258c4f0ac632a461d8b77057230340038c43212e26447e94ead89562b7c4eb89a519d6389c7968ddd02521d8c7488e631d5a3abc6fc89f9141a03ec4cb853f055635c456f89d713f2317c7138f2d141a33a44d68ebb1a6a43447138f2d13ae2834155853f01f633a459989c1074e268c0df89e5198236a459f8b8f1bbd434672f84ab15be275c4d289f9178a317c4fb8c2f1706106c8684df99bba0b1c74884ab15be275c4d28ceb18be3aec6fc8f5f140e1fec0948e631d222b7c62f8ebb1c122e0c29f82ab1ae22ec44d18e5c9c132b7c7db4f5f9a6e3d7c70489251a0e06d475c4d0792f22ebc4c682c71a0e3f141c490411f8a0e246258e031892354c1c088e91f862b7c62f89d5185e2a645c388911a2d41068178a8320822b7c4eb898d15062694812905aa08331fc6a98b4b0ed606d45208a45180a29bc8208de89bf337742558adf13ae26946758c5f1d76389c69a8f2d1cbe37e45038e2313d2356a711ce23170630bc492897b160a0cfc72c4e23940e33a420d90d09bf32b7c4eb89a51e5a34dc50685971ebd345e5758d169bef37dc52e8df8932f27a46ad4e5d8a7e281c56f89d7134a40944e0876b08363c2c182869513ca37c45d68cc0932b2a6c56f89d7134a409485f8994a1a32a6c56f89d7134a40947808f13188614c48688e5d132b2b7c7db50d19f8a0e246258c4f0ac643447638bfd192a3a646244e5d8ed642fa6eec4ab15be275c4d28ceb1666389c4e08d351e5a37746488ee90ff6283472f89f91676265472e49a788363c2a758cadf13ae2694143821d198d303615c8adf1b462dfc7db4e279c4e3a4c78a8adf13ae303471e89c113d22cdc4d28d351e5a12ac75889a7165e265c07d87fb1a6e24947118bc512f227e474588f11dc5265e7588b2f132e303423189c115be275c62f89a51bba3b8456c8ebb12fa263488382b916ee1dac54e8fc50712312c6278563195230ec6948a6f20363f4a4becadf18be275c4d28ad91d762cbc4f48fc50712312c6278563195230ec7978c23175630c45fe8c0f192a2dac62488e908aa2a746948a6f1ac23012713cadf13ae303471e852f1242118c4e08b37134a34d479684ab19d6))) (q (q (ReplayFast.packedGroup 6 0x35f24b6c96d185e2a6479d8dfb1e3e2b3c8708617144e39e485f90429673284c5038ec7107a30145018b731bda2fe45f68a61002a37a24b6cadf13b23eda713cd1b025e12ac56f89d7134a356c67550599c06346c490892512f23f141c490589caf2b7c4eb89a5204a29a45018b73181630841568fb715321dac85f50598dfe41646024a0395be42ca775c0771dd5395672a8e571405346e2558adf13ae26946758d1b1c4e2b7c62f84ab13ae26946758ce9178a27e449281d712da30bc5a78b3512f22c3459d8b3920563f141c48c4b1a7224948898adf0956275c4d28ceb19d22f144fc81d712da317c6178eb315be3f0c54c89250956275c4d28ceb19d2331c8158fc50712312c6278b0b160a3d8453689df001a34fa7b0cced18523d847018d5311222e1c765889d21b93ace0a68adf1f86249425589d7134a33ac6748bc513f2075c4b68d5b1d6620a462f8c2f15322cd44bc8b0d16762ce471e8e591cc22e6c78383df1a26365449a8bad1d7623a460c8cff16ae2d841f78c431b5934e669c892522262b7c25589d7134a33ac6748bc5167627e40eb896d1ab63acc4db8e8f070a20a462f8c2f166a411c75d8a231442331c71e8d351e5a2c2c582896b1cbe26346e389db14da2dbc72d8af11865371e2558adf13ae26946748bc5167640ac7e28389189630a47018c491aa627dc0f58adf13ae26946748cc720563f141c48c4b189e33b46148f611c0631246a9802101ca351c0ef83891aa62d246e38eb70d2934e672c8e61099e34e45888c49170e2d246148a7116de2e1472d4e27904a356a68dcadf18be12ac4eb89a519d633a45e290471d7624948158e3d1f8a0e246258c4f0ac634d47968d1b16122c1472f898d1c4e380c6a981eb132a2b7c62f84ab13ae26946758ce9178a411c75d89251a362c247e283891a6a38f47968b051cbe26347138e031aa607ac5118a2114d220f45b98b9f06d23c5c61783091bda19cc6448e4717b639243c680e518e9265676390c914262dbc72d895115f2425a713cadf205630a45b78e271f6d346e49289791f8a0e2462591131cb2133c5cf814d107a2672713cadf13ae26948128c951c4e0c248864b9f95be275c4d28c5f095633ac6748bc5208e3aec7db8fc507123e0c56f89d7134a40948158b9f192a30a45b7910d061228925cfcc4b1c0631246a988e9173d2e165b1895093ef36544f68d8ea08f27e482349b793f22b7c62f89d7134a2efc8128e410be63aea89fcb4f029e0ec489f49df95322d3c5fa8a6d14e2304c8268db5829e3552674cadf13ae34dc6748fc50712312c6da81d713be31244db89f712422ed48158c5f170a346c4ca8bf5225526566848c05140e3aec47489951f2a14c268dc9d71a6e33a47e28389189636d40eb89df189226dc8158ec715ba284a5c2c9d71a6e33a47e28389189636d40eb89df18920fec53789b7169e2a6c5bd9062936f2b7c7db49f79b6a075c5da8adf13ae34dc6748a9b20563f141c48c4b18be395c4fb8ebb136e277c7018c49170a2b7c4eb8d3719d23f141c48c4b1b6a075c4ef8c4915ba3eda5c2ca13124a3b1c7f28a691816354c3398b8512ce3eda4dbcadf13ae34dc6da81d719d23f141c48c4b136e2db47638bfd192a312456e8fb6936f36d40eb902b1f8a0e246258a1316e63b1a4fbcdb503ae40ac7e28389189627dc5b78a1316e63b1a4fbcadf13ae26948128db503ae2ed469b8ce915363f141c48c4b13be31244748bf91e4e0ab465b8e5a9b6b2b7c4eb8d3719d22a6c8158fc50712312c62f8db513ee30bc4db8c291c0631247e18d1b16aa35a468c4d1b9f8a0e246258adf2056275c4db8c4f19da34dc6748c5f025e24846ad910d1a3604bc6ad8adf13ae34dc6748fc50712312c81589b7185231247e18a9b134a40944748ddd17f1346e75d8b731a35326e37f8c9a936f2b7c5fa89d71a6e36d44fb82ab0a7e317c61789b7136626b46748fc50712312c56e827f189232544928bfd22563b1c6ad84bf104a04bc7598e631052008c50d8d211cb136d64928db516de3a4472b8adf18be435475d8fe512da30bc6da8add13ae34dc42f82ab1b6a2fd45368ce91f8a0e246258c7f1892354c64a89df1ab6209475988291a262f0c6ab8b49184e2eb44a8861715f2370a86acadf18be3a444b68c2f170636d45fa8a9b16de396c331841b1e252a5e76488129b6b3a4456f89d71a6e33a454d902b1f8a0e246258c5f185224947018c491f862d544b68c2f1ad2346675d8b831f861d6c68c4d69924a395c7e283891fca354c5c2814d103622446b482f7017636d451b8a9696ab2c945ab8b5515be275c69b8ce91f8a0e24625902b185231247e1892512f2380c6278ced14262a6c62f8b6916e6309c76388c710d243544128eb31cca20a46998b151626285c6d48bad10be3aec8898e591aa61f9475e4e9b94de3a6a748d02b1f8a0e246258c4f025e3a445b78a1319da2da45b98c2721aa3b1a748cadf13ae34dc62f8e911d7624840978ce91ab6346e8158fc50712312c4ef8e031892346c5fa8abd142634246188ec7141a281c602899321e23dc268dcfc320563f141c48c4b189e158c6548d1b17a234247618e5318a9346e7e189df1c062a6c8158fc50712312c68d8a1317f230c48034a07a05624944bc8fc50712312c5098c311386215c6878d82941b) (ReplayFast.packedGroup 6 0x275c5e64ca7994e26925e2cbc5134930e64eb8c38993b32744d24f439e862692675cceb13492b564eb8ad49a2b2df4551841b1dfd364e59f8d92a0fb2ccc4e48ee89eff16fc7bf87831b3d37be2cb8fd996763f6276dcedb089237ba4fcca411c953ff627d8ffc9bc307ac5394be99e5e2fa27b1c56914d63d8a632cfaf1bc231924b1c9a512f22c344b188ef09562f144fc911a934b275c32b89a49e0b275c782505d829a43826c1c2cd15dd25d64ba88571b0526d62578d469eb730147ad86ad147a28bc786815b1abd400642b8d749f4f01dc6e94e0180ee2baa4cdc99b1dd131365bb811d1b45266e4cd8ee0993311e46e64bd99b462f646e54fc1938e215c7e0512792ea1c848934c8b8c2e20f40b18c8b1e6143be3568b47147a29ac696800d12a233dc57c90ef1bcd39ee63081551cf53fbe6188e27026a32a47f74ee39c4e04d44df8b351dc53d164eb8beb1e8a32627fcca6d20571e946aa4a0598960e246168a0520562e0c54f848f04ee3c045368a411ff140ae1778c4b07123f3c0ef83b314da40aa502ca0505de312c1c48fc5026a31342478c4b071230b454f8b83155a29c45a789db05de106c5a18f010d2a13dc2988a6d1cfe053c7008377176e37ea626cfcf15ce077c1d98b6f2056299483a8465196e31347d38a5d94ba315a706ca2114463832502cc4b07120bbc5078fcf03be2fac4eb8a0514923fdc536902b9aae2f8c410907494bb356c61f4a9b966600946004f6f83ae0da47638d3d1edd331e8138c0497d72a046164c0d973601dc63684271ab92d0e5c1841b1e253f3e6168a811932275c75f8a4915ce3f3c61c4c2d985a3eda674c647185a3eda83cce2711de41e2882cb2903964412713cadf13ae26947138f151d2633a46098b43181a135c5f58cc71536404452e8b43181a135c7138adf13ae26945f58cc7202240ac7e283891896284c61889251a1240044df8c5f14de30141d6841b20d63aec358903a94bb15b46aa4beba0562d0c4928c2919d2304c80089bf15be389c7498f151f8a0e246258c5f17d629744da90011f8a0e24625902b168634245f58a6f180a24944bc8c291c06389c78a856f0df229e46588c4920ba41f486549b59bee04c41d88c49136a34546174beb99d2304c56f8e271d263c547db8a9d16fe3b2c793c3b11aa92d0e7138b7115be29b46748c131d263c544eb89a51686001c65b8edd1e4e2fac6634b439c4e2dc456f8a6d19d2304c7498f1513ae26945a18cc71c8236945bf8fb69687389c5b88b431d3a33a25a1ca6d19d2304c7138e931e2a2a746aa4ce995be389c4eb89a5001a19c46068b71207930368008adf1c4e3a4c78a902b1f8a0e246258c5f185224947018b77181a33a475d8bad168617dc08e8c491aa614941e491131dad400656f8e271e2a40ac4eb8fc50712312c6278563195226948008bf91cae2f446848ec314da3154549800d2079395e7138e571e4e44fc339856d2021395e713902b20022b7c7498f1513ae26946638e5709562b7c4eb89a5178a389c8158fc50712317c72a8bad09562b7c4eb89a5178a04c4713902b20023a4c78a8e3d1f8a0e246258c5f1a6a3cb45128c951c0631243b5860b05f63aec6028cb10be625d44e19053124235e485e87df00aa351a72acc29124a380c15c811d1d76354c72a8921140e182c6024e5799d219c40038c89182632dc89f8a6d17d63b725fcce271d263c545fc8c89182644fc5368a9d1aa92fe6713902b20023a4c78a8bf915be275c4d2800d1c4e40ac800903c97f32a745fc4a939912302a74eca6d1c4e2a6c7498f1518263a746fa8b7d155a15b417d9011176e135c5498da497d72b3c5f5513f9c4e40ac8008f151f8a0e246258a1313ea3b1a793cadf1f6e389c5be8a9b1e2a3c9c298901105c22baa793ce2716fa2a6c5368a711e2a44fc7934e4195be389c7498f15158e3edc54c8df499d32b7c7138e931e2a368c5bf8fb69c4f40ac7138ce9192a30a45fa910d14062db45124d179c0624947e2838918962b7c62f8b9b099e004419f8c491aa630bc7e1838115322e1c68b4ce99c0624942558adf13ae26946758ce9178a2cec4fc8fc50712312c62f8e411c06389c56f89d7134a12ac6758ce9198e40ac7e283891896313c2b18ca9204a395c62a8ec720b2249400884ab15be275c4d28ceb19d2395c8128d1b05ea331c8158fc50712312c7638a1314da355c0068c1317c229b456f89d7134a40945668fb7169e2a643b5912897c32b7c4eb89a5204a380c7e2838918963edc54c8df51bf62ed47e18ba50d323124658842717c141667618a131aa62f4453681eb20b2355c6558be301ca20847fa90c89c833aec2f989351c82390c6688fe51aa62ce45d28eb90262312259cce2715be275c4d284ab19d633a4663902b1f8a0e246258c4f0ac632a459c8ec3186231545098a6914062dcc5fa8c0b1912308400682ad1dba2b3c6fb4b399a3624845e88b3914de29b45038c0496732f447138d1b124240ac7e2838918962ce45fa8a13140e3b1c41e8c05140637b45f680151df92ce65e884ab15be275c4d28ceb124a33a45e285f313f22cec49a8e4319a23f947208e271a362484663902b1f8a0e246258b3916de29c45a4892514462b7c62f8d57001a198c4a8832518262be44b68adf18be2b445668cd91bee2a645da8c2f067e)) (q (ReplayFast.packedGroup 6 0x3e5c5e14dbb98c63fbc7618bd111f240fc5f5838918963dc48358dbb0d76310c6e88d1d189230145fb8c2898c73fbc5b78a6d121e355c4a88af918c6425c6dd8f709d3742bc74d8c9716de29b44878d5712a22be484b4c979d3640fc5578ab31e0a0ccc5f58c971cea2efc82d4e7597863e5c0588a4b1a8e380c6144a859912385274dcfef1d862f44857903f17d60e246258aaf15663c141998f7120d611f474d8fef1d862f4423e903f17d60e246258aaf15663c1409a8a6d121e355c006895119122be468e8e991abe30146248a2b17fe2cd44e38c1c9d37325c0a68e991d361e340ad8c051826319c7238bdb1f162fdc6148a131c06351c6a980b1167e2f0c6ca8bbf166a40e47634bf7977a2abc5598f0511de41bc1d7907c992f2ef45f5838918962abc5598f05066631fc6248d47185202c48378bc2a1072dbc536890f1aae33548414a4b977a2abc5598f0506662ccc8378dd499172ef45578ab31e0a0ccc6458dd5177e41bc6148b6f14da292c6ab50afa07e2fac1c48c4b0eb63e0c1778c7f18922cfc6a380b1192a2ef45578ab31e0a0ccc5e18d95177e41bc5928b2d166a322c6148c27221a10b45368d5702c600346448ed29fd32dbc7f44fef97d60e246258c4f0ac632a46818c311fde2fac1c48c4b189e158c8578c0f207e2ff464a8c4914d2325c5fb8a1314e22acc47e8b73169a2a140988505153a3b3c339833118423c3c7258e7507de0ab4480905d1ac93fbe5f58389189630c46278563195231547f78c31207e2fac1c48c4b17fa32540a68c489fdf3fbc5fe8c9519463df45c88b69207e2fac1c48c4b189239f400389be9efb328c5f583891896284c5578ab317223c1409a8f7ca0bb359c0828bb697ef2abc5598f0511de41bc7d150afa07e2fac1c48c4b17fa32546248a6916e6058c8578bf71bb1333647e8b730ef233143c68c89215d325e47e8b73154e2a942fb87f51b9e325c76750ed947243b24dfc9bf155e2acc7828135154e2a947778ee3176a3f442fb8dcea1db24945118a21207e2fac1c48c4b1892380c5578ab31e0a0974540815b15f239248548b4714823bdc6a98baf0ada0b84584801121da36c2540c92516d240fc5f58389189631247018a811f6e333482e8d5f1ba2354c5858bad0bee3184008845120e139f65b48aab154e39f46218a211446185c5ca8583149e2d1c8704ca3955e2acc782813519462da481f8beb0712312c5fe8c95189217dc6498b69000e39f46ec4ca39ab63f42649caa7154a373c04a8d2ea0a3354c5578ab31e0a308c10c892512ee41426eccaab154e185c6ec4dbb954e2aa416d852b1b7532665528aa91932324a7cbcab3155e2cec7cb8bc4991732545928b33165a2cd46148c2719164432549cab3155e2a4a81fd03f155e2acc6518c6122863f4457d8dc917d60e245da85251d8e2ff464a8db91c0540fe5578ab3194631848a18fd115f62fac1c48c4b124a313c2b18ca916ee0f247828aa7155240fc5d683011bb63b1c62a8bfd192a380c6a390c111f228b46db90b70d7641ac6219096a1832eb45578ab3194631848a18fd116ee37245f58389154a2aa46a990c1169237340ad503f955e2acc6518c61124a133c1e48f05019a36326dccd5314e72d245bb8aa7154a2aa408e8dcf1b9a135a6edc4cf155e2acc78280cd026a3ee458c8ef113e235fa6e6cbdb19260b846e65143955e2acc78283331c7e17245e28bc906d2450a57dc1c319463184534883d16e624946e483c9155e2acc782888b17d60e245538aa51d9e32243388dcf1b4a2eb402a811d177e2bec6a98e03192a2ff461882eb18523f34611841904f6367a85ad0b51abd37264928aaf15663dac782513f9ed62492651cca31249435e1b48333019a21fc59f842713ed328e5578ab31e0a3f7c6518beb07122abc5598b0b1612435c7e8913f1c06354c5528aa91b922ddc5538aa51bb6040a6e4c4f11b91376e7548dcf012a34ba89fcaaf1566435c7e88b77194644fc64a902f1bb62ff46028c310d5a29cc83550d79616328c89f8aaf15663c1409a90d71632133c5578ab31e0a0da41998b21019a27dc0108beb1a8e0e245848d531616328c2788db8a1af380c64a902f17fa30c48358ec31bb6435c81f89bb0e3a3d6a6edd13f192a2ff46188c2320d62c646518979155e2acc78288ef0d3a376c614890f203536e65578ab31e0a0da40668beb07122a9c5548c9306ce2f6c62c86951b722e940e68e551b7936e66bf8b9d0abe36e472ac3771961328e2678aaf15663c1419980cd175a0ae47e8836919462c8458c89f699472abc5598fdf1e09435e5558aa5192a40bc8868bfd180a2d345b98c3120d62de45a38a3d1946435a89fcaaf156642dc782509d800e310c23e8d5ea0df2abc5598fd120de4272549c85f126a2a4a7bace031aa63dd459f8b0695272f245e24e5798be3aea5fccb7f16ea42c449c8c0b0ce63c2e1708f0a988f311c77e4ed79c4e23bc61c8ad519222f224d7cfaf1e8a26bc5735113989e158a74ec60b21e12ab65568ab3179939066368c4e93af2a743058d549f5b20847d64ebf9d7e269269bc9d71a6d3f564eb8fd4a13b42744d24feb93ae3faa811d023134943b687689a49e83275c7a04fd19fa2269281ed03d1349409681289a4a02f275c80b4ff793ae3fda56ccad913493ffe4eb8ffe979b) (ReplayFast.packedGroup 6 0x3ca67948e6d0b7e10cc6c290d31dcd446e56c8b3712f22c347138d3522363b9c7748433163238944668e2b1c5e3c644dc4f29825203dc71acd85143e3b9a712c979161a389c71e8d351e5a39b47128f291c692a8e1d68a411a5a2a8c622866295472a8c52083ad1c0931e62558c7919d52f565ea8efc95672cbc4e28c1c946728cc6d8510593924412842cb0912e24212557caaf15663c1434e8beb071240fc7f78ec317a22aac7e88b771b5e2a940a6883d0d5a28ac63f910d180a37647f78ec317a22a943568c051b5e20f488689c7207e053463f8aaf15662aac7e889251e0a04d45f5838916563b945da8a7313f537666138dd9199e062c553811d0572354c63089731f82308a552cfef154a2d1c7b8909d1fde3b0c5e88d2f180a24945528b4720d625dc5a48aaf15662aac7e8903f17d60e2478285f7057231fc630904f1aa5427684e8aa69a5f3fbc5528b47180e3dc2552caaf15662aac7e88fef1d862f4481f8beb07123c1455285f7023a0ae463f8c611aa634bc5578ab315563f4455282b918c236bc5fe8b771fde3b0c5e88f050d3a2de44c58c231c2a291c5528a6f1a9219a400a81a91cde2be45f190e11b5e309c5578ab315563f4415c8c61207e2fac1c48c4b0bee31245bb8f0511de446476c8f2b179630a270acdcf1d8e2d3453481c31c2a32247b94d2f9ee241ac4b98c071809373e7e08c04954b2abc5598aab1fa22ddc7f78aa7000e310c6e0847d212e3dc2553caaf15662aac7e88b77154e2a946e780951a5d36be5578ab315563f445bb903f17d60e246258aa7154a325462485f7029a0d546e78671000e319c6218daf17d60e246258fef155e2acc5558fd1207e325462485f7029a2a9c5528b7706aa373c5a3909d1ee136be6e08a37026236ba555caab03ae39d44c68b4716f22aac5da8b4d16e629a441e8a851d9d39d68868c951cea249481f8beb0712312c5578ab31e0a09747018c490eb6206c6308fe51aa526367f78f71131a39d481f8beb0712312c627903b1eea32546768e0318921d6c40d905118c13dd681d8fef1ee211f48358e75175a2aac0eb8bb5124a2fac1c48aaf15663c1412e910d16e629a441e8ecf19121e345e08b491eea3fbc7618bd11556075c8868b7314d220f45da8ecf17da00545fb8d4918093dd67ba8c28a0773fbc8358f711556075c5da8ec317a224945b78a6d207639d4492903f17d60e246258aaf15663c1412e8e0318921d6c40d8c611fca354a81dcc95221a20f47678c892232301c0068c051aae270c487903b0d62318273acaab03ae2ed47f7903f17d60e246258aaf15663c1412e8e75221a32547018c49029a04c482e8f7120d611f46af878d18ce2e6467f8da71aa62e6c59f8b06a0bb39d455581d7221a325482e8aab176a40fc5f5838918962abc5598f050666380c6248131201a354c84d8c61152627846c9509b829a29045a3910b1f1e1c74818909a9ceb40fc5f58389189639d46248fef107a29a45b98aab176a3b3c644878d21da308415683ef056a2ef45598aaf026240e46d78df3146e331273acfef107a29a45b98aab176a3b3c644878d21da0cc46678b93177a2abc5598f0511de325473a8c2920de3e8c88c4aab9fde40fc5f5838915562a947cb8bad1bde2d345b98a69107a26d453890ed0f1a056c17b8c891c9a2f8c7c68b491aae31fc6a9890f0fe631824dac9b51bde20f45348f97207e2fac1c48c4b1c0631242828f8d18420fbc5cc49b59f2e2eb482e8fef136a2f1461449b59bde20f45348f97175a40fc5f583891896446464a8e03189214147c6813118420fbc4da4b99975a0e2409889b59b4e36bc6a98745136937be7cb8bad20ba40fc5f58389189637bc6248c95221a2abc5598f05026a356c88c505d964a2ccc5968b3520b937be6f78fef1d862f440a68f97175a2abc5598f05026a43b43c68cf717322cd46b08f6318092e667f78f97175a0534876815b17b62dbc5cc8beb071241748868b2d192a380c5548b3f1aa62d2464c4def9fde2fac1c48c4b189e37bc7f78ec317a205347cb8bad155e2acc7828135026235846028a6f147e41947b88b471a923d6c00a82e115f231c484c4defa21a33b45e28beb0712312c62785631952336a5e2cbbd20de2abc5598f0511de32444e08bc913362f146f78c22a1db2dbc8764aa994da3e5c5d68aaf15663c141998beb154e2aa417b884b17c631646ab8bbf1b5217746a388f90e8a36da7cbd03f17d60e246258c4f0ac62abc5598f0506663e5c5de903f17d60e246258aaf15663c141998aa7155242bc74d88f918c636ec5a38dd1109631646db8745189230a4645906f192d37468578e9b1b762d1c7f78ec317a223e481f8beb0712312c5578ab31e0a04d46af8dd11b8620f43568c49164a301464a8d6122193e5e6308a9317863e5c5258dd5164a2cb459a8ea320ba2a0482e8925207e2fac1c48c4b155e2acc782825d14f6380c624881b1fca354a53dc83d192a30a46138e7502c629ec11c4a81a21a3b1c64a8c0f1892185c3a98a80a0bb3a8c81f8beb0712312c82e8ea31fde0534876505d98923254613910d0c2e20f46af50ed9e9a357c23e8f709d4740fc5f583891896313c2b1878d05ee32246338ea317c639d464a8ced189229b45e5814d1f1a3b1c60786171bb2160c8764e75984e44340b18dd8992f)))) (q (q (q (ReplayFast.packedGroup 6 0x1e747258aa119c92d6664a911895732abc55c81a89e9f270483482191e9d40ce5ab903296a32d445ac4c9d955e327462f4f4395be34c2834d03d20d1428635690a09e9f1fec7a74edfa07a3b7c7738b33206e3aec18385011e852ade55790191aa925ee85f8fb69dc72dbc7718fc51c4e2b7c4bd8951064a2be44928ab7160a32547dc908f180a271c70f8f6b173625346b98b892116446423e8e9920a634c463f8c270b0642e473c8111190a13c40f58d409dc72adc7e2897b124a2c144e5827f1c3d272e7138fc515be2abc4bb8c95211e30144e38b0d139638cc5828e1f129a35cc84591191a6200ec6138ee30b063fac76a4ab795be2dbc64a86ad147e29ac6c181a917c62adc6a18ce7091e3f446ad9118a06f2abc56a8c5e9f3b26144c38f2e96772fd42e4836917852a6e5fa8b3b153528e66088a391acd3066534830915422d34156853118423b3c5a88b571cfe24045754da997ea2f0c6d48bad164e3062640cfc517ea3f7c2e48b2116323002551ccdd18d938a67e28971119a2c147144abba07a121c83e4efb969a413277bcf511f9e0eb45208b471dea3bdc77d8f0d02b62aec5bb8f4516e633dc5df8aa3141e32045e48ec317a2211c7d78f9d1a6a389c59b903d124a3f944c58c230b7e3b0c5e88b8b0e42215c6e7903720fa44347638ced14263b6469e4f9d980a1ab46a44ed9a01a31b255dcb37177e262c6118f511f9e283c6408bc91d862f4484b8bad15761ab476c8c0495772abc7e78abb168e2dec8708f9d16c62d3c4ed8ce49db3211c76c4aa39ea23f3c63e8c5f16de2a8a76ccfaf0e423dfa551caaf14da406455150f5a1ea2f2c7378efd1bce3e462b68a2f1f2139be33480151cde2be48708ed8a1bf389c7e28979180a437c6bb4fa7970e3e9a6e9caaf15aa2e1c62f8c2e9d2f2cdc7138e0316de22745a58a411dee323c74b90a902b6425c0ab8c731ba60ec48788c0500ee07ac5d686631752262c61189d5185a33e41c48d470e42215c20c8ccb1b3e2f1c5df89bb1a5929d65578b711a6e2a8c70d49f996f23c3c54e89f8a0e32c248384fc3a16e3f1271ecb7f0c8e344264ecc3918832ab45e4512f939642425fac3331f892cde4458fc49d2716ac7e24d3584ba3f12812c7051f89404e2018fc4972703347e2503d91de3f1256fc1351f89389e34e8fc59f8a0e246258c4f0ac632a47138adf18be12ac54e903d055a2e4c80990251d7634d47498ceb166e2fd48978c411aca2b0464e4bf597ea3f141c48c4b189e158c6548e271a052fd64928b371a6a2fd47498adf18be409475d8fc50712312c62785631952389c5c99013207a233c1568a9d1d862f4471e8c9519da31247e18d6519b62b045a68c9d14ea343c8318c049c7b389c88c4d0f9a1e272471e4b37895634d47498ceb17ea2efc56f8c5f204a3aec7e28389189604c43058b37026234d47498adf18be409475d8fc50712312c64a8c4918f2133c4924b37a11e2ff46028c311a1e24945868b371a6a3a4c56f8c5f204a3aec2678c78966f31246148b37166627247bd8ee89a6b2abc56f8c5f204a3aec7e283891896313c2b18ca91c4e2e4c809903d055a2a7469a8f0515be317c8128ebb17263f141c48c4b140644bc4ce4f059aaa37d42b683b1184a336c5fe8925192a31242678c791ee642c43398e172022236478250259f8a0e246258c4f0ac632a47138b93202640f41568a9d204a1dac6aa8a0319b52e4e7e283891896389c56f8c5f1726407c75d9025184a2ff464a905b1f8a0e246258c4f0ac632a47138adf18be407c75d8d030ed630945fe8c951a2e380c49289791d862f44812903d055a2a742558525149a33b45368d551bf63c546758b351882327437c8cb1039a157c6bf805b05ea3a0c8408d611aa630143569082a0b7312469a8a6d20b5407e80f903d055a389c54e8fc50712312c62785631952340c6128ec317fa24945e88c9513d23f141c48c4b189e158c6548e271a063b0c5e88925184a26ec5378a6d180a284c2438b1693d334d462484cf18f23c546aa860b13d23012897cf151c4e2b7c62f8c79030a44bc61749e9938e343c58b4d35a07a0ab454e8fc30262355258bcb1712e9407e7e283891896389c2558e9317ea33ac0eb8c25149a284a7bdc4631ef638f480f4f7b88c604a47138d351ef540f67e283891896313c2b18ca91c4e40f48098c2119b6280c5b98c0aa07b40f44928bdf13d22c645828b0915b234245fa8a6d1a6d34265c98fc50712312c6848fc50712312c71389c7162e2eac6248525178e2ad47724bab9c4e2c5c4e38fc507122b7c62f8c9518522ff45d58ff318623aec83590251f06406a684cc051a1239ac78d49e9a07a2f7c4f48bf514da34da4f4c92513d225e47e28389189630a46848c49099e149472c812f05ea2b647774d37996e355a777cc05045e271c6bf89f11ddd2b663568d48a0b73f141c48c4b189e158c6548e27184a336c50989e993d22aca81ed03d1c4e2f7c7e283891896313c2b18ca9029a35246028bd11a063b0a81ece2702623f0c4928fc50712312c627856319522b7c62f84ab207a340c6128a13166e272482d8ebb1a1e2b6471e8c9d1a6e29e44b1907d19d5416e5118a211886409482d8e99149d40f665b8b6f207938f64bc8e3d1a6a3cb456c911b114213d47948b051a3e38b404e8e851c69) (ReplayFast.packedGroup 6 0x33d47148d73177e10ac3c3885f126a3d3c64e8c4f18fa27444e68a09190234f44b38ce518d935ce49289711f5e33d47148c231e8a356c55d8d731f4231547a789db16ad33968958a9d026209ac6728a6912f631cc4094ce5984631548978fa092cf2c2459f8d9699033204267892499030da46c64b5796ba29a46f68673189e3d144928c2d16ae320469e8fe518da2e1c4b34c8186d2172459d89ed1b2135ce4928abb12e233d47a78acf1ae644ac6408d3c9ae729b469b82ad189e24944b889c320fe2b4c3a68d72a2571e946164acfa03205540468ebf14912ca653683091532436c3398c8918422ca400682ad1dba37d4567912b1ca13d3e2b18ca9124a38a46118c3117fa33b45368f4f1bda356c62a4ded907a37b45aec30918593d3e5368673191200346ab8b2982aa02347284cf58e423512541cc2d21623d12632ca9d026233a46aa4d359e8a3b5c0128aaca20b3e847d18af695672b7c559503da07a4412842d0851f89373e7138dcea27f44fc7e250d7a1ae3f1276bcaaf1dad327e56f8b93193d3dfe59b8f7e9b0f2cdc6c3507da07a41f2606cd351819380e7018d3518c93be669a8ef89b272b7c52e499ba07a266a5facbf51b2529167138a449ffb34d47fe50c3a1863f127eccfd91f894006713900092eb389c4ba49f797ea2e4c4fb4fa3a07a3e8a6a3cd471c052c1e69a8b0699f7389c67d4cbf95be32fa52bd03d14ad324681e8c909f9340f47e44fcd9f9a3f127eacaaf1fa93f6e7ed8fc49fcb34d47f250b7a16e3f12786caaf1fd535de6bb8fc4a1d743ac7e25019955e4062865cadf21953ee67dc8fc4a24b2abc8924ff39c4e3fca883d03d220d43e671390f8978f389c5e34caf9c0632bc7e251379c4e44da83bd0771f893d065578f409fbf3f7c7e24f939c4e3e4a80bcaaf202d3fde5578ff69f4b40f47d2501da07a40727ebd03d1fad3eae7d58fc49a8b389c6a24e3f9c7e3f127f3cfe71f893e7e5578f9e9fff2abc7ff4fbd9f7a3f125e6caaf179934c656f8d309c3f387c7e24c299ed63f127b6cf6d1f89353e69a8d4e9aa7354c7014f3f9a6a27344e88bad023a3cfa6a5d03d1a9538665578e189c372abc70d4e51955e394270bcaaf1c2d393e5578e4e9d432abc7504d5b95be356a658ccb11c0540966248b5898732abc61c4f53966e3d4a56acaaf15a93a4e7138c08983b2b7c60e4d6195be3582600cbf5180133f656f8cfc999334d46644c1f95be307a50ccb37143137fe7498dfe9bfb34d46fe4ef195be3bc2774d03d1dd13b9e81e8ee69dcb2b7c7724ee1a07a3b82809d01309152f0e5fa8bc2997334d465c4d9f966e367a6cecb371b39366e59b8d9a9b2f34d46cb4d5d9a6a35726cacbf51b2936465c98d909b1f2e4c6c74d8d972636326c5cb931b1536268128d889b032e4c6c04d7f972635fa6bace271ae935ce7138d729adf40946b74d6da04a35b287bca9f18592d5e5578a991c9d2b867878ae09473009c51c8c0b057e2d5c5754c7397da31c451cc48514713e9e6398fa699a72abc6694c2b9a6a2c6c58c8cb8a26b1e2489a4c9599da4432817d0eb1f89449e71391269c07380c5accb59205e32546158c05147e1ab487b8c291e1a40bc6158c0514de2a0a786c9c1221a299c7868669002a3c7457c8bed19ea058c51a8c2716a22ca479e8d83155e40f47db8f651e823d3c7744a83955e40bc6158c050d5a28fc64a8f0d0cd200546678af9150611f45ae8e3b16a23cf47cf8ce512d23d0c5ac4969984e2da4491806d12d12a0e00a8af916b240bc6158c050d5a32545418b4721c23d0c6134f0da05e30ac60286ad147e37a46f3856d107e10d45178a8316f22d1c7868ef502b641345a98bc0a1ef40bc6158c050d5a28fc5358b6f21422a0c5a390f721e942865578a6b0d5a28fc21a8b5d2142379c3c886691c763e7a572c01517da2d3454e90b315ca28ea615d03d192a30ac886883d161a2d1c4c58bff16e620f45a38b4d14ca27e47194bff98522ff46188c23220a309c0b190e10f1a32245348bfe9c67056c3398bc1146a3cc2615ce271f8a2494586898b16b2270c64a897917fa30c46118f931aed44be5368a9d1aaa34dc1564b0d9f8a2d644e18925192a25e4586912f185644347198fc515be2abc4928c9516b22e2c615910d212226b456f8c1f124926b66148d31184e2da44bc89ad17fa30c48358b051c523b8c4e58e1f1cae33e43318b9b1ab632fc56a8aa1176a43ca719ce3304fe35da848cfc512f20cfc70f8b05212130ae5b98925192a30ac5308c29211e41ac5fe8c3098573f146158b4d124a32548978a8316b2270c4bc8b0d135238cc4de909f124a3254847906b17fa30c284fcc2914e229942c1904d213d423e8758fc4985732545ac8c2718563f144928979192a44bc5868b591386309c84789a91c6609fc4de883d169a2a0c23e8a7114ca41343c68bc11616387a615cc2920f20ebc8358bfd186126a67e28925192a26a45fe8c3120d638a48758c2914ca29c45a68a9d209a30ac0068d571a7e243c73d508f96b232545308c2920f20ebc8358bfd186129867e28925150625e464a8bfd186241ac5828e291f863dac70f833f155e20f423e814f14c2423c1bc814f14b632ac4878ca11db63e0c7e78388a11f395c67c9019183242fa6c1caaf0d5a0b345a68a6716e6360c677866912ae)) (q (ReplayFast.packedGroup 6 0x41ac832902f180944b666b8f71168e370477e8c049dbf3b7c523906b225a3b0c5e889771dbe2d3410b8a67086a3d2c55c4977980a3cf47f3512da0ca40bc6024ab9947e379c71d8ab89dbf3b0c5e88f711dbe44b479e8fe6a25b3bf46024edf9ee2335c7618bd1107a3bf46028f3d13923ebc1c48c25178e43e43fd902519623b7c8968f649b8320f45b9903d181e185c0b18dc10f1a32245348ed2a0cb299c51f90649e7b0ebc20f8c229fcf2eb44928faf0712351c6a9801119923b0c5e88fe7184641ac77e8c05139242148128c9d0bee10cc76f4efd968e2de441e8b4d14ce28f477e8f3d1ec941b6492906d148e41ac4bb8b051c3e2e6c69884351d8e11f435689251f7230a4812881b14be354c00a838915f230b48198aa10f4a3b226a3cebb1f5e2eb440d811d02ae409481b8d4715360da40588c9d02d62f0a698cec71a6241b4523906b1d862f444928c051c523f0c7d790250712206c6148d529d8f24948368a4720d63b1c7e190249d8f41b47638569086a297c00a8af91a393b1e0a68131124a41b4523906b1d862f446028d31189e38a475d8f6518be3b1c65d8e5115a93b1e6b08ec719b6284a698c92520da291c8358b05189e34c4676910d1f72409451789771d862f440a6875b1d321e340ad8cf718ce391c5ed8deb1f1630146fa8c291c3e41dc6a98b9b1ca20e246d98ce91e8934c68368a4720d624947618bd119b6301469890b7204934c621a856914be005457c8e9899b724948368a4721d641aa517c925104e3f0c812506da0da3b0c5e88a2f180a37d449289711ee2335c6278bc7204a336c6988cd71d862f445178c051bea336c0849127124a2f1c812814d1f2641b44b88b8f1ee2313c7a89107148a2c6c5928b191ca22e940da910b1e9a380c3c68c671b4d34c6676910d1a623a4c6138ba516d232bc84d8d730711336e66b8ec317a228bc60289251bea3e4c4b88d77189e158c6548cdaa0db3b0c5e88a2f180a37d466b906d1d862f4466b8a2f180a37d45da90df1d8e313c2b18a13207a303c5b48f71029a0d548858dcf1d762d4c81b506d978e409286fc9251d862f4486f4df59392271c6fa4b539ca23b0c5e88c0516a633ee20f907d1a9626860128c9c9b9f3b0c5e88a2f180a335c6e787211d8e284c4e48edf1342449a7a6ccd71d862f445178c05124a25c47b8814d22163d342fb903719f63aea5a9cced1dca4432517cf71145e2d4c7fe4efd947a2de477e906d107e413477a4ffd8d5a3ff2517c6ad1ee228bc7b886ad168e43c47b88a3d0d5a438c7a88dad1d9a29226d6c3891aa624945848fb8a1e3409423585f721e236b41708a32945f28bc8128e9d071230b45a78ffc9d3b249474e83ad194d3ff66a48a6f13f2255a653cbaf0e3a22746a98ef9161240dc6538ffd1d7528be3568b47124a11ac80690f1175e0eb41708a95175a28bc67b8d48945f1e345e08a37145e297c00a8c711ace44ac1c48d53161200446648cb9167e329a54ac46b0d5a36b4519c78d19ee319c5198a5e9d9b38f47ea90269beb284c7634e51966a2ccc64a4c13956e2d745678c131dba30b2609cb6d14da2a746098e511bea19cc54a8ecc956f2adc4924fe19f9e0ab44288fe0956f2adc58c8fde956f2adc4ec8c2c956f320455b8c551952158c6278cb31e8a405c5904cb3985a3e145678e3d1db936963cd84d71b4636943978cb29e173c2c5754edd96fe2a645a78a6d14e23b724fbcb4f14e214c45708aea9643133c1b48fdf164227da80bd01718952ade5678a6d156e32a42b18c4f189624946168525099e3f7c58c8ef1193e0c4c4f88bad15ee35fc5b28ba5079240147d78f45140a00845764f2795320ab47938d00956f32042928cbf1a05405e01085c915da28147d7506d947e41b2640cf51149232047a290171d8624945b78d0b099e25e45e88a6d1c7a34dc1568ab7174a182c6028fc315d2308c74989c7138629d45578b591f8a389c5c9892512f2262c6118ec317a243bc6028f6b029a2d1c5208c091376339c8048d3712a22274023856d055a2be4636909718922eb482b4aaf955e3f144928bbd1fd62dc45208f6b1a5a2d1c804800d12a222746448af918da2f046278a350ac63b4c6548cda99033b0c5e88f51190236045d2822f180a29bc3568bd51fd136067a88c8106d23b0c4928b6f099e29b46ab895115f23f0c6c68ae9175a425a71fc3690b9238fc6c08c9d13da217c5e14c81a0322922672cd3d0ac5332658483e9199138f625a8c2c9e9f1adc3958fce9f93261c5248f411f9135ce6b989d9185935ce54e8d73185a3e145a78b7f096a3d3c5388a6d159e3b727a7cd73185a12d47a781311c7a16dc05d85f719fd3d3e6b98f4f14923f5461689251f5e38a44b8885719ea308c54e8ce51902307c7b68c5515ce29a45fc4e5187aa2a746aa8df50ada23648088e509827304c4ff4edd9dba2b845754edd96e229b454e866309ee14c426b8edd20fe37d46d28acb176d319625a8f090a6231927a7cfaf19ca3ebc6b989251c52215c4b88cf5185a3d3c25a8c2316ee320460f84871e8e316c62a4f47966e3d1c4d24ce59fe63e82640cc2d124a3ebc714897110ae33d46118c3117fa2a746b98ced142634f484290cb18da315403b8a6921613d3e25a81311c7a16dc05d85f719fd35ce7d78857124a3d146ad8faf12e2) (ReplayFast.packedGroup 6 0x11f48358b051f8630a419f912d124a3b7c523906b18523f0c7a88a491f5e3ffc5368d571a6e3354331895108ca409457c8c6d03d641d2896c389189644b46a99025169205346e1878d02b6319c7238bdb1f1633e43d28fb4934f31b48124b61947e182c6f44e7b8cd23b7c487808d1cf529464878ede99ab053476f8ff70eb6355c66a90eca0eb3b7c5b78f5114923fdc84b90751ee229442248dc31f9e2d844d34edf9ea23b7c625838918fa406c81b8a491c7a3f5460386ad204d301e7a88edf18960e2463e8c071f32406c81b8cf51d32312c1c48e3d124a28447e78c83185231b274ccc9d1f5e3b0c5e88e99164234f46028f6d19da446267acedf18960e246038faf1d862f4467a8c050d5a3b7c62583891ea231f480d90371d9a292280dcedf18960e247a88f99180e3ebc4928c6b1fca2b9c636901b176a320a80dcedf124a312c1c48c071f5e3f946368b491ea231f46358c9d0556217c5e18bad0c7e2bb447c901b1dbe312c1c48c071f5e18fc5768bad124a3f946368b491ea23e646358ae7170643dc63e8fb11d862f448558b73164a3b7c6258389180e3ebc7a88c7d18d6327442f8e99164234f455d8d61192942ae60285c300ee42ac21f81031886317468e8ef71ee1406e6e18edf124a312c1c48c071f5e3f946368b491ea231ac5738f9902b62f6c80d4c8396922e0c2e18fb51906099c40481571f4d406e5c185c300ee372a603ce99164234f47a88edf18960e2463e8ec317a2301c602901b164a2dcc5bb90371ac241f280dd01b1dbe312c1c48f51149231f47618bd1180e30147ff8e99164234f449289c71aee3b7c62583891ea229247ff8f3c9aef35dc8868ced205e308c5a990371c7a3ff26bbcc4b07123d447cc8a991d862f44602892512f231f45248d611aee30a459a8b9b18da343481b49c79dbe312c1c489c9138e33b48868f3d96ba352a80dcedf18960e247a88a4918fa3b0c5e88c07180a3ffc74c8bb5203640dc79e8d4b1ede272474c8b211a7a24947a88edf18960e2463e8e511ede40bc67d8c229a9729a46058c21055a42b279ece991ea23b7c625838918fa2c945b98f3d1edd41f68868ced1e7b272479e907d1a962682582cb051c3d406e7a88edf18960e245da8a491ffe3ff615c8b771ea23e6454c8b7f226a39a475483b105c220846df4c079dbe312c1c486ad185a301c5a78ffc980f301c7b84b219ea23b7c625838918fa3b0c5e88925099e2c846028c2d169e406c76f8c4b07123b0c5e88b21180a30b47a8892514923f54802811d18da2c247dc501ba06e38fc7d7901b18960e247a88c7d124a133c81b8e3f1f5e30b46858a49175a07ac6368b091992353c5738baf0d5a29bc7ff86ff1936311c5ef8a8b1e01406e5378c9b002a2be468e8ffd1ee138fe1e48e3ea00b29bc5bb860b20092c867a88edf18960e24685892518fa29247e19085045e41ac6368fdf1632133c61680771a1a40dc71f8b211f5e2eb47ff901a9a1b2e1c5bb8fd5096a343274ccedf18960e2474c8c2c9f7b3f946364e9982623a647a88edf18960e2463e8a49124a2a842db814d1f7a262c4a681b5201a3294636903720e23f945d68faf1b6228dc7c7498b8b6e262c6118f5118960e2463e8a49124a3d2c5d687a51ace2e74082874515a62bb40418d8913ce37fc4cf8d6f201a17dc43b86f720e231b26c4c083175a36246b6899f133221dc6ff8d9d01623ebc22a90369e9716dc7a54fbd924a0afc8548fbd18d93a6676f8c4b071241ac7618bd11ee23a6467b8a5f180a319c8368d5f0eb616dc7a5c7a519fd357e76f8c4b0712209c8364a5f8ad210d452f4e998f1a3dc474c8edf0f1a3b0c5e88c4b071241ac8368c050ad23ebc7b88f5118fa249423e8d5f103617dc6368fe5206d41b67d78e2912493b7e7a88edf18fa0e248368b4d189e158c7618bd1124a20f47a5906d107a2dcc7a88edf18fa0e247618bd1124a42946028de11d862f4483690a5180a20f45b98f511dbe31f41c4892522163dc48358caf21d6284a6f0d025210a3f0c6a98de120d53d2e75d8f4b19ae3dc48108c0519ea1c846128a13139240f4893913721f2303c5c490251962185c0b181051c1629a44fc4edfa0da3b7c5b9883d1dea442c7b8847d19a53bd681289251f863f7c8358b0b16f2290438e8a69153a3bec77a50a5907a2dcc1668a67147e42946778669002a28d478e8af916a2360a67ac92512f238a442b8cf518453b7e76f906d1e963dc466b892512f2313c2b18ec317a235148368f4b20423dc26a2cc050e42215c6a28c2514263db45a38dc1193a2eb41838f7ea043299c10b8a4116e62d1c8108a3514623ce27a5cb4d124a3b0c5e88a4720d638a4602883d14ce10d451f8f4b1bce19a471d8f9e9dbf41b476f8a131fce3bf48128f7114d22d344fc86731eca30d277ecefd1d862f446028cd7178e270c6124efd9dfa3dc27b2c0271ec93f9e5a68fe7042e299c21a8f4b15713f9e7618bd1180a3ebc1c48cae9a8f16dc51c512d9f8630a4812881b1aa532be6128925148e41ac5b98fc3195e409276fd06d1d862f444928edf20da313c2b18ec317a244b48368bad1f5e0e245a68ec317a224946a38d53002233247f38f3d180a299c77e906b160e2d1459f8e5719f240dc5e68939153e3dcc5bd90b115c219ca896d12d20da3b0c5e88925148e))) (q (q (ReplayFast.packedGroup 6 0x2d345378b7b21ee182c51f8d63209a28c421a8c111c1a27e43394ebf9d7e2b045ae8a6f153a182c51f8d6515ca0ab45f88c21146230427ffcedf18fa29247ea8f4520463ebc6358c9d155a2b3c5df8ab71ffe3e545998abb1dae340c6548563189e34f4895813114ae3b7c5248fd51e8a408c7d78c6b155a3e5476b8d031952158c5738ab71a7a04c48958a3894af295c4e2901d20d2266c10c8511143a2bdc5fa8be916d22a8a7caca491faa3d148118faf18d62b9c6168c311dbe2b3c7d08d031ab631545348ab717fa33b469e912b1f2a19cc61a4a39956e34f487b8a69185a3e542db867314713ffe61d8c5719223e82811d0231ffe292255bcab707923ebc6ae90231e7d35766ae8ab707923ebc1178c131b1e38f47a28c2d13422e1c5468987130a364c2788f9d16922fa46a48c049b1f35746c78ca90ac6313c55b81cd15a60f247d78ba51bee2a742988d5d1c0230b26fbcdf70df230b454c8b8700ee13c465a8fce9a9339cc6a44e01970e38026aecd8f1952158c6278c6d1aba430c50089af14223f3c4d08f3f156e0f247d78ba508360ae46df50c39b1e32a42b18c4f18da35745248c392186268471e8f3f1a162adc0e68ad307923ebc5e48a870df23912861cd8f1952158c6278c6d1aba363c6548563189e31b47ed8ab707923ebc5d28f3f13422b9c4d7841b057236fa6aecab7082227444e689251aba25e458490c2935f26845de8ae71a162adc1e48faf0d2a106c4d74ab79b1e304c55b8fa11952158c6278fdf18fa283c7cc8c9d168630ac7ef89a11f322b9c5be8e3d1e7e342c2e18eff1f6a30b2615cc6d10fe13ec2288c2b1aba28646cd8d8712fe086450f80e11dc22e9c4d989b109aa404c4b789889f33283c7ef89a11c7a3cfc6c78ca90ac6313c7ed8c6d185a3e647da86709f332e046264a0f9fbe29246c78c13156e3e847a08faf1686283c7e78f99150e26845bf8e3d1e7e342c7228acd158e0ae467986711d523eb47654a879b1e26847cc8a4918262adc7d08f411f5e204c543913496873ebc7ef89a115ce3cfc6858f990ed62d0c20d8695057236fa4d0cc7d1b1e304c55b8fa11e8a26847a28d8f18262adc7d08b33185a3cfc63e8ca90ac6313c6258f5118da2cec7d78bc3141e3f6454d8fcf175e2eb40108aed03be1dac6f8869517b62a425e1cc7d1e8a2cec7d78c2d1b1e32a42b18c4f18262adc7d08b331ea231b45c383691e7e342c64e8ae705561f945e18f03175a323c5a48f54934305ac4d04b3b98d62cea79fcc7d14922efc7ea8fff1e8a3ebc6358b3b993a0aac59d4fdf924a133c7ef8f3f1e9e408c7a28e871f5d3cfe49284cf185a363c6548563153a313c79f8fdf124a133c6168d8f1952158c4e689d1189e303477c8e8718da3ebc5c38b490ed6372a79fcf4516fe3cfc7348077227e31b26e5c4f103d6372c6348dbe9fbf2efc4928c13099e30b46c78ca90ac62a7455b8fa1189e312c7ef8c2913c62c2c6368bad170e01dc6bf8b87176a0da47da8f450ce231326bfcd7f0282157c5768ad31cd23d142158faf1eaa0ddc5ed86951f6539a671e8b771cd1304e6168d8f1952158c6278c131e8a3d4c5d283c91f5e3e6c5ae8a99217e0ab465b8ff11f422ccc86b8a9718d93d4e6098f4506d2363c6548563189e3d4c80b8d8d099e24927a9cc131e8a2d746c78ca90ac6313c7d08b3321ae31b47a983690b9210ac6c889ed17853d4e7d78a971f37211c4518fce952f29a454c8b8700ee2a5c8564c139b1e304c7d08b7f16ea32a42b18c4f14d23d3c54c8f9b175a0ae47d783c91ea629244f18b9b10fe343463649e39b1a278c6c54d8f924a30b476f8d8f1f7231545348b5d16fe3d3c7938c211ee53ee661884cf18263ee46168b19156614945bf8c1d1a763bc464f89bb1e9e0c4c5d68c0f16d63e6a6c7cedf1e8a363c62a8d5b1a05363e4928d8f1f5e3b0c5248fff16e63cf2761cb7320463cf26c7c4cf1e8a0da42e483c91b1936466c884111b1d3d4659f842718012a465a48f549db729c47928e9f029e0de476d4ecf9d9e2a447694e0f9442288c7075113a22630ea7cdce3d153a3e6c6d183b109ae2bac6164c3198623b7e76f8a6d1dbe24947a88ec317a23dc46028e2918461c845f190ed17c63b7c5b789251ea23b0c5e88f71180a38a48358b4718461c845148dc3175a215c80089a31b3d43b68768bad10ae367c4d18d74a227444c6544d9f9dbe24947a88ec317a23dc46028e2920d629045a38c230e42367c6ce8bbf175e40225f1cedf16de24947a88ec317a23dc46028e2920d6056c17b8be31a5a34fc7868f7921523f3c1c48fe51aa53dc676f8f7117961ab476f8a6b16de2d1c51e8de71f2237a27b8d0a11ee12f2e3568edf14d62dbc0d48be31a7e2f2c5b08f71168e39ba5b0d0a11dbd3d4676f8f5116c206a473d8be31fd12d867a88edf14d62d827a8cedf16de3b0c5e889251ea230144b88f7119ae0e245248c7d19023ebc7fb8a6d1aae33544a8902515f2425c5d681eb18da3c4c6648fb09e273b7c7a88a4914da3fdc6ab86631f9e43dc13b8f13170630b266bcc4b1d862f4460289711ee22d1c66b8edf124a40348129085178e354c4dd8b5913aa2e1c520889d19f229448044b599d2e2d62664c011199140367618bd1180a25c47b88925201a30a46a94971924a25c476f8b6f148e) (ReplayFast.packedGroup 6 0x2be473c8f3b1b4140e6242903895332a64617901918bd44965b691251fe13dde7bb8c4f1a7a408c5598cec9eef3ddc5df8d3d189e158c5108a2315aa32a45098b7514ce085c6818fa3181e2d9c0b18ed30ce62fb47248015086a2fc25bacd3d16ea284c6278563195233ac81b8925177e340c4e08fa3181e2dcc0b186171faa0cc46678abf1fa22f2442380fb1d763b9c7e684871896301255fcabf158a375a7eaca6921192dd65118a21177e313c2b18b75142632a47ea8a67042e340c7d18c0f02c63b4c3398bed1c92005421a8bf09fab284c4928fd50f12395c7e68c4b1fe6301256acc4f0ac632a462a4f779eee313c2b18ad513ae299c5ba8de70386302a4ebcc4f0ac632a462a4ad595aa32a462a89d713b23eda4ebd037185e0c2460cc21714ce30644eb4de7842e299c51f8a23144219cc5f68e49002a10d46f34f77989e158c7bb8ad5195231545a789d91f6d2d3e5b98ad5206e30bc53490b3169e302a81ccc19207138366278563195230ec7068fd3219e322483c907b181d3dde7bb8e0f18624092707c1c3124a313c2b18e0f1b6a11f45ba8e4f107a2dd44928a7f16fe3b445508b7f1e1638045e68d5319922eb485a8da29da319cc26b8ed11b4631340b18bad1aa636946648aac9c9f276c727867313e9383e7078c3d1d52301462690851aa536d65ba8a69181636d46108b5b1e4e3eda618c7f516ea30c461082ad207130c65348c0a9eef313c2b18ca918a9444e62785631952340a625cc4b22263dda509cc4b142630c26a9cab71aa5313e6258c4e98ab315476f502598964092607cc0f1861340e6818ede9a7b34f48958c4b1e1a2ed42929025026244ba65dcc4b1dbe313c2b18cba989b2e04626512b9a7a2ed48958a6516da302c6448f0d1fe134f66258edf189e158c65d8cbf1a7932ee6548d029a7b34f48954ff1801a3fc269ecf0d13aa2ca65b68a6514e236d481b8b29185d36d65a68a9d0386302c3398c211e1e392c1568db4a257312c76f8c4f0ac632a462a4a9996da2ca2625cc4b156f0e2476f8ab7153244ac69e8563195232ec62a512ba25630b265dcedf19763d146ad8d02a2573b7c8958131153a32ec5678f451f5e3b7c0988a9d19762b3c7a28a99164a2ccc5968b3518aa3e8457b8a6d15ba3f847fc4faf9f5e356c60e89bb205614c44928e01185231b462785631952340a7d7cedf0b6e3ebc8958131153a2b3c54c8c551952158c6278c530b6e3ebc8958131102631c467f4c539ff23e84629892519fe0afc5fe8cbb1e8a2cfc5848a4918fa3b5c69a8fdb1f613ebe76f912b02622a7465d8acf1e8a2a64616875b1f5e30045998b3518aa3e845368ff913ee314c5c38edf1ab6315465489250ac63f947204c019dbe1d6c7d78c2d175a44ac0988a9d19762b3c7a28a99180230b42db912b02622a7465d8acf1e8a075c6ca8b2715d614c46aa89bb1dc9365665d8f4503ae2eb46ca89ef1de1300662a8ca90ac6313c6008edf153231546548563189e32ec7a28b3f103631b2600cc01085624d45738fa113a227344928ff912ce14c45fece0118d92b9e63e8cbb1e8a2b9c64e8add02d63e8265dcc2d18622adc65d8bfd187e33b469e8acf19d23c2426b900b186232ec61f8ab717fa33b42fb8d3c987f30fc6168f85159e38f476e4c3f93b230b265dcab7197630fc81389a6987f30fc4e08cbb0ed638f45678c2d16fe345476f8a9d15322adc6718d3d0ac632a462a8b2f183934562a486711a2a33cc70c8ac91b89409e6148924987f2acc61f49a78d0a11544d34c3f9dbe2a646294cbb99762a6461f8b2f138a307265dce3d159e32ec356902699773ebc65d8f4114923e7433b8c05139225d265dcfaf1c7a2b3c65d8edf1f5e2b3c54c8ab7130e3f2456b8c7d203a32747d58b1b185a3ba47eb89bb19c932ee65d8c65090e08647978be9198d319676f8acf15322adc7748fd71376158c69e8c65185932ee76f8ab715322cbc62a8ca90ac634f4098814d0bee32ec6164ce598ca339280ecedf153240746294c7798ee383a584c9cd13a22c240088dfc953330b454c8eeb061230b2775ca691dd630846f64a99985a0c245348c2d15322adc7de8c211ee63d146a38a69124a2b3c7f2883d1f5e30648564d4798da40940988d46969f2a641848b4f0ce6308415690bf1e1e3c9c0a78b5b1c953ef64928c2d15322b3c15690bf06122adc3b58eeb20720ec47d790251f7a2a0a811cbfd18612b3e5df8acf20463ebc7ff89d1139a3d3c7a28a951ffe408c7d78acf177e2adc5048ca91f42158c55d8d3d2256315c8828fa51b2604c45b38cdc952b2a546168a6f18da2cfc3f98d9716323002537cc311dbe2a648958c4f1426158c55d8ca9026216dc61d8f9d180a29bc2b48a3f19fa3154639801515dd33f659989c503ae33f44f78da8952b27344e88ab7204a31b43f989671249337647e8cdc9f4b2adc65485631a7a09ac7ce8b49180a3e9440d8a9498af315c55b8a091952158c69e912b189e408c7d78bbf159e3e8455d8fff1f3a30145378a3f185a2a745a78b871dd62b7c5bd8e7e95bf2b7c59b8a9d0f4a16dc57585310262344405d8c4b07122efc7e788a315821cac7d78d651e8a29bc5348c6b14ba2b9c4c289871e5e27f46028857139d282676f8d031dbe3ffc61d8f9d1412408c6b98c051ab6315441e8ebf16ba)) (q (ReplayFast.packedGroup 4 0x30a465f8d531e1a2ed45ec4f0d9ab63c325ecc89d169609ac29c8b8117b12de65bc9025142627545328b6d165129966278563195231525b6d11316da29945a68925099e27544fc86730cc6436c1848c2f1c7e40646964b79a2262de4627856313b632a45098c5514ca2d345208aa11c2e2a7473f4aa1a2262de45208b4d14ca2a8401390db0ce63c3c7254b299e1a2ca25bccb792227444c7bb8d5b13aa2a646488bbd222532466278563195231525decbbd1eee324451f8a67177e009461c8c9d185e42cc60c4a67842e299c62785631f46303c5b3816317ae3b4c21a8c76977b2ef48128f771666313c2b18f511eee32445df842b004a30e472b90b316e6352a7a8cfa3181e3d440b1883d1aa62d24870878d19123f525decf7719222ef46278563124a121481c8fa3181e2d9c53481310a0a422466e8e0d1dae354c6668fe51cad40e65df8025193a40e46174a9993aa2a6280cc90f2032395a61ccc4118712a668898a13189e158c6548c5515322db45328c4f0ac632a461d8ff11912436c7678a6522493b3e8128ecf124a133c5b68a6512f23f0c4e18bc71c3e2ba46378b0b107a11f48498d569d9f20f47678f3102c628d45188f2514e23ddc5de8ea115422a2c74f8a3f06f23f4c69b8d570cba3c0470d866312a20c943c88edb1e22) (ReplayFast.packedGroup 2 0x2cbc6278c1d189e27145bc4b2f989e2cbc5bc4c4f989e158c8898ca918a9444e889883d16e62d1c5a68a6913f2056c339908d146a2f025bccb79142640945b889252226275465d8c29197e356c6a98bb51ba640dc5a5889d04d630bc7da90dca04b40948658cba96e324948898b711976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050200008000000480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050200008000000480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,34,58,66,77,103,106,135,153,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b67,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
