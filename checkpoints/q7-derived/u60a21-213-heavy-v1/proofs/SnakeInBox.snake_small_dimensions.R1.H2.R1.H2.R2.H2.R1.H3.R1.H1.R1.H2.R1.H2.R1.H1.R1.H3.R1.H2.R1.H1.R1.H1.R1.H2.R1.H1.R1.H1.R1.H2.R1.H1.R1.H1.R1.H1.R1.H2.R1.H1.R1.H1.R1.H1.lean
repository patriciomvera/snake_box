import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70926084087873)) (leaf 138004481663099)) (.fork (.fork (leaf 135805190037703) (leaf 141304224768237)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4276485) (leaf 43431850270727)) (leaf 629)) (.fork (leaf 122609976598687) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 48934106603545)) (leaf 134705812644067)) (.fork (leaf 647) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 112706183602251)) (leaf 18144022437905)) (.fork (leaf 4424129) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54712833)) (leaf 4407703)) (.fork (.fork (leaf 4473317) (leaf 657)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 56679153) (leaf 105014032031887)) (leaf 4456927)) (.fork (leaf 4506031) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 124807791796355)) (leaf 43432789811215)) (.fork (leaf 117111747322053) (leaf 56711925))) (.fork (.fork (.fork (leaf 58384741) (leaf 4366867)) (leaf 106114751766697)) (.fork (leaf 141302345244833) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 455858856691)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4374801) (leaf 1129071441495734758279226654792)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4325753)) (leaf 140200686117039)) (.fork (leaf 4358441) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 78624276406403)) (leaf 69823350956063)) (.fork (leaf 464852542219) (leaf 4235779))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 125908377215173)) (leaf 1143928535577245169356555534414)) (.fork (leaf 55204413) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 136904298930391)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4555257)) (leaf 4538835))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4342041)) (leaf 55056939)) (.fork (leaf 70927023611969) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 66526963769429)) (leaf 464315605771)) (.fork (leaf 4325729) (leaf 53401953))) (.fork (.fork (.fork (leaf 4407791) (leaf 69827109511223)) (leaf 141303956300009)) (.fork (leaf 4342093) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136905775440055)) (leaf 434515632827)) (.fork (.fork (leaf 88521357598865) (leaf 437468783299)) (leaf 4506089))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 119311307448473)) (leaf 141304224555201)) (.fork (leaf 4432411) (leaf 57730333745223)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 70925010280481)) (leaf 911196408632676376074215096368)) (.fork (leaf 57662313) (leaf 4342113))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 137996964618331)) (leaf 70926889394241)) (.fork (leaf 58384761) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 56629748359175)) (leaf 4506061)) (.fork (.fork (leaf 105014032031895) (leaf 112705378295877)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4374829) (leaf 2163392811492445440261135065858036871672676356)) (leaf 52231030431771)) (.fork (leaf 53331750035473) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 139103322218709)) (leaf 4530727)) (.fork (leaf 112707257344069) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 693292363247137775041065943048)) (leaf 463241732871)) (.fork (leaf 455456154355) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 68725987057749)) (leaf 4407759)) (.fork (.fork (leaf 58384665) (leaf 127005338427527)) (leaf 4522391))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 454113813233)) (leaf 4407799)) (.fork (leaf 631) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 451026428647)) (leaf 4555181)) (.fork (leaf 1247920940039705221736103870584) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 48453926946) (leaf 57219891)) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4374847)) (leaf 128104447402121)) (.fork (leaf 44535388905489) (leaf 5021748))) (.fork (.fork (.fork (leaf 4407727) (leaf 827006209981051255601953849414)) (leaf 4596271)) (.fork (leaf 4211023) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 57990033)) (leaf 130304007577645)) (.fork (leaf 4489725) (leaf 4571545))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4571583)) (leaf 55433817)) (.fork (leaf 4309265) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 679)) (leaf 24740152582149)) (.fork (.fork (leaf 31339772813353) (leaf 118207768879239)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 123705863954585)) (leaf 822024830477183337389646970892)) (.fork (leaf 57613155) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 16084238292916330507)) (leaf 139103322218701)) (.fork (leaf 4587981) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 46734412161093)) (leaf 467402990357)) (.fork (leaf 55073325) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 72019286777859)) (leaf 645)) (.fork (.fork (leaf 623) (leaf 103916265447477)) (leaf 56859399))) (.fork (.fork (.fork (leaf 54696447) (leaf 16084304263614980227)) (leaf 473443525411)) (.fork (leaf 4260169) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 85222151577731)) (leaf 140202833862815)) (.fork (leaf 1079557465668652625655670014100) (leaf 4374825))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 124806046703747)) (leaf 89620063739907)) (.fork (leaf 69827243729007) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53614971)) (leaf 5014110)) (.fork (.fork (leaf 4489697) (leaf 1188490447982663666200514658400)) (leaf 4325657))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4440571)) (leaf 445254361817)) (.fork (leaf 1158785629363652716749034520660) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1109252612881106658073752371264)) (leaf 136905775440087)) (.fork (leaf 127008828317795) (leaf 55777923))) (.fork (.fork (.fork (leaf 4440523) (leaf 53025075)) (leaf 74225826193411)) (.fork (leaf 70926084153425) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4522393)) (leaf 54876693)) (.fork (leaf 70927023349823) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 457335431929)) (leaf 841863303177095435342177665044)) (.fork (leaf 655) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 56154801)) (leaf 114912724066449)) (.fork (leaf 136905775308983) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 18144022454287)) (leaf 4268551)) (.fork (leaf 80823433846787) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 693292364427837482149534138376)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 107211712913411) (leaf 57432909)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4506029) (leaf 46574649350)) (leaf 66527500640329)) (.fork (leaf 464449839883) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 62129856716879)) (leaf 123710025179351)) (.fork (leaf 1168683104938148213610415063128) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 72018481422339)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555201) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 92919001391241)) (leaf 99509627953173)) (.fork (.fork (leaf 123709622509781) (leaf 55531042086981)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 127005338443943)) (leaf 1109271653573455062324326301760)) (.fork (leaf 62127843385361) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 911196409186092210183895384112)) (leaf 136904298930377)) (.fork (leaf 141304358969569) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 140202699514015)) (leaf 4522465)) (.fork (leaf 970605443289509498214958530568) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 56695539)) (leaf 4301323)) (.fork (.fork (leaf 4292909) (leaf 70926889590881)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 92919001325703)) (leaf 55958169)) (.fork (leaf 68727597867061) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 26)) (leaf 693292364427837485998026178568)) (.fork (leaf 140204578660475) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1208304440598833875863278780520)) (leaf 970605442699177659059233914888)) (.fork (leaf 101716973658265) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53331750363153)) (leaf 4440531)) (.fork (leaf 141304358985951) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 577)) (leaf 452368769771)) (.fork (leaf 583) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 66528037642341)) (leaf 121510330736837)) (.fork (leaf 1005271995260933923337441165334) (leaf 133))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 54843921)) (leaf 35736342700049)) (.fork (leaf 54532587) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 62129722662957)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 55614063) (leaf 70927023824991)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 970595771292620742025836265480)) (leaf 436126442177)) (.fork (leaf 123709890896077) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 70927023743041)) (leaf 55253571)) (.fork (leaf 53795217) (leaf 4456919))) (.fork (.fork (.fork (leaf 54352341) (leaf 56875785)) (leaf 112707257376845)) (.fork (leaf 46734143692805) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 137997233135739)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 42334217707533) (leaf 1030033818471898054197563752480)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4227393) (leaf 136903762043093)) (leaf 53942691)) (.fork (leaf 76425118900227) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 50064736314)) (leaf 639)) (.fork (leaf 50601672770) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4571561) (leaf 113810124972175)) (leaf 1267728283084220674327277207680)) (.fork (leaf 1059748007188411278803332268172) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 42951385169)) (leaf 139100905971885)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4260113)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 72019286745091)) (leaf 1188499817268446144018875940960)) (.fork (leaf 137997098901619) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 140203773255855)) (leaf 443509318355)) (.fork (leaf 48051224604) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 38790127635) (leaf 4440501)) (leaf 4456865)) (.fork (leaf 593) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4227401)) (leaf 46732801122309)) (.fork (leaf 106115691372719) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 435992208065) (leaf 136904835915945)) (leaf 1049843277800734667185996464168)) (.fork (leaf 16079734143533146123) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 70926621089889)) (leaf 4588001)) (.fork (leaf 443643552467) (leaf 470356140827))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 99509896421429)) (leaf 4407803)) (.fork (leaf 106114751783085) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 846815668756404478836625522758)) (leaf 4309361)) (.fork (.fork (leaf 67626206978075) (leaf 66528305913909)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4522401) (leaf 87421577420827)) (leaf 4358529)) (.fork (leaf 4342091) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 441898509007)) (leaf 4309253)) (.fork (leaf 575) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4571543) (leaf 1049843277800703140339202981928)) (leaf 56138415)) (.fork (leaf 4555177) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 100615985504407)) (leaf 57645927)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 47832447000599)) (leaf 55024167))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 53331750395921)) (leaf 56892171)) (.fork (leaf 1188499817268455153417153937504) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 52642485)) (leaf 106114751766673)) (.fork (leaf 4374789) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4538769) (leaf 643)) (leaf 46440415236)) (.fork (leaf 35737953558581) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4407683)) (leaf 99517413531813)) (.fork (.fork (leaf 130303739125805) (leaf 105015105872015)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 625)) (leaf 4399639)) (.fork (leaf 437334549187) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1049828770395719859609753681960)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 53332287234073)) (leaf 31339772813337)) (.fork (leaf 85214231748619) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123709085573325)) (leaf 98)) (.fork (leaf 58203051) (leaf 53002939))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123708011454617)) (leaf 4555235)) (.fork (leaf 473577759523) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 1257824460501553204927940493436)) (leaf 1158785629363639204299945443412)) (.fork (leaf 127007083520135) (leaf 4227345))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4374849)) (leaf 110510650499207)) (.fork (leaf 792339658304644129070137081888) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 54155709)) (leaf 615)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 633)) (leaf 4243739))) (.fork (.fork (.fork (leaf 54139323) (leaf 67626072694811)) (leaf 39035280089091)) (.fork (leaf 99509359501333) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4260111)) (leaf 52822711)) (.fork (leaf 136905641205941) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 55040553)) (leaf 53332287332425)) (.fork (leaf 4497955) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1158785629216065251710269030484)) (leaf 53778831)) (.fork (.fork (leaf 53205321) (leaf 138003542139035)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 58384681) (leaf 4424089)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 134702859460661)) (leaf 439079592649)) (.fork (leaf 53008689) (leaf 58384695))) (.fork (.fork (.fork (leaf 4391269) (leaf 4268551)) (leaf 139104127393965)) (.fork (leaf 52883652708) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123708011454623)) (leaf 96217938911367)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911281978543932467369508872)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 114912724066501)) (leaf 931005867666333555936184696888)) (.fork (leaf 118208171548823) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 55531042054213)) (leaf 58006419)) (.fork (leaf 4292907) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 112707257475149)) (leaf 4473301)) (.fork (leaf 57039645) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 140200686117023)) (leaf 137997233119347)) (.fork (leaf 444985893593) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 57285435) (leaf 649)) (leaf 1153833264669796396540917596242)) (.fork (leaf 53959077) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 140204444672215)) (leaf 58384685)) (.fork (leaf 58022805) (leaf 4276553))) (.fork (.fork (.fork (leaf 56122029) (leaf 120406926254107)) (leaf 4506085)) (.fork (leaf 4391241) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 66527500738633)) (leaf 141304358772929)) (.fork (.fork (leaf 130307497500845) (leaf 99517815234611)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4538837) (leaf 4227369)) (leaf 4473241)) (.fork (leaf 4325697) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 39058595863)) (leaf 56171187)) (.fork (leaf 34636696870935) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4587987)) (leaf 69823350956087)) (.fork (leaf 4473315) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53332555735117)) (leaf 52229017165851)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 140204577906811)) (leaf 172))) (.fork (.fork (.fork (leaf 55450203) (leaf 105015105904783)) (leaf 129207851311203)) (.fork (leaf 58399683) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 57072417)) (leaf 136904835801289)) (.fork (leaf 68727060930605) (leaf 42414448713))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53762445)) (leaf 732911280207620468745741565960)) (.fork (leaf 121509793341517) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008962797667)) (leaf 62129453998121)) (.fork (.fork (leaf 51407077454) (leaf 106115288703129)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53328528744465)) (leaf 101717107974313)) (.fork (leaf 4407711) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 139105067032699)) (leaf 62129454227497)) (.fork (leaf 4522451) (leaf 4440451))) (.fork (.fork (.fork (leaf 4424185) (leaf 56302275)) (leaf 106113677910169)) (.fork (leaf 665) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 127004935774343)) (leaf 57731273482279)) (.fork (leaf 457201197817) (leaf 467805692693))) (.fork (.fork (.fork (leaf 56367819) (leaf 4563499)) (leaf 123709890928845)) (.fork (leaf 56908557) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 127008828350631)) (leaf 87421443301511)) (.fork (leaf 641) (leaf 54483429))) (.fork (.fork (.fork (leaf 4440533) (leaf 137997098901595)) (leaf 4391281)) (.fork (leaf 4227449) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 85218258280459)) (leaf 4227373)) (.fork (.fork (leaf 118208171532423) (leaf 1158785629363652716749034913876)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66524279136309)) (leaf 110512261111943)) (.fork (leaf 128106594902153) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 140204578824415)) (leaf 98416693764227)) (.fork (leaf 4571529) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4522395)) (leaf 911196409186092209084383756336)) (.fork (leaf 48856629288) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4309289)) (leaf 457066963705)) (.fork (.fork (leaf 453979579121) (leaf 53975463)) (leaf 4538755))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 851768033450251791294591041560)) (leaf 111610833232003)) (.fork (leaf 123709622509721) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 65427989127267)) (leaf 1084509830362490931464203714614)) (.fork (leaf 61029808365639) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 122) (leaf 46173003905)) (leaf 67626341195803)) (.fork (leaf 473846227747) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1084492905179650891422031331382)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 56515293)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141303956299993)) (leaf 124802288115811)) (.fork (leaf 123709085556881) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4506059)) (leaf 87420906365063)) (.fork (leaf 99515801968661) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 23641312026627)) (leaf 53331750412365)) (.fork (leaf 101716973494325) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4374811)) (leaf 464718308107)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4473257)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 15971647750865510403)) (leaf 4456953)) (.fork (leaf 70926621089897) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1163730740281207899548793618518)) (leaf 46843117578)) (.fork (leaf 45636067449) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 57056031) (leaf 57629541)) (leaf 72018749874179)) (.fork (leaf 57449295) (leaf 48933972287557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 475188568873)) (leaf 114912724033613)) (.fork (.fork (leaf 57465681) (leaf 713101823203226734181224775704)) (leaf 56351433))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 107212249784323)) (leaf 123709622509769)) (.fork (leaf 4456905) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 43891023967)) (leaf 57088803)) (.fork (leaf 4473267) (leaf 681))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1247920940039705221737177874552)) (leaf 85218258313243)) (.fork (leaf 130) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 135805324288227)) (leaf 66528440279095)) (.fork (.fork (leaf 21441483431939) (leaf 56924943)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 445120127705)) (leaf 4571547)) (.fork (leaf 105015642808479) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 109411541508227)) (leaf 123705863954577)) (.fork (leaf 57105189) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4506083) (leaf 66528037642313)) (leaf 125909315919971)) (.fork (leaf 635) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 123709622395033)) (leaf 53331750395977)) (.fork (.fork (leaf 72022507954179) (leaf 7129)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53598585) (leaf 42334217674757)) (leaf 58383297)) (.fork (leaf 110511187435657) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4473337)) (leaf 4440573)) (.fork (leaf 1049843277800734667185862017064) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1064700371882249584611597336622)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70926889525345) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 1188499817268455151218130681952)) (leaf 58384717)) (.fork (leaf 100617059377319) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 139104664461493)) (leaf 61029942616163)) (.fork (leaf 1030033819615609698666218127392) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 76424849481731)) (leaf 4522491)) (.fork (leaf 693292364427837485998026178580) (leaf 56498907))) (.fork (.fork (.fork (leaf 44964896879) (leaf 47380054034)) (leaf 41877512257)) (.fork (leaf 80814775779332) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 96216999387271)) (leaf 4522421)) (.fork (.fork (leaf 140202833862871) (leaf 455321920243)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 97318390276241)) (leaf 122608365592731)) (.fork (leaf 4522497) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 55974555)) (leaf 965653078595662189055595044870)) (.fork (leaf 827006209980988204657079271438) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 476933612333) (leaf 990414902064898750246649167888)) (leaf 4227333)) (.fork (leaf 935920755438411884356153589818) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4555259)) (leaf 4505993)) (.fork (.fork (leaf 92918464454791) (leaf 585)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4260137) (leaf 53332287299657)) (leaf 579)) (.fork (leaf 138004481728715) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 55237185)) (leaf 114912455172233)) (.fork (leaf 53332689936415) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 4571585) (leaf 58039191)) (leaf 1129071441495734758279361364040)) (.fork (leaf 66527500755017) (leaf 141300197744801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1138976170883411369896697168012)) (leaf 787387293610801321311109234718)) (.fork (.fork (leaf 54663675) (leaf 54499815)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4358445)) (leaf 114912858317001)) (.fork (leaf 52212482138) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 881482221023039860632889884708)) (leaf 4538785)) (.fork (leaf 990414902064898750246514917392) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4538779) (leaf 4260209)) (leaf 4440493)) (.fork (leaf 1223161534459014884902752075886) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 673482904471784551806394269704)) (leaf 4210987)) (.fork (leaf 113811198697607) (leaf 452771472107))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4571575)) (leaf 139105067163771)) (.fork (leaf 112711552868493) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 62127843434573)) (leaf 4391289)) (.fork (leaf 124805644050563) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4506057)) (leaf 56630151028807)) (.fork (leaf 1129071441495703231432567619656) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 118210990497927)) (leaf 66526426767385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4276569)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4424189) (leaf 4538849)) (leaf 138004616012003)) (.fork (leaf 29138736029701) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 57809787)) (leaf 1208304440598833875861399470184)) (.fork (leaf 4530727) (leaf 475322802985))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 97318390292525)) (leaf 671)) (.fork (leaf 55530505150469) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53385567)) (leaf 4497955)) (.fork (.fork (leaf 4210971) (leaf 4456849)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4588005) (leaf 58219437)) (leaf 42336097181701)) (.fork (leaf 100617059360903) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 112705378295821)) (leaf 955748349207967563039883952259)) (.fork (leaf 4407767) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4456841)) (leaf 54680061)) (.fork (leaf 437603017411) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4292929)) (leaf 141304358985975)) (.fork (.fork (leaf 4243837) (leaf 136904835899561)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53221707)) (leaf 4210959)) (.fork (leaf 4227405) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 841863304062557166928214507588)) (leaf 127008023060679)) (.fork (leaf 95115071037453) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4374827) (leaf 1010224360840251973481320742936)) (leaf 53582199)) (.fork (leaf 871577492225609516479488393248) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4456951)) (leaf 124808194449539)) (.fork (leaf 4276505) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4456857) (leaf 141303956119769)) (leaf 599)) (.fork (leaf 101716972740661) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53286355050)) (leaf 51944013910)) (.fork (leaf 55761537) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4424109) (leaf 737863646672391243276268879882)) (leaf 121510062301261)) (.fork (leaf 732911281978543928618877485064) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 460154348287)) (leaf 55401045)) (.fork (.fork (leaf 17043571204103) (leaf 62129454243913)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 438945358537)) (leaf 53330676293649)) (.fork (leaf 69827109511271) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 119311441666247)) (leaf 53332690001951)) (.fork (leaf 55528894341157) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4587983) (leaf 1109271653573455062323789299776)) (leaf 4456943)) (.fork (leaf 123709085196433) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4456871)) (leaf 4456887)) (.fork (.fork (leaf 4571573) (leaf 473711993635)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4563499) (leaf 4292891)) (leaf 134705544077493)) (.fork (leaf 69826572574823) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4588003)) (leaf 35737953542169)) (.fork (leaf 14844279480323) (leaf 4358465))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 443777786579)) (leaf 136903762026697)) (.fork (leaf 4424149) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66524816023605)) (leaf 124801482793059)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1105924)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 103915728511021)) (leaf 985462536780692576485103419406)) (.fork (leaf 4588027) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 466060649233)) (leaf 1143928535060736335292688089166)) (.fork (leaf 54430859288579) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 5021876)) (leaf 473980461859)) (.fork (leaf 138003407855771) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 138004750229731)) (leaf 129208120270947)) (.fork (leaf 124802288099427) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4538775)) (leaf 250)) (.fork (leaf 136901614297269) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 136904835670185)) (leaf 4276521)) (.fork (leaf 1143928535577249675705230868558) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4465183)) (leaf 4309293)) (.fork (leaf 123709622493385) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4465183)) (leaf 122606352326811)) (.fork (.fork (leaf 123709622493337) (leaf 4292941)) (leaf 4211007))) (.fork (.fork (.fork (leaf 475054334761) (leaf 127008827564131)) (leaf 4342043)) (.fork (leaf 120406926319643) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 30239321546759)) (leaf 66526426865737)) (.fork (leaf 99509896388629) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 55941783) (leaf 58384737)) (leaf 136901614280857)) (.fork (leaf 140204713140347) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 42280214599)) (leaf 68725718556749)) (.fork (.fork (leaf 141304224751841) (leaf 4489665)) (leaf 4309291))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1242968575382764907675556167798)) (leaf 30238650343447)) (.fork (leaf 931005867408065628105368862776) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 35736342749209)) (leaf 53332555767885)) (.fork (leaf 66526426865689) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 55220799) (leaf 66524279119897)) (leaf 792339655980340863884071403552)) (.fork (leaf 123710025162959) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4424137)) (leaf 58186665)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53332287348761)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 470893077275) (leaf 767577834835439091427274276902)) (leaf 70927023743073)) (.fork (leaf 121509793800269) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 58384753)) (leaf 69827243532351)) (.fork (leaf 44) (leaf 4555265))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 812149115899509319876720754696)) (leaf 123710025162911)) (.fork (leaf 4506055) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 931005867666333557035696324664)) (leaf 95111849811981)) (.fork (leaf 131403384971431) (leaf 4227441))) (.fork (.fork (.fork (leaf 4325659) (leaf 4571571)) (leaf 4571537)) (.fork (leaf 99517816021045) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4522453)) (leaf 4358525)) (.fork (leaf 53823291506) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 125909316690019)) (leaf 435857973953)) (.fork (leaf 4424161) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1143923699357457876775989264462)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 53565813) (leaf 110512261243017)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1267728283084220674327277469824)) (leaf 4456879)) (.fork (leaf 136904298930329) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 101717107974297)) (leaf 35736342749201)) (.fork (leaf 106113677861009) (leaf 460288582399))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4358443)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4424105) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4391293)) (leaf 29140078370853)) (.fork (.fork (leaf 4358513) (leaf 109410601984131)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4489723) (leaf 461630923525)) (leaf 4596271)) (.fork (leaf 56482521) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 40266702889)) (leaf 4342049)) (.fork (leaf 53330676293663) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4555261)) (leaf 87421577486363)) (.fork (leaf 100615985488007) (leaf 114909770817673))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57596769)) (leaf 54303183)) (.fork (.fork (leaf 4276601) (leaf 931005867666333557036501762104)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4555237)) (leaf 62128917192777)) (.fork (leaf 95117218521101) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 990405230067978467210733617168)) (leaf 107211175518211)) (.fork (leaf 137997233119323) (leaf 53746059))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 88521357615247)) (leaf 57731273269289)) (.fork (leaf 37934560485379) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 124801482776643)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4489679) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 85221748859011)) (leaf 4325755)) (.fork (leaf 56628540153895) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4489633)) (leaf 72022507970563)) (.fork (leaf 4235779) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 464584073995)) (leaf 4522389)) (.fork (leaf 56531679) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 48934106505287)) (leaf 68726792233005)) (.fork (.fork (leaf 56548065) (leaf 89619258433539)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 123709085556937)) (leaf 461765157637)) (.fork (leaf 129207986053219) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4473305)) (leaf 45501833335)) (.fork (leaf 4440475) (leaf 4522493))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 48934106112023)) (leaf 54122937)) (.fork (leaf 4506001) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1025081454921766890906921844766)) (leaf 4587977)) (.fork (.fork (leaf 4473321) (leaf 841863304062557166928214392852)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 42145980485) (leaf 70927023808609)) (leaf 990414901474535384244131266576)) (.fork (leaf 53332287348809) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4243717)) (leaf 120407194820635)) (.fork (leaf 56187573) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4440525)) (leaf 4301323)) (.fork (leaf 68727329169461) (leaf 65428391780451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 88520417992841)) (leaf 54494462076)) (.fork (.fork (leaf 47834058006599) (leaf 871577492225609516479219892256)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 130306155323469)) (leaf 653)) (.fork (leaf 57416523) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 119311441764563)) (leaf 1005271996146377638875499642902)) (.fork (leaf 70926889607261) (leaf 4473289))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 106115557138605)) (leaf 470758843163)) (.fork (leaf 123710025212113) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 478275953455)) (leaf 44535388905541)) (.fork (leaf 4522423) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 34636696870927)) (leaf 91819355463811)) (.fork (leaf 30238247673863) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 55630449)) (leaf 454248047345)) (.fork (leaf 31339638497305) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 58384705)) (leaf 122606218076311)) (.fork (leaf 72019286728707) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae45fd4c4f97fa0c345fd4c4d97fa28745fd4c4b97fa0a1c15b4c4997fa1ed415b4abb95762ff2623cbfd05462fea622c46517f9310e3618bfc98830c6c5fe4c3f8df2079261ecbfb17fa1a4c22c854d05c61edc3804c3b980604ca61cc82115ae0b1261bcbfb10b20ee4457868d186b0044619c38d0a392fbe5f78beb146600cc2d382ed05ee09d40c5870917ed30be6058545017e0a92618cbab11f61b042aa8c2d0b7e11546188beb14662fbc5d0827503163064384832b17ee118c17b837d0b4e0a4409b816d185d30c617683c315aa0bda617c67d184530b65d08601184930ae14087b1171e2e4c4714c2997461e1407f8c22984f18045d18c258ff2308e56883cc984329ac5388a7514ee1d8260ccbeb14662c0457e827503161c245fa4c1f98162a8454f8c1f153e30641524c1f93e62d1c152864f0e3e02fa60ec5bb1421306e521863905493066605836d017e1ecc38f85bb0c9e28445a4824d1829305e4bc863f055530564d48c1514ca299c48c84e3010a123260acbe911aa03e43f88085123229b42714c139816151405f82a498231abc605c20f181f216c12689a9181a303c5338a6d1815303e60782cd0efe216c19a824d13e6021458f84e2981f03e424688d517d2299448c8b171632138c4f98675066a1dfa606ca6914de302e5138be9123230263f888d4980f0bb41e18454980b29ac53887610361300e226836d021a1e5c51585db01ae263407888c4980329ac5388a2717d2246402e88d50fe22ffe20884e297f7269c5fd4bfd8ce22fee3ca842897f310fc57c87aa97ef2bec57f8bf5887e2f3c3d54bf385ee2bec47d8bd1087d2fc656a82f697df272c5f6c95b17d728cc1ae4be98df217525f3c8830acd2f96312856697c709e42b34be18f46159a5efc43b0acd2f76500856697b708dc2b34bd98ace10040e14bd78ace0ae40e14bd58ace1f640e14bd38ace22f40e14bd18ace15ac0e14bcf8ace0e5c0e14bcd8b9a19725e5c21d0cb92f263ad865c978f1f5c3778566978b1f5c1a5856697871f5c433856697831f5c28d8566977f23f43eb4bbd84021f5a5ddc03d0fad2ee636c87d6976f214c3eb4bb58fca1f5a5d9c4810fad2ec607687d6975f1cdc3eb4bad8fae157423a4bab8fae06d423a4ba98fae194423a4ba78fae0aa423a4ba58fae119c23a4ba38fae035423a4ba18fae27dc23a4b9f8fae0c7c23a4b9d8fae20f423a4b9b8ace07740704b998ace0e9c0704b978ace005c0704b958ace29340704b938fae1f741c94b918fae11ec1c94b8f8fae03a41c94b8d8fae23041c94b8b937e19725c4c4d50cb92e1e485865c970b170432e4b838ea219725c0c3e50cb92dfe026865c96fb0f1432e4b7b8cba00dc15b4b798cba1b4415b4b778cba13c415b4b758cba249c15b4b738cba08d415b4b718cba1dbc15b4b6f8cba266c15b4b6d872602ac3eb4b6b872627243eb4b6987261a643eb4b6787260bac3eb4b658a1603825b1c16b01c12d864a080e096bf17fc0704b5d84a203825adc78301c12d6620b80e096af022c0704b55935e03825a9c67b01c12d4623080e0969f03844f688b8969b038418b88b89697038426f88b89693038448a88b8968f03842e788b8968b03843f38392968703842418392968303840778392967f03844648392967b0dac32e4b3b8726150c0704b398726067c0704b37872625bc0704b35872618dc0704b3391a60e4a598c57f07252cbe5278392965b1cb41c94b2b91420e4a594c393027e0002593c39312260002592c3930b920002591c39304320002590c3930eaa000258fc39307d2000258ec39300a2000258dc393143e000258cc3930dd2000258bc393068a000258ac4b703852c4e08f81c296230f240e14b0f940a070a586c6d503852c2e15f81c29613070c52e8566960f070c39e8566960b0e2c0e14b03838626442b34b0183860abc2b34aff838611b42b34afd838627f42b34afb83860c942b34af9838621142b34af7883e0ada57ac099056d2bce34482b695e30b7415b4aef900a0ada576c07308e92bae333847495d30b0c23a4ae78fbe11d2572c47d08e92b8e075847495c3230c23a4adf8ae611d256ec64d08e92b6e23a89170fad2b6623a85d30fad2b5e23a886f0fad2b5623a85230fad2b4e23a82670fad2b4623a84270fad2b3e0e1813911712b360e1890d11712b2e0e185c311712b260e1821511712b1e23a82a700012b1615b806f0cb92b0e32f82b695830adc15d865c957f0adc23b865c957b0adc06c865c9577113c15b4ab98aa222e255bc97f11712ad632288b895670a7445c4ab18f8a22e2557c45d11712ab606588b8955727a445c4aa991721e340704aa79172025c0704aa58d0e22e2551c8b910060382550c8b90212038254fc8b90b26038254ec8b9076a038254dc8b90042038254cc2b7065e197254bc933056d2a5612282b69527102415b4a91800201f445c4a8f8002268c45c4a8d800219b445c4a8b80020b1c45c4a898a1a0002543c16f00012a1630180009507094c0004a818f0e000253fc3af000129f600084af072529ee00088f3072529e600085a9072529de0008035072529d600086cf072529ce0008849072529c600084ef072529be0008925072529b600085e3072529ae0008233072529a600083ff0725299e000806b0725299600089990725) (ReplayFast.packedGroup 6 0x14cc13a82ed07860bda6f7c49317e618041e68b9f1bdd37a6689860109260df436084630aaa0cac46e8de90f0936062bc8d809aff06e46bf4bef97de006268ec26d1a3936ce6d982a097e72fcc33e4e018d7e0e341144bf58a662fd26f1cde311e137fe4f18a4705ed37f65d08bab079a23ec17b80ff148e1e144f1874e9bf70b146fcc5b10ee937de1c685ac9beb32f44ba8b850d1a22d46f9c8691be313440014da78e2a13646d34b0f99fe1c6458781f09bdf0bdc47d83c31b7937b66ed8da29bd734242e24de997a62f6421f82f711f6188c3a784ad148e278a6f3c88b0885379628f88069b5736ac05b4de38f56378643f87a09bbf03346eec1470729376e6798d929bb30e3435f4dc195fe2f4c5eb8bd9087e1eac6e088fa9baf14cc21b862310fe2fda6eac4ad17eb10dc311887f17e9374e14d869e9ae732646b94dd199da1d62689cd1305ed373e68982f69b9b0b9438f4d959b2a0bda6e5c51f0939372640b87649b8f1c546d34dc592a60e0a6e1c29b13d5370668685bf0c46115425687249b7f1d3c3c24dbd88aa16fa6a8cd51131936ee66188f497ff325c5ff4db987620b6a6dbc2e50292019430d4db5829201944a94bfd99c22ff25fdc9ef14452ff6207877b17fa04ec5fd4db394a62fbe1698bf382da2fcc5f782909b4702dc4458da311d136c638a87ac9b37366c30d4daf8e2a0fbc6d6c613093936ae445855511d21b043c983ef1446184c4a78839093a055c4538715007609f41f380749b533094453803a9b4f09f403a4da587862fb40594da38c26253c24e81570e2a367c13e82c100e936862a786f09b3f280c65586d29b3b1f444204d9b80ca23140a487e90ac211a26ccc469029201926cbc3b102e136565e98bd9087e301e47d8beb180e16fa6c9cb4517262e640e44d9181fe26126c7cc33045136364c68d8b8f2e035c2ed8a2a9b131fe42aa4bf3842604dc5f984549b0f07ec5be4d7380ee28846b987729b0b2f0c1d54d8380f60e846c0c6551aff27e411586fd085e34726beca27123135ee0ab8075129e110c6bcc8e9111535de2a781c49aeb312466f8c6f15cb28b457285dc9ae7205c1894d7199d6156c2f5878e9adf325c0df4d6d967e2d0c5a28cad109a35ae3bb8147023935a61328d67918a073c3f488b09acb2c1c2024d6399322e8c5d083810e620c444f388350b56322c59a8b3916f935862b28b2d0565357e5498cd306b22aae0bf8aab04c5357660984a50f2e28ac2ed80d7131a03c44624d5b9a3e27ca6acc797118a28ac6abc0f10bb6263406b4d55962e138a6a9c5bb0f660a926a8c0f1118934ae6958a629a9f0e546a181b69a9b0e640a3891a97ff32f445a4c0d94e62ffc6064d4b98f60b3c40083f49a930db437085bb0f660a9269dcce5170604d469d4d478c4222d26a2cb1d164630526a1c97d03a934d659e83231a8234d44c54d41967a2f342448323105534fe1c68a629a7b205c4ef4d3b830222a269cc3b1086134de4be83989a6b277c40b8a5a9a67153c2bb4d31862634be40b81fc9a5b1afc695c38d002134a61cf84d10015349e5318d25871a295a691c9dd0b753486086836d18161ecc2a2871f0b76129432781b115362c6c4f98c151a3f28441264d1d8b3e30ba68dcb1b16423052612c60118492fce47d8bd117aa2fcc68687ab15f22bfc68c4bf38e4a12b413a862305da0f0c5f94d19887e0bdc5f58d1785da0f0a68acd0d0f55344e13a82ed078611541f185bf13c623ec5238bd11a2312b4311843e9a1f081405b888b11d21e4c51189ef0aaa1804616849306fa118c1f78613093a1c543d6812915ae0b12686ca330e112fae5f5818a97db2fb40564c11912a3042605c0bf1815303e4838c0e9a171be44a84d098146270a683c69305c53416404849e9a07166c0f94d01877a00aa67fca410e3533f61b4889299f714fc0ce4cf992da18d267bc2810f6133d622480ba99e727543554cf185fa2092677c4c5025533b61e9804099d7283436e4ce98662215a673c50102bd339649a85f299c709243bc4ce1881a020266fc0f7119d33762bd81da99b70e9400a4cd994961ca266bc379113933562a581a499a725e431f4cd1852a1efa667c54717f533360d08bfa999725cc5fd4cc98c762fea663c28d17f533163dd8bfa99872fec212865c97172e2c5fd4cc18b2e2fea65fc1ef17f532f61dc8bfa9977009c5fd4cb9947a2fea65bc71717f532d61b38bfa9967223c5fd4cb18a7a2fea657c19917f532b61648bfa99572fec3f58bfc99532fec0798bfc994f2fec4668bfc994b2fec0ec8bfc99472fec1d18bfc99432fec0098bfc993f2fec5248bfc993b2fec3938bfc99372fec1bb8bfc99332fec3cf865c992f2fec21a865c992b1be403c4c938cd22fea648c6f91209323e37c85b8991b1be41ec4c8b8df2136c1c94c898e922ff2643c3df17f932160238bfc990728545fe4c818dc62ff263fc33917f931f65fe802d056d31ee5fe871d056d31e64eb8bfc98ef1ab45fe4c7585fe2ff2639c82717f931c62638bfc98df04b45fe4c6d92062ff2635c5b517f931a61048bfc98cf0f545fe4c6597f61cac5fe4c6397f60dec5fe4c6197fa15345fd4c5f97fa069c5fd4c5d97fa19045fd4c5b97fa0a5c5fd4c5997fa1f045fd4c5797f611645fe4c5597fa031c5fd4c5397fa27945fd4c5197fa)) (q (ReplayFast.packedGroup 6 0x2d345a58d210549393e7278414984b2ca461082c5184a04a457e8b010f5a3aa46138eaf0f56343456a8dce9d533aa438a4d7f81e235fa5f8cd0718c2315c5174d9399e622fc6c94e75940e39d2753c791194626ea755cad71d553a765678ac915e6156c2844eb5942217da748c91f1d221dcc40b866506262cba6bcc8ab18ae073461f853505a9300e4e687711585352648e84e705de10e412d883b044e017c5568aa49d3f021c75cc5df09cd3ab6756893a985330a45908b7f1d722314078898d01ae176c51587971d3e04341c18d49180624ec6064c0396362c8460a824d164a27cc5088eb9180613345c0814d1af21f845eb8ebb06563ad45ea88fb18422db45b488c51d3a03c405b8d7f111623a43c98a231d4e16fc5f8845515ca2fb46318c7718d231d405981cf0f9a1bdc089830f098602e4223831113ce25340de829f056232ac5a8890910aa108a6bccb7f1d3e0e0c6378ae49d732dfc5c08b2516422c6c60a8eb90be223143f4856108d2052403289310fc205341268d7918de2b926bcc38312a604346a4893b181a27cc5088e950b753abe6138ad51ca13ad675c85f116362c8460a8b251706342416c8c291d6a1b144628eaf0fd204cc2b084690292019430d880d148618e41524c2998522f5c5848d79184e2b547044d798aaa35e41954c2995aa0bdc5948c21058a2c6c5ea8ebb17ea1dd425685b1148e02dc4f1888b185223a44c287931b8b20e45114eb59d7217c45c08b7f17ae053445b8189118a1fa42b084690292019475a8b1b183e3aec0868dc517aa2ca461082c50eea16c405b888b11d21e4c5118839130a30a44f18c1918de2b9260cc7e1126230945818c1915ca0bdc63b8e269d6b0cac6bc855515aa309c7288af11d6935e65948c21058a35e46ab4eb9965230841628c2502522bf458187ad1ca21c546138ea89aaf2c6c5908c15049a2c945948c21058a355c4f98a110b76231475c8e949d77307c4628eb99b1a043275bc79311d12fde55d822c97db2fb434d83c317ee0bda75ac0fd15be160a6d2cda505ed3ace37c820c9af31dd44f785b1144602dc3c98d789aaf2f5c5508c0d118a0cac49d89ef0dc2288c2dd87931d2a23a4086888b0f2e02dc6ab4c2998521d3c47d4bf595fa2c045fa4eb18972315c3514e7b99be39ea757c0430a0a05946068ead87b627ca755c60109260df4067821f02fa0b7c012863311fe20843d682c50e2a30b4754c49d0aaa184c36083ee9d4f27bc68785551262309c6ae81b09d4b03e424688d5123229945f44ea39a26375e7288d14984b2ca45d18c2118460b141be81290f5a1c5424e861307de1b042318555065636546124e039bae380a750c78107e13a7e68e8a2b0bb6035c4c680f111893a7610289311aba06c45948e83058a3a6e2d882429d332b6466f8c49145a052c4e688df0e6630fc63088aa9d2f12b45648acd15fa2c0460c8bf50d360ad40598c83038d36666cc861a965f33ac5108b2f0b953a561b687b30549355e2d88a2b0eea355a572ccdf15762b92749ccdf157607fc63b822c9d23326433280769d1f2bc41d980fc9d1b2e2c67288a89d17340c0474e8997222e345e686731055345e5818c191a2e0bda743cd5d03613a165c58ce5026a261a60ecb4f169a0db46a4893b054a30343d98c1d13e52fe60338c5910ed2fae5eb8bd304ea2fac6868bf89b1b03c46c64e839b022312740c4d1073d39fe02d869504a939f669588b49cf721645ff4e7980b622943024e7788de32944c94e7199ca31ec7384e758f361242739c8190cc60482738c8d718e2175a737cc97116a34ac60b4e6d9cbe34b460b4d438732350c60b4e6b99b20482734ccf517262e346cf8a291b9337240fe4e6792621f82732c2750d35398e0c9887d132939865c5864b028622a272fcb8d171e086a72ec91f1c35396e13e89690e2a04a424e82c50c2630c41f74e59998612245e688f49caf2e2c20e886d035d39560c289c69ca733945c588a9078215626d7c38d116530e61958db3043e05f416f80250c6623fc61c87ad186236ba728cbcf17aa301e21f8c0705ed393e3c0831c9c9b0ec419e4e4b970206047164c11894a30443274d6b9ad632b2724cc3314ad391e0118665144137be5688dee9c3733945c585110912386a722ce0915f2344a721cb85168e2d240c08e2d0702295c188845b106a298c645862117fd383e0c98e0e9b2b2f6447d85bf1b2a11526dac4691b6a0e0a717cce11c5d39061d880b89b2b2f5c6ca4e3f992624443464d959b2a2be457d87ab05ee34346e0c3c304ea0bb26cacdc11b2938f64888da29c77321c52f4e39895a10dc311887f17f138de4848833137537f656a8ad11bf938d61778009160938ce46e85549c5b2e2c7164e3197862f1c3024e2f90aa208a716cce50b7a22a2715cb8d171e1d5a704ce0308aa0f8c2df89e311f6382417b4bf784ea2fac6868bf69c2719947094c2397462fcc6114e2999ea297a713ca470d3602ca712c54f0395388e27f87e09c4330b42aa4e118dae384270fcd050f3938763098807047936f66de88fa9c3714946a6864a9c3323143f485609c2f02cc21f8beb0d352fc61f189e3148e2fc270ac061078228a2709ccc70e2635ca708c62711b1383e17a80529c1b16b41c680c09c17309c2aa4e09948e2f54703c4ad0f56381643f84369c07) (ReplayFast.packedGroup 6 0x33ac56c8bcb1c2539ce66c8e729d87341c7614aab99a62aaa70accff1c2938fe66c8e3e9c7733d471d4f7599ee20527b9ccf500093dc667f80609edf33fc1aa4cef99de0b9a7b6ccef094d3dae677880e9ed333644e84f6799f20a627b2ccdb0e453d8e680849a9ec3334c2af4f5f99a6262a7aeccd30ca53d6e66988ae9eb334043454f5799b6284a7aaccf90c0d3d4e68480949ea333e44a14f4f99f205ca7a6caa710bd3d2e669886a9e93336c0184f4799ee0072670cce10b653d1666c88189e87341c2964f4199ea13d279fcd070fa53cf667a884c9e7733d40a94f3999ea0ca279bccff0df53cd667f88729e6733642114f3199b20272797ccff0a493cb667f8a289e5733dc4714f2999ee163a793ccf702093c9667b81e89e4733ac1f54f2199d6288278fcceb04353c7667580529e3733643464f1999d6172a53cca7909153c5e6838a2e9e2b2db40624f1399c20582788cd070cb13c3e68380dc9e1b336c5224f0b99b60dca784ccff147d3c1e66c81209e0b33641794f0399fe07c2780ccff0b313bfe67f83ba9dfb33d40e34efb9a0e0d5a77ccd070e013bde675809a9deb33ac2104ef399d626da778cceb04b93bbe684890e9ddb33fc38c4eeb99fe00a2774ccd304c53b9e675860e9dcb33ac3c74ee395b222aa770ccd30c293b7e669817e9dbb33bc4b84dab99de0a2a769ccef0f7130b664c80769db733ac3ab4e4d99a606da613cc7b184d392e55384fd197210b40c085bd1c96217c72683809d7f2e2c75f4e8597123a1274bccf51d2d2fde66f8bf69c5b32e47164e2b99d638aa72fcceb1cbd39866728e609c230d1c7084bff99be2ffa6cfccf51b3d39de6838e769a1f33647534c95967e325261fcc49187d359663e8d6497f3341c5fc4eb199b23ac272dccf5117631842b44d3b971634ea73dcb871cf52fd665c8e4a9bd32b546f44dfd9d5a0fca60dcceb0a5e281c04d4c1f99ea2b245668385188a15a261ccb8b19723afa74ace95165206c461c83890fa221041fc8185138e2d2c6068a7d163a3a8c60f8c1b118a0b94266861b00ca052423485611bfa1fa425685f117ea396c687814d00ea3b6c53e8b4b118a2ca40d88b1d0656307c172861b00ca052423485610fd217c472d8075040a37f46068c3907121f4442083f9030a271c60d84cd1d4630b42698cff19a62e3c5c68b870dbe1a5476986530f9a00441c686bf1c56086c4738cf907ce36aa76dc3831db6134c5c78b8d19b20ccc419821b08be15c43788ea716b62e0c7694edb8f9a00e476ccabb18ea28b26d5cdab18863a5a76bc4d319a62e445c686951a693a5661c83890fa221041fc8529181a16ec59481b105ca3a526e9c157129e23a272ccb0717222e346a08e591ba6114276ac4d10c393b4e06d8ceb19a62e3c5c683331066194c696821a984f339402f82690bad355e6498d569b6f30342dd8b291d2a0b940d84c1d99c2208a68fcce1098537f66fe89851072288c3c988e9111602dc10285f10fd22312763cd8d0eea231410285b10be23b1c68f87e9049a158460e84691b6e06c26a3cc9719be092c6a34d259a4a22ca611cc2306fa1b042318555065636546134e5b980a396c1024be994ae3a961c687ae9afb03ec081812094db33bc0874d558cea0b342468d5514da299c6be4d559aaa3a9272ac7d110820fe472a4c05804a0b7c5f5c17d1bdf087c6d9cdb3019e0df46f782ed17d6124c602860098733aac33588c49b0336044624df986fa118a6c6c8c51b1a3482617cad1185e2e7c19f808d1bf216241e64c2f985e1b9447d4c2f936230ba741c6f3013e165429c86a91d9b3b342038e829d5705746c1cd831d563a8c61c4c059d460caa6c1cd951d5530be1d68df98c9237e40a086f3013e165429c86a9185e2c6c766840703ae263406b85db14561e5c0868c1e9bf30504379809f0b2a14e43548ecd080e075c4c680d70bb628ac3cb8d2106560504379809f0b2a14e4354803f0eea37e46c182fb032e07b44de84e1069d360e5058d82985f06c4766840703ae263406b85db14561e5c2528c2e9d9b00fc3ba83d11bf135766ae87750b622c9c76682c49abb357459281b09bf337e46ae8c049bf33a1c1624e038e4a380c2564d1f9a8a0b145358a271a3e3052768ced11bf22fa2768cb231a3e0b125f4cd5d164206c2604cc0917d13b3e6008133089a0db41728c0498033004766ca6b14e229d41f94d1f94d629c402e4ecb9d96347c53d8a671d913b2e5398ead13e53b265138c149d8f308459482c49d0f2ca47434ead9d5a3b1c070894907253b1e76388b911120382763c00112c60e4a756cead1d8e000431683929d8f22e41b280e09d5b03840bc8392980329d453b8ead1801301653a8a7718093b1668382b0981b35141268b2716461b84508893b181a27ca609cc13165212940d84ec399060b5c2964ec19a0226e275fcce50c953af65c88b8f19de16826abccf517262e3409e8cc91099389e66f8c971cde22d473e874112ba279c2d5893f16f9306640586211cf937be56a8dee9cfb337c64b8cd31cfa22ba704c66b07112fb66208ac1189231d461f88df139a052c5724dcf958205340348c4915ca315c61f4ea396062c0457e8ea29a1b338449b4c0b98160a92757cb3716721812754ccd904c135e656c8c4918b235e2570cd070a5a2b843804d21969e))) (q (q (ReplayFast.packedGroup 6 0x203472a8d992183309485fc5f11c3142f66cd9040a1772a846128d1b0be2355470c8c2f1b32203452150b9894613f47ad8c351d5142de6ad8d1aa16b3ddc6a950b3996e414a858ccb716fe09cc13290afa0a6349c74650ada082354a685caa3154237f43b082251a1542ae5808afd0a663752854cc0b15422a7c8208dcd16922d1c7648d531ab5429e59e86ff182d302602e84e3123227cc362828510521d146044df599be325c6fa4d7395b233ac6b94d0b944e01746854c37970e336461b4e6f970e337c7374e9197962b647484e4399be32dc7214d6b80ba138c48c89f307b635aa852c05d09c624643628043181139d65798e749c1f140c6758e0ea1472af43c0865713f536ee5838147139e36ea850cabd01a606ec4fd509f957a27044c789faa13b15c44bb8f14a1372af4350846b13f53b8e62585e90e663b8a84ccb07102e12cc6dd5097902e1ef478a5095989607047715093957a0ab44fd5091960e046c6dd508f960e0bc46dd508d960e02bc6dd508b960e1a7c6dd4ea7842233643be84fd1d4d3b0e63c8ec29d3b1e6c54b8e9c9a9f2e1c66f8cbf167a325c66986df09d2239c6a782b29cc7325c66f85031cc5395e672882d1cad42265a08cd705f1421e5a08cd7024d42165a08cd70d4d420e6748b8f032142066748b8f0f4d41fe55d8cdf07f541f655d8cdf0ecd41ee55d8cdf1459352e6728d4a99fb33f45cb80bca0f32a3466884449ba32b3c6e8507799c6029283acce3085541ce63d8ce50ec541c663d8ce500bd41be63d8ce507e941b655d8cdf145941ae55d8cdf0bb941a663d8ce5044d419e63d8ce50bad41966828956a0c72d0466b84bea0c32da466e876a99e733cc5cc856ca0bf2e3c674862aa0bb33945c58558a0b733945c58986a0b3338c111505799ca2e2c0d74d859a06361282accd1166e149a829cc9719be22d26b7ccdf1add414664b8cdf1329358666f8c971ac1413e66f8c970565413666f8c970ac933b65c88ced17361f1a825c05d09c624643708d6a992b311c2f78c94985b2b640a3892f1859412656c84d10bda30b2823cad9071a0904616504595b2205c3b98c2ca0872b640ad8c2c9d5723140e78eab0cd61cea6bfc8c51afe073a704c8c51d5638226cec3831b3a0fe42944d1d8706347406b85da9b9b06c46e6864e982330440d84e559caa06c2820c1b105ca0db281fc1b1094a151281ec2a50f9a18e42664c0f854a1f343d98c0e985f0a9431c81329bc30bdc21f80b30f56378461781170a9130be4178c2e9b83370417b503b85ee0dd41844df9879a00ec3fc88a697e70f341958bf31bf136061e6803b17e61cba6c4cd89079936466c883cc97df0cac01d8bef08c5379619584931bf12fee5fd832a9d073a0c18c832a9bdf055c11e8def1bc9372e0ab8def1b952fae5f5868f047930161628075180a25a40944e9b858a1f8474d8d809b630b146d88128a073193c086871ea06f00bc3275035887e02cc31188129bc7378c21f4e0581661eac70288129ccb39940594db39b66174427d50338eba13ea6f3c0751bce3b326dfcdbf11f540c647d804b011940be01d84930e5d360e01d88dd114d388e6c18e2295871e042f38ac2987f1e0424a8c3ea05b1e0420a502b8f02210a814c5df020230fa813c5df045d40962ef8a1aa047177c37650218bbe09ea5edc14710962f6a5d7c1470aea2eba5bec14709622df280fc1470d6d40760a38a60a03713440e98baea033134408c8b7c991713443e18c8aa02f1344308501589a2228a809c4d1076d40462688340a01f1344225500d89a21142805c38d073a2eba656c38d00fe32b2804c38d0192322a803c38d04bd40161c6889ea0070e343ed500181a605445614aa581a6218c5524fff81a60b5461f4ffd81a627d27fdc0d30d913fe606982209fef27044958ac29acb270427b8d649feb270428a4ff39382093a7f8c9c10d8d3fbe4e083209fdb15c41238cac9e9b15c43a68f4c96a315c42a98b509fd715c44f84fe98ae206527f3c57105053f962b8896a9fc70ec42f28bda9fc30ec419e8f4c9fbf0ec43e48b5094f30ec43f78a789fbb0ec42984fdb876207827ecc3b101c93f5e1d8870e9fab0ec42204fd38d42096c5524fd18d420dc27e7c6a10c2d3f36350853a9f9717a43068aa49f9317a411d8d649f8f17a446f8c3e9f8b1f3422684cc9f871f344ee8c0e9aab27cc36283db02c93ad64f986c51d6a35527e0c81712522f6a7dfc817001e2eba7dec817134a32b27ddc8170b562df27dcc817053e2d427dbc8170d7a322a7dac81708f13ece40b81a89f63213c6b24faf8e863592582c0e716093eb62b78b049f5708e45614fa988062b0a7d3c4ed15853e964a38aa49f4705dc5524fa18a2e2a927cfc7fb187d3e762c58c3e9f3701a461f4f99829e2f6a7cbc32717b53e562798bda9f27231c5d74f91881632b27c7c0491e993e360d58b509f17191c5a84f8993062d427c3c08314f13e163218c8a9f07226c4f14f8194321e127bfc1e313093df644580b69ef712141c44f79919615827bbc10d06d93a6622681329a3b28ac68e4c098a0a30226b5c93b181310446044cf599ea35ac0a94e6d99d639b26bccd791d31397667f8e5c9c3733fc70d4d3599a634d276cccdf1db139a667f8e689c8f33ac7234e3799b238da6b6ccf51ad935c60fc8d709c27) (ReplayFast.packedGroup 6 0x30c41f78cf9181a2c9c5c98b23171a46dc8dc8b291c1239545218c3107de380c4ff8c0d164e2c8c2c8907118de31c48d68d991b3a38642f8820523263e2c108903ca37345dc31e84d3235a3f7c8d28d99078e0fdc6388e191b3e41c42f88d09040a3dc47be820b1d6e374c4409032a36f36547518c0d16522fec75b8f7d040a17c470c8d9922393fa65d58dbd227637028d9d177236318f48d25199a2da43846068a7d1652388456a86c11bfe0fbc6d691991c421b041f78dad14fa46c45ca91b3236233ec5ca81351fd238848b690e123562fec7118acb2156265c4008eea9fd33adc7be8a7d21b23a1a8d9d0d5235a2fec6cc8eb71efa08142f88e18a33337e431e81a309a643548d68d991c12452472a91a51c3231c42f882051efa3adc5fd8bd317ae38e44ff91b4a1bf115c6438faea36b45b48708dff20e2309c68a81eb1a21468e8d190371aa546c671086c107de36b467c8a7d17262e348d882051efa3adc8da8b4b16a608445ac90df020628dc8b89199206546d68d882051efa3adc71086c107de36b48b690e115aa37fc53e90d517f62f4c5eb8e39165246c41028f7d1d6e388436083ef1b5a29f486a8bfb1c1239545eb8bd3172e46ac8b690e115aa37fc67c8c0d17262e3458e8d53206e46d459491b1040a3df47048e55181a354c81b89ff235a366457c91b3051e45242508d4aa36b345468891b51c460a3c8d28103146e02446e990331fd239928dacbd717a61ad48d151b396523adc71086c107de36b453e90d517f6382472a8bd3172e45b48708ad51bfe33e46068b93171a2c748d28103146e02446e990331c2e3fa66cf84b5078e3fa46dc8f2718560ba484251b18be246aa8d7d1a71a3146b66068b29223946ae6068b291c32366488e51a99c2e39948d3caf91a294696521903ca32b46546808b91171a2cf4274882b158a160a8d1d1a1132e27fc7758ab920dd46862c88361233f3454688519d9002352c55c8eeaa3372bcc2c151999b3e30ac8cbcdb9078d464e7be8dad19f22e4c5c68dd91bee367c6e9858d11c2371c8c98da4a32b2e3c5c68f2309963c628c9cb8f171a1b7c4738f229a6334c478f5191952a2aaa8c7c9ad1dd546365658ac91dd5462e6ef904ea31314cc2c883611ba9461e84c85631e1d46165d58e211b7a16441b08ad51bae37028c1cd99208146065938d45163a42966aa8a6914de29cc852517f801a43f28becc4122d545ee48f9174a2f3410470c8d989a4b2e0465d88ed0d063b14692914ea2ef2e8487851759b86403c5c78b8d163a397c8b9cf19060632428b8cc3107de3a1c53e8dd321c937e6300916d174237e28b7c43d0b0545b67438a7d1b8a3adc872516b8ab63e6a870cbab174243828b4cad11b11459e139904ca2cb2f2c03890489e4f2e4c5c78f26a2c731d483f516196922d1c7db515fa186290c5508a9f181e40dc5a48b471d9240f46ad515d98863d128adcad51ca218028accea30c01455e19b84131ee1455635a85911f5d454e65f904ca2a31a547ad514f8a4241728a6c9592099452e54f8dcd181545267118e18a28f2f845f38f6ea28b2d2c7f14f15989a0e341498f14a2872f4c7c4514196fa075289fc6c115a22fcc6c48d950c0144f61838d14a27722140f58dd6a273379c75b86c117f60fbc7638dad1b8d44de5498a51155544d66e68c0aa267305c695904ea26315f448f82c11e3e367c40d8dda9af740fc6054ecd9d9a00342ad8d7aa25f0d4c60e512d96fe188465e893920a637cc754512ba082303a894cdff1b7d3bfe3378efea24f31c4783512598de41aa891c90910662dfc65e8a0f20a635dc6f884e510d23cb45af8e36a243426c0448c02a23f2da458d89db0e82414c8268303191d44768208d52a2372bcc7d351199eee354a88bc48f222b40dc6a95113a082303a888cb7f221f32fc6b0510d970632fc6a3510b948630ba884ca6914de441e513904a9d0737147418eb71efa3b1a882c8f92129440e4ff8af70d6a141c7d78c5920e144066a88d1ca1ff322484a50fd952e31147cd4c238d82308c7518e0aa1f7029c7af50f996da2da40898d1ea1ef0ecc7d74e398a6638e287ad0e721d643cc7518bfaa1e72e8c878cad11b0143be7bb90ed9aa2362a75acb1b1d963ad45348a6f209543ae5d186011bf32b446fc50e9975a2e8c87050e798422c6c6e28e831d6e3aec872cf7d21b143866df90e0a1c72e8c7c090e195a23642795c81b1e55437e6d88c0d2186290c81e4f81a1562c0c5808afd1f0236fc81d8bd117aa378a855d0ab160637fa86ed0c314862a8486e903d1d6943768208c0ea1b7333c038857d1e7542de5648acb1e061d1c7804c11959e2b245798508a16b2a8454f90b51822302c5a38aa1207e42d485b4c119d6a304286cc2051bf617c46cd8db6a1af303475a8fbea17b42f468c50d59816430c5508a9f206e354c6068eb51b623734869c5f11b3543468618a9f206e3f0c7e28dcd181a42fe6cc8db1217d433e59f8b411d5143365808afd2197399470b90bd979e345275acb25216d43267118e191b3242d46c58d511cce309485650c7a1862a8454f90c721922a845a382110b7a3ad485d8e23217a354a864c28f206e354c58f50c7a1862a7c86290c314862a845a38135207a3ad258fceb5163e1b143708164963f2c6458f8c14a18b40dc60750c39c12)) (q (ReplayFast.packedGroup 6 0x41cc35a8b151bad2d668e58bab1c4236f4701899704622b546e091d5233247245218c0d16b2068c6a9903d22ee40dc8ef91ef1e062ad47584b59a3962eac7108dbd1c0627fc56a8dc12392290c6068b29223a40f46cc914918e2474a8f7ce2115aa2eac6de8dc10d6a394429b8d14a3972eac7108dbd1c06265c6ca8c3107de2b546e091d5233247246068b27164618f41478131042246b48bb8d531f12366481b8e811c3245242f89185040a3df459e8b8323be33c42d18e4d014e38728efcf091dda19bc8ef51ed9ca63c328ead1d5233245b48708c0d165247a48c091ed169644746cc8ad51bfe47ac8de89972396303459491ed223a36648b690e115aa37fc8de91d523d647a48c086c107de36b48cc91c9148647bc4aa82711bf2242481e8c711c3217c41028f7d1b8e2d641f38e6b1ba547be6068b29223a36648b690e115aa37fc8de876d152a3ba28e5d1cb1bf225548f78bfb1d6e3df410285f11c3147c626b8e28a3db47548f49181152a46648e4916d21c2303459491ed12aa47c48f49181239245b48708c0d23e62b546ff91bd1aa6471481b51f3981a2ca46cc911ca3e346ac88e8d531b3240dc56a8a9b153a37fc8f591bd1bf208c44ba91a51d6206b41128c4114a23e6a8f7cacb15923c0a8f6d1e923022a548f4918122da43848f68d9915aa37fc8de876d1dd147b66068b29223946ae71191aaa3d747348dc8e18a3d347245218c2ea3cf31d478351e5a0ba349c8b351d5a392290c8ea9177185e46044aa8e21175636f47018a950eda3ba28c5d18b1c55478e8278ddf1db52fa65f48ce0a3c331046d3ca9722d545ce0d68eb0a3ab47545d58e211b7a380c118876d233247245218c0d164e2c748e591ad1aa630bc6cc90372302452454d8a9d12ea46947588ab1035a35ac5498f4aa3bb06b41124e6b8462310c73551cb981a2ca4416911d229236628ead1d522ee47245218c2f23021c0c7108bab1b7a380c3b691caa3ab47547108d9518620fbc6d68bab1b7a380c4ff876d15aa37048e48a43181a2ca488e8c2f1b32460470c85f123ba08146d291cb22e609c46d351df9a2a1ad472851d59c422eac6de8e032392290c6068d53185e47528eecc73184e41c468a801f1ca146d60d191491b3246b28dfcb4b17f638648dcceb7236f17c47be8204a36347248d88c0ca3072ca474c8e19230547666e38204a33346648e48a43185e476456a91b7237246fc8e48a43185e476456a91b70346388c8da51bf8c3e37e2615c13521a946e66068b29223a366456a91c914862eac7518d951b7a38646188dc1237245242f883ef1a2a0a3c0d1820515f240f47be8d191d6e2fec8bb81031856374a8dbd1c9148630bc8ec8c0d165244746cc919922da438453e8dff237a27fc8db8e210d820fbc6d691bf21aa0844269903d1bf231c40cd9070a37f46fc8db8e21181a2ca488e8d9917f63adc7be82050be238628edc0a71c9946d66068b29223a38646cc51bfa36e46648df91c9181a2f5c5e98b29223a36648b690e11bfe46f44ff8a43185e476431e903d18e246d28dfc61f1bf146de8e48a43185e47646068b29223a36648cc8cf119f22e3c5938b23171a3a8c6ca8e19236e30c42f891bf07de081481e8dad1efa18f409882111d6e3e245fd8dc322ee3c7c4a58dc69c1b38346cf51d9a33206248c051d7910a3f9e0f5919e96b32d545ac8f7d1c421b041f78dad19e22e3c5c88b8d163a09c44aa81111b8e3f9c6fc517396aa2d647be8dad19e22e3c5c88b8d163a09c44aa81111b8e45dc7f3ce1d12123dac0c3826f1fce37648b98f1ea3ab46048e49037238b27fc3b68a951e962adc8e29067226e315c7cd51d3a27641c28ccd19915aa4724521916d21c237fc6179181181a2ca488e8d99237a1db454a8ee8a3a33cc48e7ccab1e1d47367518d9517f5472e54a8ee8a3932ca47048e54a38f3df45fd8eb6a38b2a345938b1d1536081c6b551b38a6e0ecc47290caa3872e3c5c6918b1e453c9e7939086a37b45b48708bab1c0642ac6de8e191c4217c41028f7d1d6e2fec8ddcbd317ae38e28cccad5165246645d58dbd1c1239546ca8c3107de3a8c60691bb1a3246f46cc8e190be208147be8eb717f6470c8cc8ea31b2a46ec8de8d991c3217c41028f7d1d6e2fec5948e091caa30348df91b323323a8c6ca8bab1b7a46ec68c8dc11ca234548de8d991c3217c41028f7d1d6e2fec8c28c3107de380c4cb89ff1856374c0718eeb162a41ba8e1d149051e068c8d29177020630ac6e951c195e61242615cb3d1efa3adc61883ef1b5a33e45938b9316462e343398d9f11ee12d41e3900d16a236e47448b5316b213a46158dc706be40ca8dfcbab1b7a37047288d151c0627fc6388c26a37b3034594911ca3772eac8cc8dbd1b8236547518af91a2a46dc8dc8d99181a2ca488e51b99652382472a8c3107de33e46068b27164638648a485f1026a0a3c0d182051f1a46947be901d1d6e2fec8bb8103146e02446e990331b4a33244768cbb0d063b128dbcbab1b7a380c4ff91b719f63fa48388c5915ee3eba8dbcbab1b7a365475191b7070e46e45948e091caa290c70189ff18620fbc6068b2716463df475b8bfb22ee16448388c6f18e246b46ce91931f16084481e51b9840a17c470c8d99235946de5d58dbd1b822be468a8b291c12395470189ff1b2a) (ReplayFast.packedGroup 6 0x257c7845193a32647a40c49180a45314447e05227883a144471c5193a2da43846ff9193237a36648d6521f954646fa69ac70d1a31464e3b691e923022a547744e699cd2374a8aacc871f9139f642c8e7ca4432e545cb8f6e9d2b2b548b690e1181a2ca46ff8e95244245548d54e95a37a366488e521b95ee3ec2912d1c9148630344da858d207a355c8b84aa1954246fa910d16d21c237fc6068b29244246f46cc911ca4434884678916d21c237fc8e58af303121e6c91281df1b3247ac6fc8d99239647245218c0d1aa630bc8c0921b1d2a46fa90dd1cb235627fc36083ef1b5a472453e90d5206e486c838906f18b212847d791b0a44b3034594911ca44734248385221a2da43846ff8c0d165248848b690e11bfe472c8da8bab17222e3411889ff244647ac6fc92251696464c69a876d152a3ba269ad18106462cf45c186951ebe34d452d921f1f81489645b91cb23562bcc36083ef1b5a29f486a921b01fa2b7c2c15223981a2ca46cc911ca44346f46cc911ca43f13248da869517063d7c39c805b1fc2335c8e58b4b235647245218c0d1c3217c41028f7d1d6e2fec90f84c90d2a2e0c7af873900b63f8442a8eab18ce41c46848107240e0c3c866521fa07a31c48388d09240e33e4758521d98e2419a90dc1eb110a46c290cc82b228e2dcc0475217971e2e3490b4d2b9a56414a8c9d1c9148630ba67ec49919f9375629981eb110a3752734c3e71cd14636274918aa2ab187c4008af322da43846ff91cb13fe265c45b907120de03f462c8b1322aa36dc6cc918d2361479e2999071184e07ac6ea4b0f8dbe39b2904c1eb110a38d260dcb8f171a247c90bc8331e3d37ce6f98bfe9d0f1b041f78dad1d0e29f46e390d8a42b37041b08591217947e66378c26a30b099474651cb975638846de8ad5239646148d78da523f2380c45b8dc10c3e482c7288e111a2946be6e086830c1246ba8c2d1f90c3e46146068b292292366488e51cba3f2187c8fc8bab1c4236f470189971b2a30c41f78ad51b8246d45c88b8d23962cf490a8b89242e36949058dd71ca2346468a8bcd1836366470c91f50be20a2425a82051efa482458791e719f620aa60dcc0d1652447290bd1cb242a2e2459e91f91c42365461883ef1b5a2eac6de8e03116e037c56a8e091b8246d45938b2319763afc005873114ae3a047dc92171b32386434a85f11ebe08142fd86ff09d23df46e38e1d23aa2bcc8b78d9d2326306a90bcc0d1652447260dc5eb183548566068b29230a45246cc911ca397472452191cb1c422eac6de8e030eda2a5477451cb985e46028c2caf31c422b548fc8bab1b7a37048ea8e03116e27fc8c2907101fa316458991caa4273a047ad52119a6e30e2904cf7d1c062e4c67c868111c2374c6d18cfb0ce6346457892089baf28e44af8dd6961f2c3c7768d1514723942907ccc5213148366ab8dd2a30b47e45d58e211b7a380c4ff918520dd482e35a8af714724822902d2051b81482663f8faea40331fc900520797061a542648f5f1e6a474e69984e4a40b0b6412b91ae9b9337246cf51f9a2ee2b547108bab1b7a303459491f9223a366490291f322922cf419191d2a40b0c8c59e8e2117563034594911d1b3236548da8b2716462e445c68b8323a645248fa82891a823e5c290905b00161cc47408fb90d2a3d7a8e9cc0d165244746cc8bab1c4236f470189ff15aa38246e091b52392290c89d91d320e240f46318c6718de3aac6ce885904e639ba58ac79b1629480e6418af308ae48063868fae9c77262471d51ff93123bca8fec0b10b0547ee41983331cd947e68e48a43185e460454a8e21175636f4701876d03123ba28f9d1f31b8147de2448f96a3eb38846ca8b27164638945a8818120b547165c08ebea3e7107428891ae9cd72a541388ee8a3df45ec2ec8f2ea3bf189c3868dd6962b2eac7108dbd1c0622dc07e8adf0b05473e8e78f1a9fd332dc75f51dd8d622fe28d8ce190be208147be8eb717f62f4c5eb919ea3cf33c437f8f090fda38728ccce190be208147be8eb717f62f4c5eb8ab2957313a472651d58a6e0ecc6eb51d398e2474a8e5d1551bad46d66068b29223a36648da8f7d22da43846068b29223a366456a91cb0d820fbc6d68a7d23aa2ae48d5813521aa3adc5fd8bd717a646646ff91bd046247246a9903714860a3c81e91e71c12367465b8b8923d646c46fc89970c3e352c89c86df09d2462c47391b323b946d610285f11c312d66559861f23b92ace29b83b3233d47767848eed0cde1ad48cf51e7953a2a6c8f38eb1188247726a5ca9d153608c48b991e104492ae68e58c0d165244746cc8ad523d646c46fc916d21c237fc8de89ff1aa647548cc91c914862ae4108903d18e220048384ab9a2da438456a8dff237a265c4ff86c107de36b48e48a7d21aa40dc55c916d21c237fc5e98bd72342352a55ccbfb1d6e3df410285f11c31352e6a58ab90c3e3c228d8d1d509a646646068b29223a36648b690e115aa37fc8de82312362068c8d591c91aa640dc4ff8e7115663ac2872c6c107de3a1c53e8e1d21c9472e8e48a43181a472c5ac903d0c3e2eac7108dbd1c0627fc56a91d522ee46d46388fe920e12d668e58bab1c4236f4701899713fe2b546e091d5233247245218c0d16522d6409a84d3223a40f48bb8d99229231c48c28f091dda)))) (q (q (q (ReplayFast.packedGroup 6 0x49a6876903ea4cf2dfc932c9390c422ffa931c93917fd4986622925f870a3e6a92ecbc717823eea92dca271ad5496664982171e35495e75c80589c5f0d4c7175255831e381a929c35b183938be5b68b691c5d49463738ec0a49f3fec2754e43963624e4721524d829a3e6c8368ce71a023c82925cbcb208937ce49c8df2a49312248464df396fe13f43108df31a1d491e79a83051e6d491617a8a78a3ef2f847e052078d2a2cf45c183231ebe34cc272920723ee3cba921d03d1d6a44aa920cc0b1eee40fc6a98eb49cfb32f473e523f8efa2e0c65e8c18986b2e0c6318c6f1a8e36d2884d1091ab53a9e108877d1d4e30d47ad4b1fa2122c7a6a5cd59216945b66a88c2f180237ea91ed0c3148640f28ffc7fd23fd47268e48c0d247a47a48c08a9522da43848d68d9915aa37fc8de81890eda2aaa91ed0371aa543f600690fca36b1cc43a08cb91b3245b48708ad51bfe46f445b91cb19b630e468485831a02281c01c8e871b3a283c8274e9598ee36928c9ca0f231529f64c4858d1de548ee40e8e2795ea4252906d20d1b49472e56a91ca986f13947b751cba39630dc7438e27247629f4704919322da43846ff8e95236a47245218c0d247a46f46db814d207a34a46a58d9c9a531a545c48cb70dbe34ec6948f5ca47b36646068b29223930de74a8a7d1c1230dc6db8c0d1c4e4724521903d22da43846ff91bd029a3c146ce8cb72476464c5c491b50d2a34ec0058e81167a3d7a61bcc0d1c4e2ca46cc90411f8a1e6c579923b14fa3a548c98b89236a304c0c08695167a3d7c0ea8d371a76416c65b8d091b6a3c1474f916e9c4f48ec53e8e95232646d459e922597121a545fa8d291ebd48de64d8c1ca477464c8e5923b09d23a1a71fccb917ea392471f523b99e229f48c9916d21c237fc8e591c91486303491d91eb237a2a8490f8a0701be0c8c6fc9237207a39664da8e58a46f472c91d91eb232645b48708dff237a22dc1918df901be281c53e921f154236dc5798cf11c122d2c74a8b89236a2cf434a8bf500161cc47408d2f1eb648dc72c9225236548ee6068b291b3244728d8c859209d4656712908ca1ff2bd487f4a7da39629f48d68d9923d6465430f8df8a10b368471f5195a2da43846ff91ad1b3246f40a691cb1c1229f46788e9523262e248da91c9181a1e6c4758e8721ca397c8d29195239629f447590e50f363a1c6788e9523262e248da86df210a002c74091b0a10b472c53e91ad1b3245b4870879b1d0e3a548c98b89196e33c436f918b11ce46d447590e51cbe37fc8de8ebf1d1a3984684851123524214053923aa32b352c6ce523b9d023d726a5cc7515c9397e19988331cbe117c69991b1814e3d726a1cb8918720ccc6a14a7da2da43846ff8a7d237a36648d64c3d8d6a31fc51c8fc89cb33bcc77b855b10a2089253ece9523262e248b690e11bfe472c36083ef1b5a46d48e48c0d14fa053445b8e5921aa46b47048d99187a2bcc8cc8b3d1aa640dc8d8800b1d02305c91b91a51a9648ec74351b1a326472c8b690e11bfe396460691c90d820fbc6d68a7d21aa46b46cc8b3d233230f47048997029a3a545c491b52362464c8e5916d21c237fc72c86c107de36b453e90d5235a366459e8e0923322bcc61e88b7132e3a545c491b5164e2c8c65c92371d1a398460b8a5b00223a047dc8d3d1bb2450c5ca8ec716b23df467c91951d2a22dc579916f1b3a32dc4cb91931712334c8b690e11bfe2e2c8e586c107de46d48e48a43181a352c5ac903d19f2163491b8dd31c4e324c51a8c36a32b465474351b1a34a352c743923b1cda33e47768f090d6a19bc8d8523b8dbe367463a8ae4987b472c8d68d990d820fbc6d68a7d21aa30348e48e59116e265c3ea919322da43846ff86ff09d2439474391991aa640dc1658f091dd61ad44c091b100aa23643888edca42f1a946bc52359ba63df2919cc7d1f4d3c1663a843d20d9461665791849a9726d46a54e59a39646b46cc91eb1bf2382445b8e9523262e248b690e11bfe46d48e48c0d17222e3459e832315e6396400587311c4a3a0480684e5182e35047828d090dce107491b91a9234a3d1c74386df24653c1619191b5164e2c8c9108fb89cb3472c8d6916d21c2464c1918b3d0d820fbc6d68a7d21aa382460691c9116e053474a8b891bfe46d472c8d090dce107428891a91e0a36648e58e09072222dc74a8b89236a32e474682651c323aac2f88c6d040a3df475b8bfb172a2e5c91b8c1714b600446998d2f1bb2139491a92171c2a320c7438cf913a63d0a782d1a518f23c1474a8b89236a3a046f890171ebe305c61e8e95171246d45d38ba1196e1b7c7468ec1146a413261ed2391b393c168428e8d196e48ca72ccd992396382474a9193171245b48708dff236a416c75f8521194a32dc65d8e591b3a46a405885830c4e1c348d84f4798f20e4411889d308363d0c6308f0699fb3cbc67e8f6ea46748cc6ce50858e0a17640498631181a47248d28c79235a36641c882311d2a472c3608b8f164e2e9c5c98b23163a09947c48eab210a41945ca8b971d8e3d1c70a8f7d19f23adc8198a55187a3c1291cc0b120d948de19988591d0e45bc6ce4e2b8dbe38aa91ac6c107de2e4c5c68eb71ba62fec10b8b951b3d48ce0588582a46331dc3d4906ca45f0244783522d8a6e0ecc71a522b8d02) (ReplayFast.packedGroup 6 0x4b9e7be8eb717f6302c2f88e191b3237345ec8dff1b7e2d3c9558b4d221230546908d8b14ce2c7c54b8c4925361b041f791130b024b9c6da8b7f260e310454b8f7d1d6e37146d68a2500b24bcc7e390211ba6339c2ad839b2506371c6c88d67199e2f2c0118cb1251d4c1e55b8e67260e2dfc6208a971d6e371465b92a11aee34fc8f68d69250618a43d28c3f25e6339c1cd8dd3256a3642983cd5f22714c1695392cfa59e290a981c75f15e63fda980d2f302962b9297bca9714ce1bd43af8a2521363fbc97b8fc718ae2b9297bcfef152e312416892f71fed4bfe60f8dd29f9b2a5c5328f4b1dd2044452890791f9a3e7297ec91f25f720cc4ba8f2c9ce320cc7964e3d9efa374c6d68e3d1b8d2ade2c08c7b15563d2c2c28ab7158639c295acccf17964ad2975cc7515c94bb67688d5d1ef644249768ec8a5f32a5c3af8a251fde4be43af8fef25ee4baa97ccfc718ae2b9297bcc5315c94bd60118f929cc737c47318d610046406a805ce8d0016295c6f88e631ac2008c80552178ab62a5c57a92169587051418e909b15854bce54b800d188a3f1a978c05920463bc2977c741257a3e627bdc2050be23dec72a926b148637ec6178c00a5db29ac6fd92411aa2362a975ca971892299c16891370ebe427c7fb52e98ab630fa7ccc7411a7e49747cc52e798ea310454b858125ce31d43af8fef15c94b9e7a59137156230fc3148f68a5cb29ac6fd926aa5c70b447e352e19f563ae457252df842213f45c1805b085a32f491f86211a8e2dc41c78d971fc22f9c30252dd952a09c455552db9972398279dcf4b156e419a722c01f233d344e6898afb1c89364e59889b2a5b33a8c6ca8bfb1d6e3df410285f11c3236647678dfb1aa2362c96c4f4194b634bc39c8fd91e82364c79d52d9a07e302a96bcb87026a32dc7304f53996e35828c8c879232244527faccbd12ea4b1475f4e798fe644527abcd691066394c6a68e1499b3084486a527d86662e0c6b4927c9753336c5bf90e3116e43a456a8dff184a2ea45d68b6916d62e8c66c8a070b0634247ab8107219a0c3c86a812f0c323cd42ec87651236404495f8e7917b53d5e6848cdb16022bf454f8e671eae3afc267800b1fea37c480b8f53209a341c76051f796fe283c94688330e820e3c6bb8df11b2e139443490d51a1e448c5af8b5d16b6122492391f70c094b565998f22a5a70b3c89a52d1891e44d27e5c7f31f9537d66498cd9042e37d2967ce091ca94b3600592739daa3daa938cb811a42362c6b38d69230a49c452b8c9b1d4a49ca965cc5b1f8d4b263f99134a58f430c5218bbca1ab4354861910b180142266b38d691faa390484452c597522da45d1800b1c4a37c480b84e5209a49469289220a58703ec88a52c1a06e354a95fcb6716d6330c95ecbcd1f7545763fe915ca1772c9485d522998f24aea88fccd3184a2eb466d85f9127a399c87a8cb7223e3e0c0058ebf1cc248a27c1cb691be24a2c7c152bb9e0e267c7b452b997ae2f4c71c92b79b8a360c5ec8dbf15aa37fa7b9cf7318ca32246c88bcb0cca4ad60119042a06b2c0c81a903aa56748c43d48fef00ae056477b4c1f988a307a958ccf91d6e0fbc1af858d2066374c5048c931e61392627e8bf51c92343a957c5bd22954a9e36083ef1b5a2ef45fd8b4d169e3b248848c2f254e30046d885f0a21344245398d5a977b42a46cc8e190be236c46178c00a107390467082e91fae390453c8ce1177a420a956cad11b2140d62998b0115fa38145e79034a50f2e0c94352ab9c324aa66cc90aca54f366c88e52a59b6a32c494c52a3a2962d245a3910918294a86310928a9bc3140c7238e0f21ad4a7665b8b8116922d1c0c091091d1a305400586211be24a2a60fc385183e3d367ff806ca4a73df475b83ef1b5a371c92983ef1b5a371c7be8eb719f23d34819929d03ce1cc482d841d0a223782929cf4514aa40cc2898f4d840616dc5a3882d253e3d341fb899d0f163cb4795857d19e538c62168b811d1a295c752800b20220e0439890b51b163df475b8dc51f02360c94f9033253a3d1466b8a551ace38c49298bcd0a22122464e9098a53f080c2db8fe0a53b33e46978fb51efa3adc1f790331bb622046e9857d1b4538c621683cf06b63f8471884c91f814a6e6a58bfb1ab2348294cc24b10162cf45c18d47183234fc00888ef1c9a0c8c7b251ed91de295c8f68e8ca4eb1f3c37f92751f0d4a5e6619295979a4062695cb3d09d21b7c6958e4ca52731ac1bf8f689f072da458d8df1201e323c859528b996e4a2a922ca3124893c7e6968f1e9a27380c29983e31b7a344c7c18bd117aa2bfc6f1529194764a3e6b08d77208539162998e44a5174a2c859512f96da2da4897528da0a64a2e181904ca51313a465b86df1cdd422668f8c1d016a4222898c3e722614a1e1258cb718314a163108c97167a2e0c27485f51c9a296c00881d51a7e351c6b78c9f24ba064c0118baea50731ac2ab8f68a5030534836527b851e49ec7ad527f967a0c8c31e8c16a4fb2cf4147927724f73a0465c800b1d1949e6688801f1cc949de2748c16a427484c005527597763612877cbcb0cca30b2934d2691d6a43bc7e25269a4d23f0a939c6db24a549c65c08cb904ca1b6c7468c4d9c923aa284bcc4d212d49be091826b14f143b68769240a4db3564920526b9a46)) (q (ReplayFast.packedGroup 6 0x2e545cc8d211c3236d487e90d71efa374c67581630582244471e908511ee12d46318dc31b4241b46878d0125a9435e6e392dd210549ce66d8f7d0be24aac9888a970eda1b041f78dad24e636b486a527397f62e545cb8b99173643f47a58ee9210633442608cf104e238746e38e3d024649cc47b5137a5721b041f78dad14d636c42f892ab26224a6c6fd92ed226e2cf486b92ed0d820fbc6d68a6b1b624ae494d8dfb226e2cf42f892ab26223cac5c3824b21aa2fec5ec8e191b32444c405862123c24c346e350d7a1ae2e1c12590d117b238646cc9113101618848f08f5b25ea371a868c6c107de36b486a8bfaa1af2cf49559311152e29a411886c107de36b486b8dad21a9435e5fd8b9517322e6c5ec8d211c3236646da91131706202c63a8c4123c243f47cd8dc719ce17d427492770e72296c69e8d2f1056368c5e58cf921ae3d1466b9244a61b13a49864f2b99b617c49559311253608c436083ef1b5a3cac66d8b3d0be22a5c53590b521a230ac70c91e11cce36d46e38b83101617d42748e4d1a5a4932795cbfb172a2e5c5cc8d211c3236646da911318ea31048f090fd1ed24aec7838dc719ae40cc67c8f2b232e368a89bca670be24aac54b876d163e38646cc911318823e6c89b9082a5f305349754e45a35231cc8388c271c8935f651d89651f7d420e6058d9b1b9942166758f7d1ba6421471e4e05896a36847984c358b8e49c66648f38a5733adc7be8a6b1bf643b2911c2711dd149366388c410462449c67c924ca5db4bb496792a71d6e3df47688d5d1ef64a968848ec8a31f31bc83850af9706092c3108cb7215d4bb636083ef1b5a4354976918f1efa3adc59e92a50d820fbc6d68a6b1b6217c4955931117f62e545cb8d211c322e0c40592230efa48fc7ad8db51a66139495c8df506463cb47b79139042e34246e992f313564a0a95cd2a525da463c7be8eb70d820fbc6d68a6b1b6217c4955931117f6348456a8e1910162cf45c192230efa3d6c0ea8d37002234fc91f8db5181636646e68bd91b8a3dfc818903b17a64a6c95c92711b324b4c61a52719cce32e461c92711a1231a48f691390866484a941caf30f3645ba909caf3087a45bc74f906ca3db202c59e8b830efa3d6c0ea901f002237646198d3317b22f4c2748eef187f1aec7098d0f1f262ccc3178f1ca4474bb48c78f7d1d6e1b041f78dad14d636c42f892ab26222fec6908e1910162e0c6058d991b9a2f4c5cb8b95167a4a9488992231d6e2fec36083ef1b5a29ac6d88ad5253603ec61f80fb0be22f6475b8dc51efe40c481d8bd323da17d459e80fb188238646908d8b250e484c6da8d6726164a0a8f6ce6718e247b261fcc3f2271488e95c83231ebe0754699901f09ca3cb47b78cf912f637ac62092871b6a31d49858e729beb1df441980db1e5a474c6fa4cab99564232973cfc725cd4a96533918f1efa3adc36083ef1b5a29ac6d885f125564c4494d8dc51efe2a5c62492ed19b62cf4952877d051e336431e8e672482302c5fd92b918f6362c5e98bd915aa38646cc90311b9a2e0c405903b244630d41c78d3f0022393427486ff15e62b0c8f6906f18c631bc6338c7319c612846da8d671c0a188436d9082a54b463c7be8eb70d820fbc6d68a6b1b6217c4955931119b64a6c6e28f7f25da43545fd8bd317b2348456a8c0b1b1638646cc90311b9a444c81d8c41254a3adc6e28ad517b23dfc818903b262234842f88e1910162e0c5e98e39167a336c94d8a690d820fbc2fa84e91c9a1ce452d80111d023f6469e8d2f1a7e376408a8d7d034644c47338dd3001a4be46da86211ade064c98a4d7d97b23adc6e28ad51bfe36fc6908b9b172a1b041f792b91eca4a846da8c751afa374c1608d7910554a9689c855b25d218a49418d67187e4ae40d18e6725f24a9261acc3523db47b47f88de2987f31042ad8a971f3a26d4219922d187d4c5601190d6a5f331ec6208a971892299c97c8f9d1f3e378c84d8af71fed4c4e6388c411efe40c4534930b1e0e3da467c809119ae40d49228e1321ad4c4636083ef1b5a43545fd8b4d169e4c3e8848c14a61b393497ac0111a6634fc6b7819325e94ba66208a9725d14c2e63a89611fde2b9261fcc41187e18a41708eb1156a3c22956cf81173e4ab26bcca97158a2f2c6c8839b097a35e2984cbc71786023a95acbc7178610628c7ca6b1bf643b26becc411afa4bcc3d251ed98f62a5c6248a6723d93fc663d8a971892299c613866f06c23fc456186910b0a463a8f6caf70b222b0c838528fa252360a97ccc7125f247e2911c3610b22378a8abcaf30c3e03f2805ccb72015496630f858295c7202c72652b1973e36a26fac80b1eb94be618e902b15c9484e5c4880b24264612842d08509694c1e2ad8e6b20520162973c14b15c94c160b188331a1d4bb69768f7d1d6e4c1436083ef1b5a43549768f7d1d6e1b041f78dad14d636c42f88bfb17a62b546058e391c3236646e692e71efa3adc5fd8b4f0d820fbc6d68a6b1b6217c49558b4d221230545338b1f260e3df475b85f11c3234845cc8b97172a2a5c94d86c107de1d7c512805925f23fc497990231b6a374c65e89390c422dfc93187411aee37c469784e510d238f42ad902918ae37d44aa92b11de62b8c7784df5a572085c6fa92591b3e399c66d922322ad4c1e54b81891555) (ReplayFast.packedGroup 6 0x49149848e6718e24a3c9898db50c4226cc9378d849ee73dcc9428c4103aa34dc39c8d97170610b485a8a97169606048578d3b261236d46518ca518c63e7c0ea8ce7001a374c7a0867317b53e7e7cf8fef15c94a16733928502ce2a5c92692ad26254a169428db49ee731042168b830bea2cf42748e4d0022376452d8d2f0e723f6469986c107de36b45358db10be22d2c7be8eb717f6386485a8ac9159a4a6c6e28a971892299c7b98c41085a2e0c2fa8b3d09d239340ea8d370022376452d8d2f0e723f6436083ef1b5a29ac6d885f116963df475b8bfb1c3242d46e290af1a7636d4631930b195244c46268e309ee7399c63d8c71251e44c46e9800d21fa3ffc8148f9f1f0201b48498ff71ee62fb46da52b1a4863a9c67c89111ba600349584ca19b8e32842ad8a9718823ffc3a58e9c9943490c27e82110efa3a9c6508d711eb633e46da8a5b0022075460f8c331a6e374c5fa8c9302ea04f410b8e671d5240cc6378c9f24ba40c490b8433216e4acc4cb9034a42f41e4855814d15c9313687e8dd2a6272a5c9269312a51f42d457e928f195236d2716c1811c5a32e462652e1a5da2d2c95c8f7d1d6e2fec85a86c107de36b45358db10be2386496c8e091caa290c5a48b472556442460a8d9925364b8473392171b6a2dfc3108c7b085a2a9c6e7924309fa24e465e9263071e37c453c886919d23bc49768b4b25723df475b8bfb1b8a4b647048e5514861b041f78dad14d636c42f892ab216a38645a48b47221230546cc929b25c2399c90b8db516fe18845538dcf2486498c6f8886909fa24e43a08cbd18f62c0468a8afd152e31245338e37251e4a7437a909b26053bc66e382710ab63bc4623912d1e62336c67c92f124453bc62ad8271085a13f4310893916fe498c1c78a7919d22a5c9718fff1dd20fb466d8ef119f237ca947d28f1b5234445e58665004636466659044a5c72a5c6248a6725c5373e63d8a971892299c6208dcf25c71bd43af8a2521364b8c7fb52179efa3adc6e28a97154e0fbc6d68cdf25ee31bc6e792432602311c6228dd3253a485c75b8dc51b2224247da4d91a0f242ac0a68ae4a42f371c90b8d75042e36440a68ae49b2315f45818b0115fa3dfc7c092ad1b2240c481d8b9d1796436c66780711bc623dc08e8dbb202e412412b8f629aeb41e4855814d1ae94a764aa85071dd14c0663792f71efa3adc6e28a97154e36b47e68cdb0a0e32a47da8dc704e2299476f4fb589fa058c982886902f6370c7da8d2f22624c046e94dcf988217e47e652e196922d1c8848c15085a1b041f78dad14d636c42f88b4b1efa3adc5fd8e191b3242d45648acd1b8a3dfc54b8c49154e06045c092e116922d1c8848c150d820fbc6d68a6b1b6217c45a58f7d1d6e2fec70c90b5159e2b2c54b8c4125ce36d46e78b49168e442460a8621170206042168a67154e140c950929d071e377466d8b531b2e3e1c7e6926f136633a437a8e1d1a063f440888edc9b9f371c2ad8fff0e963a72970d24309fa390c2de8cb917ea36d40058a5725ee40446199309206238fc6e382710ab63b7c5328c5b188e315c6228ea91e66374c5968cf902ea04f412a9033157a4acc9708dcf206929962ad8a971f8e16bc5324e3f97ea295c6198cb90b7a13f454b81631c7e39247548dd319f2311c0068f4ca5cf31045a58f7d1d6e2fec6e28a97154e1b041f78dad25ee31d49858fcd19b624f465492e718ea31045a58f7d1d6e2fec36083ef1b5a29ac6d885f125f238c2973cdc70ab64b9a718c91f19d62e040c0842d216a362c5818b0115fa2d2c7188cbb195e494c6b34ca9a0f242ac0a68ae4a56331147a6cf4d1cb54a3e958928e994308446508ca9217144de3898f0ea15f060409a90aea0f34ac46df8d829ae3084491f528f95aa4a3a532ca65069222346b89078a623030c77d52b994d637ec9208d511b1537866e18de09ef731047cd5307952e4c1a976d2ed259f4b3c9538eb71efa3b446ae8ec91ef64422911ca972445402e5c2900aa5db1b041f78dad14d636c42f88a6725da4ae494d92ab1bf64c4489b92dd163e2cf49398d211c324b5491f8db5210a44dc53392b90d820fbc6d68a6b1b6217c4955931125ba2c7c3be92ed253637ec9398d211c32202c59e8b8325aa3d6c0ea8d370022376461987391a7234cc91f8db51b32362c5ec8bd317362e5c5ca8f7d116e13a46fa8f2b187e47b470e8c391cce31bc83392d3256e46a457988eb020e47f2833c9ff20ce435c84150859b8e2a5c8b58c57029a2b9296ac6c107de36b45358db10be24ae49558a6725ba2c7c98892ed253644dc9398d211c32202c5c18b3d0efa0a3c73392d51b6a32f43108d47071e34fc6ee8d971fb600447268d211b164aac9888a971892420c842880b1706338c0fa89b31ace1b6c93a508598f6336c690880b1706362c4ff906718ce359c36d927508322af45798fa6a5ab05346378ae4a1af3f6c6cb8ce303ea359c36d835b248a36144d952738d820fbc6d690d517f54b7653592b9253637ec36083ef1b5a36c42f892ed0eda4b7497686c107de36b45358db10be24ae494d8dfb226e49cc86b92ab26224b5449c8b99172a32f487e9084a5bb371c96e90829e57048c135852b1ed54b5636083ef1b5a43545fd50d7a5564c440a6876d0d820fbc6d690d707de36b486a50d797f6))) (q (q (ReplayFast.packedGroup 6 0x430e73c8c250be238646cc90bb152a2aa487390e30eda3ad486e90c303022e0461285f11c32366486e90bb152a2aa487390e3029a1db458d8ebb184243647be8eb7216a4bac6da8cb71f06447c0058ee91ca63d2a55bd2d918422adc5a58bfb1d6e3df46fd8d511b1649027facc6f15c93b4e5fa81811702002c80882550f12334430c8d031c3a04447694e7987de36b486a50c3a19217e40c48ee89e97255487a4dcf98d2373a55bd2b91b32203455b92d916422c6c60a8eb5184a308459291bb22161db40a688b7214a2a549678f4b24da37ec7be90c31d6e2fec6908a95239a2e54741818917022e5c75a8d99101a1b041f78edf1dd22a0c4808e791c3a43ac43a8af31fea2e0465c8d8b184a17c45b492fb1eae17646f8928d1b6a31a48354ff5a272281c83e85831b6a34247fa50c39cce445c0c48ee89e974b6455b92b91b3220349678b2116363054592910b214a46ec75a91a5152a1db47a590371aa54b3e75a92cf206e354a967ca9b153a1d8295cd2d9184a17c470c51bba5b23a0c8748c2115aa37fc8dd8bfb1d6e3df46fd926c9b9f225c8354f4b8b02081c7a54ab7a5b230942f88b21163630545928ab71c323664406910b214a3df475b8c250be22fec70c8d99101a3a0c5a58a971d6a06246e790e915aa37fc5e98bd71c721db45554dcfa06e354a55bd2d9184237ec9364f3b891e3cea971cc7b18822a5c6248a6725c62adc6e752d98d820fbc6d692d925722f5c9678dc525362fec55190c3216a290c5de8a6b1b6237ec2f88f7d255638646cc92a3210641e458f84a3167a016c5c192e925be1b041f78dad25722f5c9678bfb2186290c5de8c4114d64a6c6fd8a971d4e1b041f78dad25722f5c9678bfb2186290c5de92e914d636c42f892ab154641e458f8b3d1c3242d46cc92a32106128c94d8dfb1efa37145ea92d90bea13a47b08ca10e72296c0088d931b6a3f646978dd91cce31bc9708dd3226232a40b393129d4f371c2ad9029142e3a7296fd0dd09fa1df496f8ea724f63d6c6da8cf91cce1ce46cb8fe1099227645f38e1d136633746379125242e3fbc2d18691216d4ba636083ef1b5a4ae45eb92cf17f6430c5218bbd14d636c494d90830be24aac5519079163e04d47338e191b32084486e84d319b642d45c18b3d2546128c6fd8dc517aa4b649748dc70bea13a4726873914b600446ec931325da36d2989cc71262632a2974cc41152e45f49748f810c52449a7b0cb3d09d23d8283cd2b921062f5c9678bfb0d820fbc6d690c314862ef45358db10be2386485a805b15464aac6cc92a3085a4a6c6fd8a9f1b8a4b6483c92af20f24ae48418bd7259e2fec36083ef1b5a430c5218bbd14d636c42f88e19216a016c55192ab1b324a8c216929b1bf63df454b8ac9153e2b345c08f7f1b6a4bdc97390dd09fa4b6c7258e3f00162f9c6e3901104e226cc76f8b2d14ca311c71652af9cce373c86e84fd255e31ec7be8a97189236b497b9301253a29fc9588c6f1f6a35d2958cdc704e24ac2957cdb50c422dfc931838f1b2e3f845f389b2a0f34ae48418bd7259e2fec36083ef1b5a430c5218bbd14d636c42f88e191b322a5c6e28a9f25364b6466d907925722f5c9678bfb0d820fbc6d690c314862ef45358db10be238646cc90b5255e437497393071b6941e67338dcf21ba242483c52e7a5722f5c9678bfb0d820fbc6d690c314862ef45358db10be238648418aa325563664951929b1bf64b649734f7fa1064ae45eb92cf17f62a8c36083ef1b5a430c5218bbd14d636c42f892ab1c323664951929b1bf63df454b8bd51b8a3dfc818886d201632dc5c28dc71cc209c4005873114ae37c46198d611a0235f481a90dd09fa24e47548d0f192633e497f50358ab62a5c620917d1f8e40d41a4841b1de541e65648acb03123ba43b68ff92156028483c88011dd54c1e8418b5719b61b041f78dad25722f5c9678bfb2186290c5de8a6b1b6217c470c8d9915464aac951929b1bf62a5c5648acb1b8a2f5496c92af196e20b45c290dd18824c1c6e38e630016062482e92a71dd14ac65518af318220cec1f0909b1fed32865c3880b0c424bd47ad5083a59e1b041f78dad25722f5c5fd90c314862ef45358db10be22a7c84152e1a5e6052c97552db97024b6a953cd090eda3fe485580a11dd641e26c1c1070b05449e66d84d3224e26d46c14d93826a2e0402d842d0e7207546cb8d371d0a2f8c5f08d931fc12fa68c28caf17d14b3e9678eb71efa29ac6fd90eca5db188498652b9a5724bb47be8eb7254e430c52152eda5da2d1c5a492b91d9244247048e55148630bc6008dfb24d5363e6878d8f1e594ae697686c107de36b45358db10be24ae47be8eb72556299c9708b1f167a2e0c5a48b47221230542168b4b17f638646cc90b51b8a3dfc94d8e091caa290c54b92d919424bb436083ef1b5a29ac6d885f125723df475b92ab14ce4b8458f8b3d17062d245a39109182a10b45a58bfb1c3236645648acd1c1239545218a9725624bb436083ef1b5a29ac6d885f125723df475b92ab14ce4b8458f8b49168e442460a842d170617d459e84e91c9a00446ec873914b62d2c5fd8b011a2a386485a929b1b8a4b647b98b49168e442460a842d170617d459e84e91c9a00446ec87391fb6365c52d8b011a2a17c470c90b519b6134c5a98b57026a) (ReplayFast.packedGroup 6 0x442447b8d9f19ce26846c48baf17062b4c92a90e91b3238648a085f1235236c46648c351b5a328c6238c93229a3cfc8d28d9d09524b0c63a92bb1b65450688290b6a1d33654705911ca16f43845eb8bd31c722b546ff510595de3204882525597ae2f4c680862f235232045779094a19343841c888b71b2a382c7638f7d17b22f5c5e98b99172a367c69888f702460bd440d8dc320362cbc56a8d010e2637fc8d488e517ba38746d9870b01862fe25eec697216b1bac46c50e38e2637aa873cd951c162e645ca8b4f169a322c47b82c11b3d34c65cc8b951a62367a8e6ccbb0dce3afa539cc250be23ad46338c711ace3f146c58f769a97331c3a991650e7e3c3a8a7cb81229d400e8018df71bb6367a58fcecb163d43666918ecf1b1640fa8c1d183230136fe6f28dbd0c0143861f1860115a2371487092d91b7e2e7c6c44dbf9b8a438496c8dbf1c653a0e860910a9cab290c860c80d1b3243047048e549b8b371475b8f7d1d062b5c86c8d4aa3d347a496c504b94de29a45138a73209533667058bad1b79382e5948e0b25b148f67688d5d254942ee823908ea53741142b14ab798f23da2894d04701812b4e56991289e3b29d485fd0bf21593b3e7118d511c32399c6cc8ecf1b613c8e791892d1e393de67bc8ad71bf54b6636083ef25b22adc94d8dad1d6a42ec91e8cd9239a30942f88e191552439c871814d216a2da459e8bdd21922e0c34a8e7d24aa36d275dcc931f792f765b38bad16d22dac5ee50bb9d6a30942f88e19239a42ec8648aa921ce438c4cb814d16363aec61090d91efa3adc85a8bad16d22dac6d68b3d216e30942f88e19216a2aa45b38bad16d22dac5c1869521d236d436f9141238d42de6e392551b6a2e1c85b90f50d2a361c39c8a5b1b2e4afc8dd8fc0a16f10cc4da90b69a6734cc61b5141a2821ce46cb91bb1fc542ee5b38bad16d22dac5ee51cd9b5a4352874caa921ce438c0a692eaa377016c12a4da38992491a8a0cbcd19862cf48a091c6a5374b64610929b16962fec75b8f7d1bf635446c59240a5374b64612929b1b46399c6108dfb1efa3adc5fd91bb132e053474190e9239a2b546ff8bd717a62e645ca90bb257236644068ab71d6a2da436083ef24b22adc59e92d9184a4a6c6d18e67184237ec7be8eb717f646ec74190e9239a2b546ff8bd717a62e645ca90bb257236644068eb516d21b041f78ceb066613a488084e906662cf44ff90e915aa37fc5eb8bd31b32203497e918f21d639c42ec8e81170649da880d101170e32f473d8e6f1a561d0466d863d1a5e43ac71e84d72346168c0538e1ca4b344e492c9101170e39ec42c87411a7e34bc008927f21d610cc8d091152346354c26b86b5206e374c6888c931a2a19bc784922b19f249c48d4525998de2b928c7ceb5234244548c74e71972e2e5473852fda1d22b546ff8cdb0c7a463c8d090ea9b4742ec65c8ab717120a3c5c592d918424a6c6fd8f7d23762d9c5b48b6b167a368c55b8b3d171242ec1478b8b25b2308494d8dfb1efa3adc5fd91bb116e3a0c8e68b97172a2d9c5b48b6b06664a2427492772202350c52d8d331a123eec2728ac525fa43ac01c92589b47368c89c8b89051e22dc0a68eb717f634846c58c250be22da45b58af30f3600e49418ae5092234246348d03187235a400590110f11368e8808e7b10b239bc3a0893f1f7544561679114a1bf2bdc86f525598de2b9294dd2d925363adc7be926ca4f314cc93c8e65179e4952635ce651906344493c845724354226643921aa17742ec5a58bfb1d6e3df496c8c211bf635446c592409b0f2cf426983231ebd39e621989b51d622a1c77b51c789d22cf493b8b551c9942ee95c8d99101a4b6475a91a5156e42ec95c8d99101a4b647418c210d820fbc8dd91c71bf63df475b91cd17f639e459e89ff046243a456a8dff17322e546cc880d1d6a30946c38ceb2482362c6cc880d170e30942f88b6d16d22c6c65b928b25121d041c78cdb034634bc875908918d6368c7588f0706fe31049674d879cce4b046388bd717a63f9a73cd13917ae2f4c75a8c251cf2478496790e915aa37fc5eb8bd30722037c1188b871d6a32dc6c38cdb258643ac19192c51d7e342437391a90f36281c63c841b1dee3d0c5438c611e89361e65b91e1259e43a456a8dff17ae2f4c5c38eb51b0e43ac0d18323258a3afc68486e71e8e46a273cce67258231c48748ad51bfe27fc7f351c7a48235446c54fe7984e3f9c8384da399f2040c6d152c191ae4b026c3c231136a45cc81b8d5297bb1a545c18b3d171606045ee8255127e365c6c352138f3637549094bdd8d2a060409a8b8917162d2c7af873914b607546cb8fbb1a6e18147428be117ba3f02880d2b925b230846da91011a42471c6fd526d984237ec93650bba572366440692d921763df475b8bfb1a4246ec6da8eb5234a31d40a68ae4a1774b646108dfb24d92ade96c86c107de2adc85d8e79218642d461285f11c322dac5b48bad16363aec61090d91552439c87490e3029a11cc75a8acb159e3df43ea8ed321923a8c54a876d253a43ac7fa8db5197a242445b8b031bfe2db45b38dad15e606246088edf1dd2339c8fb84731efa36b487e8e9d1ba6371c2be891f224547de68589011c3a21d48fb8dc71312281c5d48dd30b062de41ee8c93042e041c67a8cc92199)) (q (ReplayFast.packedGroup 6 0x2d6466d92d3167a4a1c91f8ca11cce444c8be8c04a1cf43845a790c51b3243a48258b4d1ab630545da8cf91b2a4b6456a8dff0c0234845eb8bd3167a1b5c8d490e721c22f5c5e98ad51bfe1b5c69991a8a1cf40bc5c180391b6a092c65f8c1919b62d665e98bd7216e265c6ca8e0b16962d6489a4d3397060c8c59e8b4f218a3664874904b169a356c60a8bb516961364187897b1a66336c0d190e7197e4a62875c1a31d7d43168708d9525b22b5456b8e190be236c45da8cf91bfe42dc45b80df0c022f5c5e98b3d218a43ac6e58ad11b122f2c8948cef180a468c8d491a115ae38642f88cef0f3630128d0d1a121c2365456a8dff0c022f5c5e98b4d1a122acc8eb902f22922e2c5c481a31a66358c8e651a191b22ba44c48ee6a34742dc1c88bd717a6480c6888d15231f189c95fc30717f133be870912925b236543008ad11b122f2c8628ad515ae38642f88db11b5a2ed467c8dff216e0e445eb8bd30cca438c0608cef23524afc8178513231e36ca677c4dd198e411a894d0e125b236543008ad11b122f2c8628ad51c3217c46ff8ad717ae2f4c68086d7140e46a46028cc70cca44a2644cc8915de22b45cdc125212943168708d9525b22b5456b8e190be236c46ff90b7116e18045eb8bd30dfe0c8c2748beb205e30145598e3d940e2f72875d0e11b2a4b6456a8ad71c3217c46d88dad176a33e46ff90b7072218045eb8bd321d6438456a8dff17ae2f4c71e90e11b2a4b6456a8bd317ae37fc55990c515ae38642f88db11b5a2ed467c90b701be382c5a78b4d0b8e25146028db30a5e2e6c8048a27140e05642ad8ee6973742dc45b80df1b2a18045cd8b97018209bc8718bcb1b1206cc09288d91dce340c674823f19de2faa71ed2bf235143ae817875307ce09648d48c051b66274c8c7c0c317f2328e3868ca2a57f438456a92bf1bfd43168708b3d1b2a4b6456a8ad71c3217c46d88dad176a33e46ff90b7116e265c06f8e0b0c022f5c5e98b9b172e2d3c5a68ce700e205546c48c0515de441409291a9212a1d4c09e8945190a40bc6d98d11156614bc68a88d91dce03d4681805519d23c245f590c519de4024137525989ae372a714c39b188a135c6448e28a25344a48714d33972e2e546998b2aa5fb372c6e35101980a399a95cccbd209d47c6622800d23e146ee85b8bd717a6257c905919ea3e3320c47091f0976b2ed46ca92d90c0246ec59e8ad11b124ae48808dcb25fa2ed48808dcb216e43f451352fda1c22f2c6ca92d915aa37fc85b88b715ae382c5eb8bd317362e545a78b4d1f6e305480487652212030487a90e91056437c6cc86651a22386468a85f1068e3014503879b11b130de01c87f4a203440487091bb1b2a4b6456a8dff0c0234846c58bd717a6342455991d7205e3b3c5c48c36a2033b1c8dd92d91b2a18045688d89176a4ae45a78ad71b6217c470c8d9921d2412c5a68d5b182a44046e3879b23762bcc5a78ad71b6217c470c8d9921d2412c5a68d5b182a3b1c690880b25fa00e450392591b694bf685b88b70b0544062fa8e12a4b3353c6e352b9a1c22cf46ca92d915aa37fc85b88b70c023b1c7be8bd717a633c419184e90dfe40bc55992b91b8e281c5ee88d91bde0d1c86f919ea57343845e98bd715aa37fc55990b7116e2b5c6908dcb17d62f7401c8a07180a17c470c8db5197e2d3c6cc90e920962d346ad8c1504962e1c5e98bd7156642dc4cb90df09ae344468a8c190fda336c7754fe38dbe413a87ad0e11b2a2b546ff860117ae2f4c5cb8b951a122acc87a4b7196e218128ebcbd717a6475a61bcb97172a068c8e68d4d1e6d46ee8708bd717a62b546ff91a9216e22dc36b8af323762bcc36b90b7116e189c1a387f4a3773454688870d18fe3ebc0ef8582a57f42dc45b8bd717a6187c9058e11233d43d67b8902e994734448b7c6271a2943165778a271b2a2b5c7058cdb218a45bc6ca90b715ae382c5a580fb181637346cc8e190be24784602516fa226366470c91490be23014943916ea18b059c8624b2b9ebe2cac60b4bb79d8a2edc7875141972e2e541918f2ca4ab42dc0a68d951c1634846cc8db5222631d4836516f9c1242dc45b8d951c1614bc8b78d9d1c6747848894bb595a22ed2706c1b31c4d2ed66ca92d90c0236245da8b99172a01c45e58e0d21c52ed687092d91b2a18045da902f1b12333c56a8dff216e22dc5eb8bd317322e5467880711b3e23dc55991651a022bcc2c1513da27a3442862d0c116960b3c8624bb586464b646ca86011b122ed40388e3295a72e0c12586211add38ce6678e331b2a382c5cc8b97172a2d3c5a68d9f11ee34bc7408c8b20921d945bb8b7b1e5a38544058e4d19b618f412590e6976b4b646ca86011b122e645ca8bb1176a367c47b900d21c72e6c5ca8b3d1055439e8708d9515aa37fc85b814d15ae382c6c690e721c6399c8a48c051b323c1488950e3a16e27fc5eb8bd318de3f9a873ce09216e27fc6ca8e0b1a422f5c5e98db51b3a45248898c711fcd38ce96c8d950c022f5c5e98b99172e2e5471990e701b62b446c489a11b3e23dc08e8d2f1b86407c3b28b2f1c2a438c7b84e3389d2382486092d91b2a18048178e33216e08c456b8e0b17b22f5c5e98b99172a2d3c5a68b4b15a617d496c8d950c0240bc86489a115a23622569cfb7182a322c7c287410ac6) (ReplayFast.packedGroup 6 0x1db46ca8e0b172e2e545a58c41188a444c6058dcb02c637344d08d311e762ccc6c74bff9c122d3c5da8d9d21d2412c5a68d5b1d92431458f8a93216e3e6c6738e09169e2ed46ce90e920962d346ad8ec915ae34846da8e190be236c492a90b717322e543b28d2f1b3e43f46e551f1a16e27fc5eb8bd3172e2e5470a91f095db38246ca8b4f176a3674874904b169a356c76490c5163e42dc3b68e0b1696302c6af8dcca3230f2c6998681227947c6796914919b639125dad0e115aa37fc5eb8bd3176a495485b814d23e2464485b8aed17fe342445b8aeb05a230da8c8c03920f947c68609255216e05345a78b4d1d9244248f890c1169a2d3c764910921d2366470c85f11b2a382c5138fb70eca431487392d9216e05343b68ad70c022e5c5ca8b4b232243845a68b4f1b2a382c5138fb70eca431487392d915aa37fc85b88b70c022f5c5e9803915e606242c190f51566247c8175191980a16bc8c8906d205e31bc8a486e720fd47c697591a4976b2ed48d44e7384ca4172576ca9715da42dc62b8f9a95db42dc0a68ae49c0b33045cc8b951926381461a4bff80722ffc6608aed1ce6431458f8a93169e29a45a68d5b182a365496c90b7029a1db456b86011a42362c6c68ec717322e548f8907d18ae31a46378cdd1f36339c8dd8fe719822b5c7638f7d1a42362c0b191371b2a382c5ec8b99172a2eda89bcdcb1ba636c476783ef0be2359c36d9137000e3f946d08f311936099460e5137955244dc89f4fe7980a371c2f88e671b96359c6cf8c930db612d46d08f3319b625d47748703205d4aee5cc8b95188e311479c8dca9c6742dc6ca86011992331c6e58d89188a07447cd4bff95da2ffc85b814d25d52ffe73990c5163e2a4c85b8d9515ae382c5ec8b99172a444c6cc8e190be236c4602803923e2318c62b8f9b19ce46ec6e58bb79992367c08e901d1e1e2edc3898baea5374a6c7874e73a18a2c7c54990b70b5e47c462b916a95db2b5c8748d991c3217c457690c115ae43a46cc8e190be236c46d683ef216e053473991a5198200e497e8bff19822aa471981631c2644fa5ffceab18d241b2576cc050b5e42dc45b814d249741f45758e749b1f363c4ba9148a5fb43846ca92d915aa37fc85b88b70c022f5c5e98cf125fa331c3898f0f0ac624b492552fd9b122bbc2c18ab3123e40ba739cc75216e0534572507f92ea3cda8cdd0b7116e1c0c8cd4e33969e2d346ca8e0b1f6e158c7c28bd91c662ebc89bccc7226d38ce408862f1ced49568708ad51bfe2f5c5e99255235238cc83f90c118ae431496c90b70eda365456b8601169631d47398d991c3217c46d892fd234a0c3c09e86bb205e372c6028aed2322439a97ecad71b62431485b8b4f169a412c6ad8b1f1d922a4c7cd91bb1b96171c2ad8c049ce7431485b8d951c163b1c5a78b4d21d239cc889904b1ab62c7c09e8ec9152643f48b592fca0ff43847048bd717a62b546ff9255235234846da8d9d1c3217c45a790e920962d346ad8ec91b2a2b5c6d890b71c1641fc8898bff169e43a48258b4d1ab63b248bf90b697ff372c2e391e1180941fe5a790e920962d346ad8ec915ae36c485b813d21fa372a576d0fd216d46ee87e90b6a3e342dc0a6906c9c6738cc70490b7029a2b946ce50e79d062d3c5a68a2716b342947644e33a1c22d3c874904b169a356c7648bd717a6365456a8dff24aa46a485b8ad71c16348471990b7029a2b92719cdb51c3217c46d890fd1b96171c09e8e33180949567048b4f169a495470490c525b242dc15a8d9515ae382c3008b591c3217c46d890e718ae31dc63c8d9d222643a458f8a9324c240bc8f88dcb122245ac60250e7a1c238246ca8ad719f22d6470c85f11b6236b486292d915aa37fc85b82311c16180487390e11b2a33e45ac8e190be24b6456a8dff216e0e440a6860103fe44f48dd902f15da42dc54b8ad71b623184641916b1b960f9c6024aed9df62bb483f50e79b3a43a458f90e717fe40bc6308c832376372c89e83cb180a244430591131b6624f495d4bffa1c2365467c92d915aa37fc85b83910c02439c81791bb15c14956764910921d22ed46ce4d3397ae2f4c4af8a39233d2ed663b90b7029a2b92930ca9315ae36c485b8833042e30149308dcaa1cf2b5c6d890b721ce42dc6ca8e0b23c243f488982171b95439e60283e722fe372a89ed0b707222f5c5e9913c96b342dc0a68d211b6a31dc572513d95c22fe463f913c9d77333c75d4e73969e43a48258b4d1ab63b2467c90b7046236547058b4b0d76444c6208c751ce644d2862d0e11a4243145ac8db521ce2ed467c8ad51bfe42dc1c8814d17ae2f4c69990e11b2a4b648738ad51bfe42dc45b860117ae2f4c92a902f15662ffc8708bd317ae365496c8ad51bfe180492a902f156642dc45b834722ad2ffe68a8d1115e2187c2c14d33a352463c7498d1515da34443868bf8a4ab2d6487390c5176a0c3c92a4b59a1c24b646ca860116b240bc5a790c51b3243a48258b4d1ab630541258b871d922b546ff90b713fe2b5c7058d8d17b22f5c5e98b97172a2cf4191880b1a6618849868e4d002207547408d3f203e17646a390b317fe37ac7b78c632226336c7f391e122012d668708b4f218a3664874904b169a356c60a824b1d922ed467c8d9515aa37fc85b8ad71c1636345ec8b4b152e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c79685f11c323664874904b169a356c60a90c5163e365496c8e0b0c023dec66d8d212592444c81789391c66002c6f8862120a53dee6aa8b4f1e5a17c470c8d9921d2412c5a68d5b1d92431458f8cf1152642dc3b68ee89aab43845da8b85218a3cb42f88e191b3243a458f8b4f20962d346ad8ec9152630546ca92d915aa37fc85b82310eda382c3008bd717a62d2c6aa911318823dec6908ce714a20e6c7708d8918162f2c9488dcd23522ac455b4d55976a2d3c79685f11c323664874904b169a356c60a8939170a431458f8d9525b218046aa8f2d0be238646cc90e9218a062458f4d559aaa336c964902f1c66002c69b8df112364ae49108d011a124982719d0e1176a2e1456a8dff17ae2f4c8e68fe92352342436b92609aab2d3c79685f11c323664874904b169a356c76490c5163e2a4c85b876d1dd13a0e4ba91cca1cf19948224f2da1c243048628f2d21ce2a5c5a78e83169a29a46aa8c15163e365456b8db1176a325c96c8ad51bfe42dc3008bd717a643f46e58e332352311c87090c117ae2f4c6ca92d915aa37fc71991a915ae36c485b90c51e5a439c87e8dcb163e36b4118860116962e641f389110c1640bc8d28db3258631049144b99a1822ed45a78e83169a431479690e714d2355460a8ad71b6242dc87e8dcb152e2c7c5cc8b952322365496c8ad71b6242dc8628f2d21ce43f46e58bb50c022e645ca8ce70736367c6c488f70046333c8b251919f3631048d28cbd23222ed46ca8e0b17b22dfc731519191ee0b046cf4c47980a156c8f0916b234a31846238c4f18ae32f449c9191247636246679263257546468708d9515aa37fc3008217232240ba5bbcccf22c938ce8608d9515ae36c485b90c51e5a439c87e8dcb152e2d3c7418b4d14d2355460a8b1f176a4b64705860117b22e645ca8cbf1c662ddc8608cbf152e325c85b8b99172a2d348f0916b234a311c6278939027a498c79c4b77980a171c4738b7711ce171c2818cbf17322e546498e05186a2cc482888f696ef46946208f9b19ce0e6c6cf8d8911ee398c5bb9048a0a337c4828526391ee12d46f88da11e622cc436d9263213a2dd47f65291997e331c9484f2d9e5a43846ca92d915aa18048178bd317ae37fc559919b216e22dc56f91569e5b2ed45a68d951c162d3c796900915ae42dc3b69109144e3d2460285031a7e2cbc92a8d99172e2e545768e451c1e3dc27a4ca9306b23ba2722d0e1176a2dfc56a8dff216e27fc5eb8bd32542136472291489e5b438456b8f2d180a08a44778ad5165e2ed48628dff17ae2f4c5cb8b951696062448f8f71244220cc26c8f49235232dc36b90e115aa37fc5eb8bd3172e2e549308ca32352136497e8f709e5b442485b876d06b22a547744ca397ae2f4c6514b2f9a1242dc45b818915e6498456f80fca213430487092551b322ed46ca8ad51bfe382c5eb8bd3169e2d345a58cdb2212336c5768ad71b6242dc5cc8b97172a2cbc60290fd1b960f9c1608dc91e5944265138ec91f6e4424398911722922e148e68fe92352342436b818924c342dc45b8af30b05383e5a68d951c162d3c2ec8c8b1b861d945da8bd91c8e383c7df4b2f952642dc3b68d5f189229a453390b715522bcc8b58c5b1f46428c7d34aed95262b5c6d890b7116e037c3b68cf1123e21d46028beb140e3b7c579855b09221acc77252c99b2a382c5a592c8a4ab495496c8d951c1618045a58aed169e43a48258b4d1ab63b246ca8ad7216e1db47058b4b165e247c6028d5f1b9a302a597cb4f21d2412c5a68d5b1d9236547058b4b1a42444c66d90b70eda2b5c5978b4f20962d346ad8ec9182a2ed45ec92611ce217646f08764965f30146af8dcd181549560c48b4f21d2412c5a68d5b1d922a4c85b876d1dd12bb6964902e9a4336547058b4b0b0244d25dace09218a2ed46ce90e9163e34846788b4f21d2412c5a68d5b1d922a4c85b876d1b2a382c5a58aab1b9a302a8f8cd4d239934867048d95169e2ed46ce90e920962d346ad8ec9218a2c7c6908db51c3217c485b876d15ae382c5a591f11c122b5c6908bb51b6a38642f88db11b5a0fbc5a78d9d21d2412c5a68d5b1d92431458f8a93216e2aa489f8aed19ce26847cd8c451b952bb670490e117ae2f4c96c8ad51bfe2bb48d48ad71a422ed46da8e190be236c46d683ef155249546ce90c521d22c7c89f8713169e412c5a68d5b1d922a4c7198c15165e43bc06651f1980a357c6e68c0a95db38245da8d9d21d22b5c6908db51c3217c48628b1f15da30145a790e920962d346ad8ec9216e1db46ca8e0b1696357c6e68c0a9a672bc49004aed9c12438457692d91b2a18045da90c51b3a43a458f8ad51bfe247c8178d330dae466a576ce0925b236543008ad11b122b5c6908bb51b6a38642f88aed180a47c48178bff169e3674874904b169a356c76490c5163e2a4c60a8db124aa42dc1188e0b1f36339c8648b4f21d2412c5a68d5b1d9243f485b50c99b9643240b1911318f224f49174bff9c122d3c5da8d9d21d2412c5a68d5b1d9230546ca8ad71a4236d470c85f11b62495485b8e0b188231148898dcb02c6268486451f1a1c238246ca8ad71a422ed46da8e190be22bb460292d90c022b446c48d071b6243146ce90e9163e495456a8dff23e22ffc62b8b4f21d2412c5a68d5b1d922a4c60a90b713fe) (ReplayFast.packedGroup 6 0x47542c152258b5e48948d653119d6e30c41f78cf9061e085c1a18da51ba640cc63b8c83262148967108d99167a344c0a691cb19b62c9c5919213229230e49128fb90e613a7e74a83331d0e2b546ff8e9f237a36648d64e0b9c1637946df915b2466380a88ace0b1b7d43068609114a587430496152ef9c164bba7ccce0b1f31442e860910a9cab395492152079c16481a8b6ce5522d946d670491b4a1c32f2c89f51719c1645c28d2d0c123492fbe70586c117de45648174bf39c162fca855d0ab21c1302672a8c0896a3382c5a84f899c163e227efce0b1fbd40de86090369b3b38246ce4f8b9c163e2a5edce0b17b53e567058f949f2f382c7cb4fc19c163f027c6ce0b1f1930be72a8c2e9f73382c7dc501f9c16379281ece55207937fe6ff90e097f7382c5fd4c319c1630c274fc5af029a41f445b8aeb1ce936a66068b29215937166068b29215945ae54b916aa42731bc83650b7a16e3a541998d951c1630345948d13116e342461883ef1b5a4a0c6e382050be238646cc90ac962b2bcc58a50b7a1c242dc74a833315aa38846ff8d9523563a1c63785af20da053490950b79d2a0ccc85b8db6a273342489c8af915e2371445b92829b8b43846e285af15aa37fc6848ba10a66381c20e86831b52399429792311d3e160a89cd0e115aa37fc68491391612407c8708ad51bfe34243048e39116e4a0a80fd283116e021c2998eb92462399289cd0e11c1637fc5d58e35123a48c486586830c12060a91ccc7724712bee8d78afaa16f38245d58d9d15aa42dc6de91af15f542de7108e871c1243846cc8ad51bfe46f445b8d9d1a124a0a74ace95029a365457290c1181a31d48d24e95a1c22b546ff91bd1b3246b25e9d0e115aa37fc8de814d235631bc5e94afb9d2a2bea8f8caf30fe92bee3928e03029a48e46d28afb15fe432a5e9cd95007241b25ebcc0d165242b2554cc0d165242b2954cc0d1652472c0b39149255136567048d9d23592d2e8d592c1a182472c9608c0c9c17382470591cb19b62d2c8d68d951c4247245c78b8d15522f5c5e991f119e242dc680879b0c3e00e489c8df91b3a1b7c76d8b87231603346e18cbf196e407c2ec8deb244142de70490c11696382c60690b7234a47248d68ed91b3a2e1c8f88cf12396336c6ca8e2115521e6c30f91391bf22cf48fd50b7a1c238248608b4b1c1647248d68ed91b3a2e1c8f88cf11b2a388436083ef15aa37fc8e58cdb181a42dc1c88ec71efa2aa45eb8bd3172e2e549618df91ce246ac65b879b22721b7c8c588e72352328c7618e689ce3430470591cb181a2d2c9604ed9a182382c60690b7029a3b648f88cf11b2a382c8e58cdb1c422d2c8e48aa90f36187c89c8df9066639c47008c1a9db33b648d250ff94b243fa8f8d0e11c1237147058ba11b2a47c46d491ad1e5a36746cc8ad51bfe388485b88b715522bcc01c91990b0547c68708e091696382c8d68f2d1b3a2b546ff91cb19b6472485b88b717ae2f4c5cb8b9523e2382470591ad1e5a367463790b7029a2b928f8d1ab17122bcc01c83230b0634246518f6f23e246a2796d0e11b2a382c56a8dff1696472485b88b71e5a2bcc8eb90c11c163cb45a591c9170e325c8e58cdb181a4b0c88a91a5235639ec65e885917162cf43a08df11cfa39bc005893f1b723a328ebcdf90646475c5a58e0b23922e1c8e58cdb174e2e8465b9289001634dc6f89017123641349459250a51343848608cb71696382c8e48b87235a36646ca8ad51bfe472c66d8e21181a2aa45eb8bd321d647348c28d0923523aac6368b3d1cde4a2442c9139234a281c20d913ca3af46ac8eb80fd15be160a6dcc95d1f753cb679690e11c162b546ff8bd717a632fc65b91a92356328c6dc913321822d2c70591c91b2a30348e591151bf20c8c59e8b8719b638845c690b7116e2aa4740900d182e438c36f8ac50b06274c89c5133861637aa6dcd0c121c22d2c70591c91b2a30348e591151bf20c8c59e8b8715aa37fc66d8e21216e22dc55492210bb2475c5798e810b06305c50386df22713cb68708f2d1c1636546dc8df9169646b46cc82731d5644cc8708b4b1c16472459e8b871b2a388436083ef15aa37fc8e58cdb174e2e8485b83911d8e3df45eb8bd31a0211c460b80111d02401c2ec9141244233e44bd8d0923523b046368f4307ce320c6e95133a3922cf456a8af3170e37fc8e58cdb1c4242dc45b8aa922661b7c89c8a07240217642728e811c4a3d7c51a8e8d2356475c2c15201a1c2382c5038ad51bfe472c66d8b4b239242dc06f8bd717a645049108cf912f63bcc8d490b7116e2f5c5e98af314a21fdc7088d1524023442899cb4b1c1647245c391cb19b644ca6dcd0c11c163cb45a591c9170e472c66d8c0d163a2f5c5e98b9719fe4b0c88a91a5235632f442c8b3d04e6305c39c801103aa3f546dc8c331a7e34dc80f904f18723bbc36585e11e4e343a796cdc521c22d2c70591ad1b32365456a8dff1c4247245d090b7116e2aa419186ff09d236a48729139233238f2705cd951c163cb42f88e191b322d2c85b90c521d22c7c5a7904b169a356c7648d8d1aaa399c9688a930eda3ba479d8c5714a23e6a79dd0c51e5a17c470c8d9921d22c7c6c68d551cce2d2c6ca8e0b169e412c5a68d5b1d922a4c85b89ff0eda3cec89a4d559aaa33c45da8cb7170a)) (q (ReplayFast.packedGroup 6 0x3df475b8dc11bfe46f41c891cb19b62e3c5c88b8d138a3d7439c80111a7237647b58edb025e27641808d0122ee34548198dd723b92a468b58ea3170e2f4c64b91cb19b62e3c5d58b9119d62a444e28b3d1ebe1ce452d801103aa34e469e90051ed63db409789d906023f046618bcd1d122df47b382771cf92a468b58ceb1d462e1c5e98bab181a37146cc921f1c4236f456a8e3d152245dc6d28ed71a6a36aa8b5cea3170e2f4c6e28d9915aa303470c85f1040a3df475b8dff237a037c61883ef1b5a472c66d8b8f172245ac81e8cbd10b22cf45878c171b8e1ce40088d39186634fc78d8d0f2572324c1968b5f16b634046e990331ed6063470e823f131207e4773516b9b8a366470c85f1040a30c41f78dad167a2c3c6e3916b1a1237146cc8c0d162a487a8b5cdc51b32303490f8bab1d462e1c5e991cb19b645ac59e8b0f1d462e1c5e98c0d1b8a366490f91cb19b6002c7128e8123e23d7c8bb89c51c7945ae7f492a9240e45da5e9cc0d153a40dc6a94b0f9d462e1c8e58cdb161d36ae6e28d9915aa37fc8de839119f2303490f83cb17f2388470c85f1040a3df475b8bab1b7a370461883ef01860c1c8198d151ca2482c86f917704b2374a548cc3107de37146cc8ad5181a487c70c85f1040a3df470e8dad1b8e07e467c8eb71bfe46f43ea80df15222a3471e91770ea621846e99033131208fc6d58adf1dcd38f661883ef1b8a366456a8c0d243e388470c85f1040a3df470e8dad1b8e2eac6de8dc11bfe46f445b91d51c7936567518cbf170e1b7c47384e92315487e54e921f216d46e68668e1917f646e2751cea31c4236545e991e923022bcc0c4803922d622dc24891bf15d641f28b5cad51bfe46f46cc9230a37f2b546ff8c0d165205348de8d9922393a8e5e991c91d4646fc8b58bab1b7a2b546e08c131bca45da8dfd1bf1b3248c2940d1cb164e351458e92809bcb344c45b8de4982745ac68988b717a6304c6848eb323062bcc8bd4c139b2a304c56a916b1a260e445d58dbd18620fbc80b8e190be208147be8eb71b8633e426c83e70a2636946e9903318ee320c0618efa9b87370c6098bd323dd45ee0c48582a3df47248e58cdb1756247c8f7917b091217646d18f949b872b5480b8c1310662eac6de8dc122d6344c0a68bd32392370c419891f23e2389490991491972395a6e1cd1515f2370c68c50179b3248c26e1c91f2396336c5c78ba7171a2e845e684891e5e17643b28dc3202e483c7ac8f18a3e3472c66d8bab09ca3cd479784c909123e5a70dd1cb19b6386a609cc1318620fbc6d68dc7040a17c470c8d9924613ace56a8bab1b7a47cc7118eb323e23672940c93d25012a0e8e58b271a8a2c742839280a2d700e46ca4e1b970247d470d5281985e4292609cc0d1652304c6cc911c9827304c6ca8bd323d246041388a9519d6472456a9281243e2a846ff8c57237a16bc8b5876d029a41f41128a831dbd304e6098e19236e3884689814d181a29f49188d9d0b5e41b463a903c982730345948d99223948c66068b29223929f67108ad51c322eac6de8dc114fa2e049188e2294fb29f460991769d673034594911ca41b2b545d58e211b7a3704918d13b162929f67108d1301be05345d58dbd15aa2f4c8e48c3107de472c66d8db7086636742d792132292060465c8e8d0e6234bc53e92312419304e7108d13029a2eac6de8ad519d62ca460990411b3a16bc909914923e63aca609cd5318193ace7108d1307222eac6de8ad517a647248e58cdb163a060465c8e8d23ea002c52b84e5201e30cc759931118252bee1878c13a48e2d7c6874e1b89ca32e48e58cdb1756247c4198e1b182536de6068b29223939b681e8c0c9827368c7cb4dbf9312374a5e9cbd315aa2eac7108dbd1b8236fc191917723aa13a46098d13116e33c4579858297a72f4c6df8cf11b2a39b462c8c7718ea36dc689814d116e13a4609907d15e62bac2484db79b6e16bc2748e869b6f46ac6db8cf115f536de6db8ad51bfe2e248e58cdb181a2ca429990ab237a39946cc90411f8a13a4743913918721cc46978d5722e22bcc49f85fb1d3e135c907886500ae34449168d649b6f0c8c6fc4e6d9b7e39b46ca8ceb1b6e4a046cc4e6d89d23a1a5e9cdb71b7e36646ce91f118de13a4940ce8715aa37fc2d79281237936fe8d68dbf1b2a33945e98d98a16f40dc6a951f19c422b545d58dbd1b8244ec68988b7029a31bc01c8bf723e239445788aeb0fe947c668989ff227641a445b8d15162647c2547ca8f15163e9a6dfcd95170636fc85b91cb19b62e3c5d38b8d17422cf493b8e6d002237648038edb09ba3d626dfcc131b7e2b545798d13029a41f445b8de70f362bac2484dbf9c423a1c6df879b15f536fe56a8dff237a36648d64afb829a41f445b8af315d612426f3cd13029a41b463a8c0d165249ac5d58dbd18620fbc6d68e871b8e379c10285f11cce38645c48afb1b3241047e28dbf246645da85bcb83216d304e61883ef1b5a304c5038dc7040a17c470c80391b6942de85b8d949d3f10cc53e4e95981a2ca485650b7a16e3a541998c3107de36b474f92251b8e08142f88e191b3246b2919cc0d165249ac6898391029a2eac6de91cb19b6484c7338c390e624c448e58cdb164e2eac59192071f7136fe7108ad5175636f46e08d13116e00e46f2c61f15e6) (ReplayFast.packedGroup 6 0x48647108bd7150646ac9408e6d23922fd40058ed51c4a36dc8e591e923020d447518b8515e646d46ff8d99237a22dc5c78bab172212442c18d031a1246cc37590e50c323db475e85fb127e27649078f96a387281c8e18a0f1d0d2f5e90c8e211bfe2f4c75191cb19b630345c3861f17ae48647108dff18620fbc6d6918d22d6187c5798e951002160c6cc88b7237945ae8d5916b235a43546cc8bfb1d6e3df410285f11c312f5e5eb92c31b3246f455092a901be40f465b8d3b00163a048a886df1d0e281c72c516ba2d63a8a8c6cea310b232f45c38e211a02281c8c68e86a3873a8c65b92191c42472c66d8b271646340450392b91d0e37c48e1800b06161aec5fa92db1fd2450c7775219a43236648d650578f36160a90ccea3243232f482b8af316fe2eac6de8dc11a2622dc61883ef171e2c9c5918b9123d638642f882051efa44ec70c85f1040a3df48f5921920ae3a8c5bf8d1301be2eac6de8c3107de36b48e58cdb164e2c8c8f991f51fd2002c3988a571be23ee46198a8d1c36371c3cd91f119f2085c6df8ef2a277452489d91d9123e283c4198c1b2386117c41b8d011b422d4469c87f50b0638dc681889916b638f28f8c4e51d4632f48e58cdb1756491c8f884c916be0efc49f8f9719563cca57dcea32396336c5d38ba125722bec760516b96fe216493d5219a0ae3a8c5bf8c0d175636f48e58cdb164e2c8c90c91ad1b323e348d28d37258245aa90cd2311b3247ac90c92311b32415c7518b7f175636f46e091cb19b63e3c6d292051b922eac6de90571f1e36949028ea3197e4b3490c92311b3238642f882051efa2dfc6e08d13056a30c41f78dad2396336c72884c91726374c62190df08ae44ec8a4914f23ea002c27291d5248e371c67c8e3a9b93345457c8d19179a1224662908d211647d48ea91d89727472c66d8b93171a15f43a98dc9248d3e3e90c8f8f164e351458e8189185e42927c7cbab1b7a37046898f8f175636f46e091df15e6344c7288c7f1f5e077c8bb4f8f9a2a22dc7085219a0ae2bcc7518b7f175636f46e08d132396336c5c88b8d167a1a541918ed71b0e346439c8a5b1d02365c8a28d3d0bb2016c90c905717563a8c5bf8ed70d2a361c39c914509923a048e58cdb00b63e3c0ea8d3725ae004469f8d971faa36f45798dc11a2622dc58e8cbf240a481c430906304e6459c4d98d011a0637146068b292292366488e52199b4a477c63f8faf19f64862966d03d1819475648f84d922e945de5798d13116e03f456f8582a0af3a8c5bf8bab1b7a37048e58cdb20ae45dc8ea91ad1b3238642f88205259a415c8bb91ad1b323a8c5bf8c0d2396336c5938b23197a39ec82b9177175636f46e091d5235a366470c85f1040a3a8c61883ef1b5a2a445078b151b8d2a468d68d990c3e2bcc7518b7f1a2622dc5488ea316fe472c66d9151002234fc546858295232a0c8a48bf5001637c454685829cf747247c58f8d1f72430459e88591a7e34dc52d91491eb639ec51a8e8ca59b4aa465b92c303023a340058e81259a3df47518b7f18620fbc6d691cb19b62cf434a91510dbe3d7c6e386ff140e2a4470e52cda50239b2961d1cb181a4b0c8d25057a3d636648d65151967a454293dc181167a1a5493d4a919a2622dc5ee4a8d9d4630c41f78dad1a02281c95c8a0f1b8d45ae8a491f31fd134a675191cb19b6036c6944e3d9eda3872954cc0d255240f290fcc7320d1371689d87f4a41b283c95c51d998620fbc6d68e19229217c490691d897a72f4c61883ef1b8a3664606921f1c3217c41028f7d1c7a38748b58a8d150645dc0978a91171e2e4430c8f6b18620fbc6d68dc51b32303490f8e190be208141378dd920ae3034617916b2302472c54685f9207a37146cc921f15064b348bb50579b8e483454652cd9d46283c60d4a8d98620fbc6e28d9915aa303490f8e211c3217c41028f7d1c7a38745488bd3185e45ac8c08bab1b7a3a8c8e58cdb171e2e448a48cb7151a1c0c8bb8619030204bc8f992cd20ad2a36617916b230237146cc8ad51bfe46f43b68a8d15163b7a71ecc2f22d646040548dc51b322b54617916b230237fc8de876d151a2a2c76f4a919b8a366456a8c2f22d646046788dff237a1db45458a8d1dbd45ae6068dc51b32487c8b58a91064645dc37f8e3c952313a48b5cea3170e37146cc8ad5181a487c7108e190be208145d58dbd1b8237fc8de8c3107de36b48b58a911b8e1b7c6ca8da51eba34547288c7f1d1237146cc8ad5181a487c7108bab1b7a37047ae8d151ca230c41f78dad1c3217c41028a911b8e36543868da49d133a2467c8dc51b322b546068e190be208147be8eb71bfe46f41c88ea318620fbc41983e70a2640f46e9903318f23b0c77c8d010f6e462c6588eaa9d13482c8bb4f5d98620fbc6e28d9915aa303490f8e211c3217c41028f7d1eba38745d58dbd22d636b45488dc71b2a369475186df19f22e1c5e98eb71bfe46f41c891cb19b63a246e28d9915aa2eac606921f1c4236f46e08dff237a0e4445b8ea31bae47748c58d0117f22c448024e89a2ee20cc1f38513207a374c8198c791a52320c3588e23031e3be2802c69711b147766068ea3196e32f4954903c9ebb37146cc8ad51756303490f8e211b7a45ac61883ef1b5a38642f882051522371c6ca8da51d461b7c67c8b8717a6))) (q (q (ReplayFast.packedGroup 6 0x21c6ea8af3068e1fd2904d2d9243205342998e0315aa37fc66c92092156472c88a83ef1b5a2b5c6d885f11c32479c5848e39217e36f481f902f1f86399463992791d7220ec8158aad20d140fe167902a9f87401c6628bcd04ae1224907874110f6158c7888f0f061e21847e1903f1b6a45348b38e1ea05748640a68e032156472c88a83ef1b5a2b5c6d885f11c323664710891d23d23f4a8f3d1e7029a2b54855891d1c6a37fc5d0902b12423ae404385331ff649fc82592791cca31ac6398c7f2312486c67d81df15c2422428c8f1715ce2362844d2d9029a380c85591cb222a0fbc7be8dd31b7a2b848448dad205624840278dc71e9e0b0467b869d1e2e340447c8d891796333c6168661023a37b2570d02b12422b82844d02b124233e4570504ba43205347018cd92412479c56a90ab239644541f78dad15ae36c42f88e19200e247471a8af71b3238846ff8ffb19ca412c691903f1b6a3754844808923d23522825d219029a380c56a90ab123a38d457b91cb222a0fbc6d68ad71b6217c470c8e211bfe3fec672904b1a8202246ea8d489a8305347018cd92412479c80390891a8135266a492b998b23ec2844d2d924fe3df40a68e0315aa42ac48e8e3515ee3ae471090931bfe381c8e58dbd222a0fbc7fd814b18f63754601908918be312c6e991891b1240bc51d82d91a9535069048db52481401e6608cbf1f8636d481f527fa43205347018ad52156247471a8af71d7238848498cd918f62b5c6fd926b247a312454b8faaa3cf42fc0a68eb9107631c456a91e71bfd47a67018cd923d142fe90c814d1c42380c85591cb222a0fbc6d68cd92056235c7d18a77217e412a8c4caf7029a2b546ff8ffb23121ad47d85209829a4824710d2191c0642ac8e5911507de36b466c8f1d1d9548260a691cb24114a965a48b472549472e56a8dff17a22f5471c5209a4322b5c0a68e0319b242ac88a83ef1b5a36c42f88e191b3242b40a68eb92126052c63d8abb15e6300c56a90ab18de2474672904b241235228f4d0ad209545a66de916897432f3c7038dfe99db2bf49058e03222934f657e8b01233d2b8e2fa8ae29f673ecc69e8bc5105537466d290cd22294a8e96c8ba5173a36245f98d171b792afe3329048a16f2a7c85b4d49957e35225f4cb8104ca2fa260cc24b17063062881c591220530266fe8a27181146c665e8b872361496e6fe925a95472a8c75a92a2958f2b1c6e850979686425a78acb431e292f165e28b3b19d936f66de86009d6326d4758520789a6481a8cec2cf233949ee5c0927aa1f72e0c87d4ebb99323aea695cb871a5539262de8e48a4ef2cf493b4d43851e350a875cb8921d5463e36b918e9c5f10f483652a196fe4a82659ccb31c5d45365bf914c971b31d457250f795e243da87cccb521f1351e5c38d46a113115c8444fe9970a3fa2945cb85251546165c09184a18f339486350b3970a42ca5c8d03d2095441e7659106a46f48dc7984c1d96822d0c60e4c0795aa407c89f8601173e301a5d5c5331a2237fa5d3c533215637a2751d2411c3236d26fcc0c317f20e441fe8769215638d480f8c7f07de3f2422b8dd2a5b3486496c4cb182ce40f28b3cb7f1962459a71dc4571c75486656a921897af3fcc2485219a4322f5c6fc8ea3174e2eac5c88b8d17422dfc8f491cb1c42216493f873914b600447408d3d186634fc80385d91a824ae47608b27228a2bea593d21923d22f5c6fc8e211d462dfc42c927f0e722c9c5918fdea28b0b648a24e21a432388461883ef1b5a46b490c8e2123963a1c5038bd71bf247a41918b3d15e635147518b7f1bfe30345d58b91171a3b5c34a8d870e72296c6cb91451a7a016c5548d99237a397c06f903d1d1647fc5b991710afa20aa8d6d1ad21aa36645fd8eb71efa08142f88e18a39748645eb8df923d20c8c59e8ea316fe38846ff91cb19b6303436f91fb161e49dc1f384d90e7200448b88dd91c562e3c5548d291b3246ac8de91b9020e0e44761903c971f2c9c5918fdea3d33a8c5bf921917ae37e471091e9239630345c78b91239246045948e87123e43946ff92191c422f5c6fc8b291d0e247c9188d99237a1db48e491e923022a546a28ea316fe36a45e991cb181a2c9c58e8ed51a02464c81e85f91dbe46ac48090a71ad6002c87e917507ce45c276acdff246236648de88b715e635143758490a1cb439409786191daa3dac68081872326389481e90a70bf246aa8c9cea3197a464a594d2191c4247a48c08dff181a2ca45038ed521ca3cd48de8d9922393cd690c8a071c4236a45e98a9515e635148f48b27163a1db406f88b71dbe124448086b31ad6156c7724ed5a43238848f4918123922bcc6a28bd71bf237fc8e58cdb181a2e3c5c88875025e18647b581871daa38942ec9231214e36648d591bd0bf222dc81e85831a12041c79a830f2371429e7518b7f2396336c65b81811d19397e90c8bd71bf20c8c59e8e211bfe46f445b849101fa281c1b18e87237213645874e2b9c423a8c6808a071c563a1a6a2ccf11d462dfc90c8bd71bf238848f491cb19b630345c78b271722351458e81890f3623ac8528e8721ca029c59e8e5f0dbe429c587873903aa34e469b8f6b025e042c8d28fe9169536a66068a9b1b52354c81b8aa11b312f5e75192191c422f5c54191ab170a4a047368cff2386) (ReplayFast.packedGroup 6 0x345c5cf8ad51a7a445460391a71b81302656a8c0917e637fc8b48afd16022f445ea919e9eab1c4c6048ad51bfe45a45e88bd515a234f45f94ab59c06336456b916307de36b46f685f11c32366488e4d2798822a5c2ad8fc6987b01c45c84af795ee30f295fc95f257d3b366639168a2ab115c8aa5269801637c46638cbb1716412c5c28d6124fd35fe665927e9d3731fc7e44a7198c6458c1f78dad1c06336456b8c6918ea29c46e38dfb15863b4474d8d7f24d22c9c36d830f1d9a0d3469b91849d9b2a5c62b8c6322c60fbc7998c931d9a3f1a538ccc51a1229c426c8f0f185a001c7128b2717023afa89fce0315ae458c1f78dad1bda17c470c8d9919b244fc6168d1b1aba31ac8258fe91a4e46c2557caaf1dd6121c55a8f691ea92abe7768aaf1e013cfe5c48ebe97bf3c3c5ef8f3ea3d32b5c8b183ef1b5a37b42f88e191b3247a28f3d1e718de00e483d4e3995aa37fc16c82571c71393e6639168a29b32fc8a64ccd9976453a85ac70d21692bee57d918f0f3624848168e1095f71e6c31383cb060e384404385fd204e2fc457d8a27152e156c7ff4afb8f3638440438eb91c4219dc4d583472396380c6de8681205e2bcc5d383cb15ae458c1f78dad1bda17c470c8d9919b242ac57f8ed11efa2bec68d8ccd185a393c2508fd295f70f2c63b907a985b458c1f78dad1d9e30b2760cb39166a4062593ce0315ae458c1f78dad1bda17c470c8d9919b22c9a666d2271c062b5c8b183ef1b5a37b42f88e191b32472c6de8cd90836125c6e98ccd11a23b046c48bc921321cc47f48b2792ea444a760cc8103663b8a6a0cdf12165317e62f83071e2d352671090ab01f63f4a6c0d16307de36b465d8cbf1d9e3472570d1cb1c062b8297ad21925e94c3690c930c9e3b486478e4f79a4323de2936d21924d93b3e90c8ece9afb48646be52e5a4324b92731d2191cc54b1e90c92c69c874864721516da43245b28b0d21922c133ce90c8b4519e54b666c092d8a05f40bc96c50f3a1e64b626f6d2191b613e4e90c8f929f7f48647df501ba432406a5d7d219175d3e1690c8f849b13362496c4c8ba432322a602d21918093ede90c8fb69bf748646fd4e9ba4323a6a616cd8b248133de5e690989e9f0604416905aa11335446c58d7aa44f2b549138dfe9f7b425c7de4ae18e2645a2727cad51bfe375463986d720d2393c3fa4ef991c23be26b8cb3d1ae1486e2818d6e9b232f343328d90a60b13f49824e9189b23a428c4d2d917022e2c8e58e031b7a2b546ff853318ca31fc6428e651b1231ac5e5927f229d4afe04892bea4ff326493f503fa07e1fd2635cad51bfe1a0c3048e38a1cf2f2c66390e6a097472c7018a3b22d149fe3988d6324f32cfc5a18fbca07f409c0435209a43245843988bf497232f2c6679042a38f48648b08a5b1706471a5d5d2191c06336456b916307de36b46d885f11c3236648894a6fa396380c987c02322d1357690c8ad722c60fbc6d68db10be238646cc910a9da348647018cd91da2357456192e5261d484e8f39212a2c7472c54750cd9a2e2a7c866914b206e07fc6cc8c0f1d560dbc8b14a8f9c0642ac88a52eba432107465c8cb71976329456d8ad51a2e2f3c5ea92eb1702148454781a3167a0c8c82d800b1d02403480790152036305c59590fb179632345e286651056412467d8d0114de05340a585331756399457b8c7f0e1a3f22975ccb71c32346a547ccbb151e2b5468b8bcf15764bac2998e211756399463e8af703fe442c54a8a6f19ab24740a5909b18054bae65c814d25d529be6578a8f197249048898d8b1ace0dbc8b14a8f9c323662975d2eb22254296416886d20b5346e6da9240a27f41046074aff9536302a68bcad51bfd45be5e78bd115aa45a46e0916f1b4929c66848d01179e2f4431784dd0e2645a456a8dc11a2a2c3429b8a7121e22f448b48e03116e2bcc2488cf11a2d474e79791d321f5345e90c8cc517a22f34244920f211642343b2901b1e5e2c8459284d316a143c687892d894e31c4c5e891691c0622dc5798d0109221c4c5e89169031229c45e78b071a2e37a468a8aff1c0622dc680913f0e26369457983470c4e1fd2538c3ef14e1302668b8ad117e529c66d68a710be238646cc910a94e3486458f8c251b623c745358a7114ee3022885cb1f223a442c58d50d9a4322bcc7338c3b0922062458f90d916372c6c59290a51a35366e6cd911c9587486456b8dfb24d648f28b4d16925b12e9e57f8b091c7237fa552d06f24322c4c2508af918f62a944ff831d1c06388456b8ba7205a33641f78af301fa36b446d8db1158617c46248e191b324a92552cb130b3a128463d91f9184e318c62a8c7118e62a9490c88b716022a3c56088db01f92a3e57991570fea3e9c5478d01213e3e845348a6f19aa2e44513805d24124a947c28d991b3a37748b38eaa954b486462a8af91602388456b8ba707de2bcc6d68db10be238646cc91e9154a3e8c7d085fd214603f446d8ff6a17f366488e4dcda4321d041c78fbb1c822ce460e8fb6981742b46058dcd20572d245a3930ea26b134c89a5209a5b22bfc57c8cd921e634646d28489240a0c3c5e68cc5230d424e57f8af917a23462952d0ad254a44d27d5d0931f55479e0a68eb910762b546ff91e72412375483784a1205548269048d011d7205348f38ad51bfe)) (q (ReplayFast.packedGroup 6 0x2b5466c8dc1225e2f3c68a8b6716da2e8c6628cc31f222f346ac90f3184a17c470c8d991c0627fc61183ef1b5a19cc649908b1aa634248d78f771b163b3c55281671ca944be6ac90f3225e23dc15e800b04fe21a45d18b25175a2c847ca923515aa33645d68f951a32308c1f78c21167649049238d8aa46b48d46648f891e66354c7bb8d8b21f247e481e523595aa35648798cd91a321ad47018c2307de48d47be8dd3190e43da6a9cd531d693cce6498f33065a376c79e84f91e7148d66108dfb1aa2362c92052479aa2491c91a4b3b801647e413f90f91ab243cc5d1813d207a362c920503d98460fbc6d68eb514e632c476752479ab243cc35a8cd91c06321c87b4d5995aa35645d18cd9240a44bc2ec8c21175a2d1468c8f950992491c67c830f0ea6136481e8dfb1aa2362c920503d99b2380c15a8c2307de36b475a8f7d1b8e374c71d8c4320792d166628bcd0912422a6accb2516423e225e2cad519b237040f58885217944be56a8cdb001633648978bc5179e34648fc8d351b16490269accd91c0627fc61183ef1b5a30942f88d671d9e319c0f5907094e72b5466c8c2307de36b461285f11ace3b3c633921514e547e656a8ba319b246bc6664a7399b2380c4ff9070978b2b545d18bc51976308c1f78dad19b2336c8978dc11a2a318c65f8a7321e647e47678d8b248147e666c8e0313fe30942f891f91a6a359c68e4a73964a2c847c48eb514e635625e2d12f1746002c5d68f95164a2c847c48b5722de2f149204a7399b6336470189ff121229cc6134bc595aa33646e08d1519b6308c1f78dad184a17c46c58d67178a2b546c58b25164233647c48dc11a2a336c70189ff18460fbc6d6882d12123b3c5398c26978b43cc7678c671a6945be3048b8120b934d656a8cd91c0627fc90a859d20e544be13f8ba3164a2c8465a8f8916a644ba87ccba30dee43e2739ccaf1ce53be66418ef896cb31cc8384eff8cde3bfc42e8f0896c72da45b58b6316ca0952806ccf91e5d2e8e56a8cd91b4a2e8c806916f1a69403656a8cd91b4a2b5436b8cd91c0622dc6e08af30b061fd40ef8d331a322f3c1a38d149c2b2b9c46c5249964a2eb45908b81229e3d3c7c68b5117b62f3466292489b5f333465d8a571b5e2f7a79bd1491b3242b46128e671aa135668a48d99223a354c6128f771cce35626ffcad51bfd374654a89551dd12ce659c8b3704a93c866bb845f1e413b060389044a4cb49946f890a4955b2ab48384f15998204f47874aad955a41a2762cf3102623cca91ad2351bf5423e82e8b571d7d42463398cf69ce72e0473951e584ca4792692cb851fd2413c36f8f0c9e7f0a3c79f515b976249fa6f4d01f1bd2456c7088d14968f32d40898f1096932d245a38c8a9ee32ce459a8fbaa35b36b41f791ad15a23dc468b8c09198e34946d683ef15a230245e591ad1ee2345c65d8afd198e2e2c64c8b2309121cc42b1908b2122423c76282e91e2a32b459f8ec09a4b34948d34d1795a230245cf8ad51ba2345a7b8cdad07de2b448d68d451ee2469c105841d1e6e36b41f78ad11ee2341c6048b9f235a345c2be8dcb1c2a25d441690151861385656891a7083a082c92384e51c4a416a79bcf37105a25d46d683ef15a230245e58665123e38542ec84e50eca40346978bc51b96333c5a28b5116762cd44154f379e6e1394712905a978b341c5688c09173e345c61890159a0e2a7c74b903705ae303a82dc5211702416a7b8cd45235a3dc46d683ef15a230246a28b810a222f2466585b707ae122484c8765123e2b446048bc90a22332c8459015178a403484c85870a821cc4287884700c6423c8488bcf1716326456d8cfd03463b0458c8b3f168641546568caf196e03448308bc9179e19944158d8516e13dc624485111b5a0fbc5688c091792332c84c8765123e3dc26b1cb8b168e20b47a781810702358c216929e9a8b351456891ad1b5a0fbc8468dcb21a642346d683ef15a230248d68ccb1792144461c851115a230245e48ccb179e341c5c58c9915b6404c8cf8e2509122c8c848908f0d0a21ec7ec8ec119e62c6459f8b41168632b465790651e523c941eb905e9873122484550d3a34e301c105841d21a62e0461c50d39a0e345c56b8c231d2e125c16b8c0521a644aa852cb1716323e22846cdad07de2b446048c99235a333c8468d45235a36b41f78bcf0416301c6d683ef17022b446048071179610746678b8b214a1cc469b8d2f12362d149238d63105a2c5c7dc508da34e2f2428888d1211a422c848908f1c4a37dc0388b451d832e2c5c08f4f1d823f7a852c41d184642948a5841d214a453c606921917aa2b5c97585f11b6236b41f78a8f029a32e46578cbb15aa433488a92391b49303665b8d9c9a8b36b41f79163116e2bc43868d330dae077c2c14b45968a2cfc79e4c3992ea30e469b891b248d46b66d683ef1a2e458c67c834310c209646e58e9715a2302456a8b9f222a36949018dcb1b5a0fbc67c8d171d2e2e7c80f915b23593a1e5688c08a35b2b448b18391234e2b545838d171d2e44546f48da5231e345274bce97188a310c8af4c3195aa458c88a8c0724063692536cb3b166e29b2591cccb091242628a2cad118112d665138b49168e2d628cfcbc909124232925c5af116e05349254afd84ae0b648d34bf38a5e14dc46c51a79812) (ReplayFast.packedGroup 6 0x3b926a4d02d05c219dc8f48e21215626d46a48eff1f453bae662866f1dfe3bac67c8cfb230d40865798c49152e300a672ccd91c061e6c5038af315ae458c1f78dad1bda17c470c91cb1b7a42ac2998ce50b0619dc4d585fd205a40847fe8e151f8e2bcc503879b0b0617f47fe8087204e19dc7e790ab15f631cc90f8e35155a41dc63f84531e2d3f1e732904b1f8e3ff47108c7b15e647a48558fa3155a316462a91209f8f34447d68bcf154a3f1c66c8ad722c60fbc6d68ded0be238646cc8d2711ae4a927e3d0ed1f8640ba890d1211f912bde701879b140e2bcc8e58dbd23d2388485585331a122bdc8178e391cca3f1c63985830bfa40b47fe8aad1f453f1e8e58e031b7a2bdc817922718592bde684879b140e2bcc2998af715f6399463590ed0b052bde68485331742344457b8c6b0d6a1e6c56b916307de36b46f68fc70cee17f48168ffd05c22abc8f48e21215646747e94aaf9cce35446c592409f8f1e6c5038af30b0543b656b916307de36b46f691e91c4242ac33b85fd1ffa3f4c87682cf154943b673390eca043479c6164fff810e3ae42fe8a970ab638bc62b8ffe9c2b2b5c8b183ef1b5a37b42f88e191a352bde3cd8a070a6639943408af70ed226ac70a8bf8a45b2cf457152cb8b0a294454b8c491c42052c9658cd4a5e710b40c089b2a437188490d4ea195e625543f98a97189238848558aab0dea1d7c51280591d42426c9798ad524594bce7f992f3204240941708c030b06316c62986d7140e3f1c3fb8aae9f532a5c62491e91c4242ac7e98fa321463ea2668c53319a2490470c8b6b03fe31dc5c08ba12396380c6de8e5d0c4e2bcc0ff8c770c3e160c0438eb920d939768178e5d19f2463c927906c96d736d466c8ba10c4e1b5c70c92411b1636648b183ef2396380c6de8cb716d621a40059185238a359c91389e118da40bc30f8e11010e409c95f8ef92226374c507800b0c622e146498cbd1e363aa4746817516ba42948434cd19cca33645c091cb197631ac5708ebf0e6238948738adb1f252dae5378bcd2396380c8b48ccb157d44666de88d9116e380a75acad11811415e341914e9eef37c40058741198a45bc1328fbc9a7733645a4800b1a7530ee66c8b87197e239c6a7904f166e3edc3a04b6998de2b92857d0af2055497e6f8928a95273114549925e9e7f32e479f517b95e645ea610cd7124c9308e59a8b371eb5309666c8bc11792406a5d1ccd924121df493d4d5997022c6458b90bd80163d3c7c44b1b97a22f5468a8d109cff40bc96c8b9f1b7933de19b8cf6978b37b42f84bad979e346266cccd91c0622dc0a68bad15e62f1473f803918de1fd45758bf69cff39fc58d8bad178a2bcc85e8d591be22e8c61285f119b2386470188b718460fbc6d68c2116d23a6461d8f771bf636d465f9153251a340482b8dc696372c6c5d68bc515e642f46ac8df1174630942f88cd91c32380c45b8eb516d206242c18d0122a636d488c4bad9cfe33645d68c251cce30ec58d8a9518460fbc6d68ecf217a35648088df11746380c45b876d16d22dac579818919a239fc66c8bad184a399c61d8b1b03122a5461183ef1b5a3b3c6c590bd1ab2404470188b71d6a348c5b48b6b0072395486c90391a0610645b0878899a334748a98d0109223b7c6818cd1083142f673f8bad19b2380c45b8c2307de36b46e08c25217a30942f88cd91c32380c45b89ff1b8230a45bf8db515e62f1401c8c6f0fea160c834861f162643ca614d1191d6942f67678e6718762dfc58d8af31a3a062401c84910b062c3485e90f3a1e630a468a4e7f975a308c1f78dad19b239fc9208d8b1d9e30942f88dc1167a2e0c5b38d1915f234545908b251f163a9487c8d6718ce49b47be8b5109ca35648088e0313fe3ad45b48b6b178a34d486f906919b643046e98ce321e615f43c48323228d405680a8dfe9d2f3a5c6ff4d3d9a7a37fa5d0cad51741485656a9214a35346a46ff4dd59baa37fa902cad5240946ce8d98dfea35f2b548d751f395aa47ca68ccad51a31385e70b8dfe9a2334446ff4dc195aa3702703ce071bfd3eb656a8fac960b2b545824e3595aa38d2865d0cb1bfd39967328dfe9b4b2b546d24e7f95aa33646e08b3d17062d9c68c8af91a2a35648088b6916d639fa5b3cd5916ce2dac94b4bad9ab22c945b38bad16422dac5c58b63249204d45c48fb91f1a1cc48fc8b3d252a2f6a924cb8116c635648088b6916d649245ab8b5504a9492656a8b6319b62e8c66c91af197630942f88e191b32380c3b68b251642442c7dc87312492374487950bd95aa33646e08537076642f25b1cad5174633648d78cbb164a2c848e287311f722b545d18cd9235e32ec8e28d3712361cc45c08b8b1ab2404470188b716ce2da45b5818116c61e24681901915aa2e8c66c91af1c0622dc0228bcd127e34647b790f316da354a80cd01907ba05a49078f6f1a3243cc6a98b6d8c3e0ecc7bb88d91ab237c45d18c250be238645b48d01007236d45c291529cab3364701876d155535666ac90f31746395465d8cc1196a2db461183ef1b5a3ad47678cb114e52db66c58f771aa5395656a8e5516ce2db45d1912f198a330c7c88cd91b822f3c68a8c9524822b545928b2119b23e246ac90f3001609fc61285f11c0627fc6c58d5117ea32cc7338d67242a167463390689cab)))) (q (q (q (ReplayFast.packedGroup 6 0x2e848aa91cb1c0636f48178b41152e187c5798ff91baa31ec7d48aab18d630b28aac5fd068e03f263ecb411b0231f46ea8e8e96833364710916307de36b48e58e0319ca2b0c6e385331c0e39948258cbf16fe413c3a090e722d13cc659f8b411e6131ae2998e071cca38848258cbf18d62e148278df1001641748aa8b57214a14cc7038e651c4232fc5c28c6b2096413c6f8800b20ba2e2c64b8ce522c60fbc6d68ed11aba371c59e8d4f199a257497751558a66381c7328e21197e31ac75f4fa99f5231ec66c85331c0e39947108cbf15ae458c1f78dad1bda17c470c8d99181635ec6c58ecf16fe31ac8aa4e219c062bcc8e58dbd1c42346c01c90011a3631d468d803915762bcc7108533152e4ae466a8ba1161a00e48368ba1161a2a5c8f38039157614cc7038e6519ca2bcc7108c5318ae29c47d589ab205141b68368eb92596021c8e04cd59a2231f466a8dd51f5617f4836907d18ae2bac81452b98a66346c01c92b918fa314c6888ba123d23fec83651e980722bcc2fe83470fe94ae654b8d1b00722aec5798e21215633546ea85fd0b061fd40ef834715d62c1495c8bf698eb33648f38c2d22c60fbc6d68ce51586371c9208d8b15ae37b42f88e1918ea14cc7038e651c722e0465d8d9920823a6471091e924b647342998e071cca2b8470191cb0e62439c8b451cda39a43ac66d910b152a062477492571b9d31d62998e071cca2b8465d8b8115ae458c1f78dad1bda17c48e58e031ad2394c39890e722d14006817861f1b02160c33b80870bfa426c75c900118a641b2800ccd919ca2bcc56b916307de36b46f685f1157600e46ea900115862a549208dc720f6479c6ae8d8b18ea31a4616927d175540a68148a512381346e56b916307de36b46f685f11c32346a747c5fd15e6187c7478adf0b0548b6274922c9c0f381c57d86d718aa2e9c62e8c5318be021c81383071e2d317e7038afb0dae2bcc1a387f498ab381c57d86d715e617f41a387f4974f33645d38e0715f61b5c5798c5518be0d1c81f4ba79c0e2e9c5e68cc315f61b5c6728af315ae458c1f78dad1bda17c470c8d991c423fec7fe90a11baa40045138ac315322a5446d92411efa371c88592a50b06362c5c18087204e33446318c7718da31cc6da8d67185a325c537916704e609946e64cd195ae458c1f78dad1bda17c470c92411c0e2e9c57d8e030dae472c6de907b155a36d46168cb719a2068c147902f257e2eaa703cafb0dae2bcc71085331c0e2e846888c7d18fe44847d890a11d36336456b916307de36b46f685f11c3231f46ea8b7f19ca2b0c6e38a6f1efa38848508ffd1c062bcc6cc91cb1b7a022435a8457200240bc9528dd3189631545568d89185a2ddc65b85210016394a74dce9b0ed226ac2c187f511b62b9c8008c551e2d3ec62998ba11a2231fc57d86d715e617f47d881df0b05375654b8c4915e638848509000a24314cc5d08d1122422b5c8b183ef1b5a37b42f88e191a35448663f8afb24722aec63e8af31c422474890814a95f714cc57d4ce58a6633946ea8fa5152e3e942ad8c491a0e33946c0879b140e2bcc71090ab2046021c7d591c118b631f45868e351f3937567328afb8c4e1c3457d4fa59f4a375465d91cb1c0636f46728d81205e2bdc56b916307de36b46f685f11c32366488590eb19b2295c619800b201e3a041c08fa51baa2b5c8b183ef1b5a37b42f88e19170232ec5c591cb1c0636f46728d81205e33ac6cc8a2722162d2459e81a30646305c7af8b371fbe2cfc5a08b431d8a323464b8e4f19593b161878ec49f4b336456b916307de36b46f685f11c32341c3cd8d99152a3e948128d071f4a3fdc66c8a9519ca1e6c5038af315ae458c1f78dad1bda17c470c8d990a6631f49528d1115562e843af8b0d17ad3fde7018a9515ae458c1f78dad1bda17c470c92411baa32ec6728af70f36281c57991cb1b7a388437a875f21363fcc7fb91c11576312c5868db51b12381c5e59269229d409655592a49f4b47a454a8ce51b021e6c5038e212156156c81180591abe3e92811d023204a40a47798ee5188a310440f8f509bab33946ea8c2c9b0314cc29b83b315f72e846885155a0962c5c58c910f1be2002c7c48fff9fd22d5c82e4ce599b2339457b8e030f36281c5798ad722c60fbc6d68ded0be238648e58dbd1c4242ac2c186771356426c7ff91551c062bcc503879b0b063ffc2fe8ff919ca2bdc56b916307de36b46f685f11c32472c6de8533174e2bec5e68e651b0235248178d1b185a12249078ab50e6232dc9138fe921d6336c7358b1e9b033364672853315f639947018af3140e1e6c2c18fff1b022e9c5e68b0915ee2b5c8b183ef1b5a37b42f88e19239636f47e1853315f6399456b916307de36b46f685f11c3243b48258d1aa1db14cc57d8e6515e6281c3cd858321da32ec5d38bcd205a0b84710867715ee47a48558eeb0a662bec7328af3140e1e6c2c18e21135633948f490ab19b63f2c89f4eeb9dd63f4a7e1d02f09123f0c907904b0e6234747678b27238945567038e3518fa45548108a271586346c6168f7d170a32dc5c58dd32312453c7e487f71dc636245e58ccf24fd3ffe66c808720463ae47108677213626ac3cd8a0715e62b5c8b183ef1b5a37b42f88e191b32410474c91e915763ffc92d907b18a641f46018a890cf2) (ReplayFast.packedGroup 6 0x483e8f08e9d0f36281c9078cdb0346444c5f7926b160e35041d986b521ee3fe460492831dda31946ce8cf9147636ba907ccbb1d3a2cf48708b8917163afc00587311d02483c65d8b891d7e002c8088e811d6a281c3cd8e9d203e2cf48708b8b160e3fe46a08c0924f62cac405852106463d6c5f78b2d07662dbc6819118a41f301c90785fb1656369c93d8c6115de302267dcd171d1e33b463f870d1a662fbc9378cfb03460c8c5738bf91e2e33e46318f2f1a9a43aa935d01f140e3a841a38bf29a833214706527b998e49fa5d1ceb51d3a445458b8b190efa2e8c5608f3f0e6249ec7dc4ba396322c5c68b91af1e7e1cc45d18fb895833ad488a91f317de187c9058e8ea12b2b0484a4bdf980a17c27d4cdf10e7e35dc75a8fa91f2e2f7c6638c249b5f1a0c6d74efd8d6a43da622cc4519063bf2713c39b1c4d3a1e0118e86a17b18845bf8b19162e47cc6a090bc9eeb309c7504bfd8a06289c5358c050be238646cc8939152e3e6c620912a9c0f289c49c8f9b188244aa710ce251fd142ae7c492f31f6d322e513805d1bfa322a77fd10b152a35749524b6983d6221475051cba3962da26c0ca9322c545ee6c0917aa473472c91c51c19b02470255fcabf1dfd2ab68558aaca43f42ac90f50b59b0242d25a4ccd91691492e925916297e736045f94dd199ca37426f4cd811bd144d666c9134a41333649044aff99b22bfa699cd3322c5471e66c91c69817336460552a599b24a92803ccd9200d2a968558aa4a1bf437c8b15203a406458a714ce211c51389e7139162a1ff43fc8b15105a20a458a8abcd8122ad32266449162a31f472c91c52f599b24bd263ecc7d231d38ee7108e3a986f360461b517999b245e25eecd8117b938be8e58e2e9c1b38348b14e799d9a381c73c4d7d99b235f2941cd8125054b4e66c92d2a5273b349494e6399b2398a963ccd9258d444e66c9112a43b42ac90e4f05a3963c126d3cda722c53d1e7a39162a3c347848b1515d9d9a45728b0ccd922c1482e9059162a29733648a54b8da3962e328b9cecd22e545fe8bf91629f373e6c8b150fda1fa458a84ad09522c5440e8819162a1ef43dc8b14def9bde3df26e9cdd31ef9309e8558c26a15333648544f9399b23e4a7dfccd91f7d406e66c901a975f33645d74f8599b23e12645ccd91915387670e8f7c9ef3371c7bc4fb799b23eda820ccd9208138e666c911ca25733648954c119c723042761cc7d1d853ebe7d79162955733945554ae5a3962b925f8cc7d17e139d66c08e749d27472c7494bf7a3962fda74ece391d3938466c08e109c07380c5fe504ba0963dd27b4cecd1ed141f68e5907ca0f7472c83d5073a15641ca838d0ab20e141be855906ea0d7472c8354f459d9a3d127a1cc7d1e8541a68559068a47b38e42844d0d9c0634325fccc7d17f13c5e63e8f169e27380c7894f09957e3c22783cecd1e0d3c0e55f8f029e032afc7804efd9c423bf272dce211cb53bde7038ef69deb381c77a4ef39c0e3bca844cd8101f937ee6c085829ddb2afc7764ee999ca3ba2773ce071dcd3b967038ee4a4df360446c4d859b021fd2922cd8109213b866728ee09dbf339476f4d5f99ca357a6decbc918492a8e8568aa2984b2b446044d7f801630946bf4f8789fa24e47c34b0d9b02160c5868490a2371c4c8734f7d9efa3de263dd16318f6446a750cb1b1d4236f27edcfdb248a49bc6c24f7999b23de45358dfb21113de67bc8d99247a3364820926b1d3230046fd4fa19b4a3e846d28b07175646a27d0ce1717a236f2856ccd921593e9e63e8bf91e2e33e46328d729af733648b18e391b0231ec6bd8a27152e31245348a671b3236d48568b1f167a3e9c56c8e869f4f30245e58af31f4e2af484f8fa11b063364125880b192e33c430f8e4d17de296c89a8fbb193e30626c1cc1119ce4a4468b86d71b053cde66c8d7b1b163ad48a48f371b6a2c7c5c38c2126193ad65cf8eb4984333646cc90ad18414c368b18cd9229236645138ad71af644ac8568d8b1b6a478458f8d510c42202c1258b3d1cce4c346024c2198422c7a747cd811bd12d96855850716c93fce6c086d722f53fe656891a697572f546de4d5d99ca06245554b6f93662dbc33f4ed19b02281c56892d917e60ecc58d91691d432eb46e050bf99b242fc8154bad975a34525cdcbcb173e1d048228ccb186145be0059057030245bc7ca4d9b99b2366a68fc8111a3d2bbe8b18aef0e6a2e6a7d4ccc504ae3c3a972d2411c3236d2561ccc51e2131f61c891629b0322dc8b14abf932e458a825c65b22c5388615a91629c7311cc8b14e0781be458a855c9ff22c5380e3669162a39705348b14ecd8462458a672c76d22c72b5c8b183ef1b5a339476691cb1c0645a485585331c0e399426c8e391c42412c55f4ecd9b8e37ec6a88d8b248138e62998e071cca42ac71c8e21209632fc8e58e030e7e3b347874abf9796331c55f50ab99b238846728e0315e62b5c8b183ef1b5a37b42f88e191b32472c6de90ab205e187c6c08c7d158631f48e58e031b7a40bc57992e51d423ea2972ce2119ca458c1f78dad25ca3b446ae86df1b8d2b0e5618dc70dbe283c8858bab152a24f4774875f1ff23fcc7478b05068e03f2972ccd91c4233948b183ef1b5a140c1258dc725ca2c7a63ed1cb1c0636f48178d810c3e2bcc2998c7d1a22)) (q (ReplayFast.packedGroup 6 0xb3c6bd8c0a999f333c7604c9d993a2bfc65c9149140e2bcc3cd8b0d1bf607ac750901f1d3a41ec8548c6f1b392bfe612879b15fe345c1e58c9d19724524870caf3020e37ea57fcad7193a38642f88ded197232fc51d9149140e2bcc3cd92451bf62ba4684880117de352c6e589891dc9401e67b91a6993b327467c90071b32410474c8a2715fe2a7492d8851140e1e6c77b4c9da482401c6cc90411d32289c57f8a9d24b642a44288c9d184a43849258db5140e2bcc3cd8aef1a1237ea577ca3b197e331c94d8ce71dc945ce8208e99144e2bfc54e925b254a03ec8b95007a00e4a8c5778c611b4d401e9208d451d3a407c64e91e12496401c6da8cb9184a28ec5858d091a8e2fbc5918d4b180e07ac76790fd1b952c2e503879b15e637ea916d041181d327668b8c9d1d3a0f2c579879b245a37a45858dfa953b2a749524ef590a23bdc23f8ef4993b36648548d1707961e6c9168de90fee2c2c9378ae91dc932d63838b47196a1bdc64e8d1e964728ec65f8cc717962f3c5a28b231c5e37c48b35107997e2b345648aa31cb6443c67c8fa89a8307ac5788d84a38312245f7505394a249125dcd04f1772414a7c6cb171f19326664c8d370e622ec48ad8f711f1b2c647c6515b9766456a791ca6b1d56410259acad71bda17c470c8d99208143be5c08cb712b24a32755ceab1b312ebe75a8e8721de2eba55ccd9b163d2cde59b8b3515713cc67988f8c9bbf283c9068ddf1e453c86790904e9eef497480d4f9997163ddc7cc4d459b164902755cbc51c3133b607d8cec99d73e8470b8511205d4996288841d1f814bd652887f72459351e29b8d469d1f1b5c747926f18fe2afe5738f1695eb2bd464286b51f5d33b675a8ced01223a844af8abe9c5336b41f78cf909b2171c714522d9a6637a2640cc811c4d327e4058d2b8c422cf46958c9f049618845bf922d192e296c92e92f49ae32dfc6b89264995f187c8d98f0195e637ea88aceb5222941665ea905926113c7e5c185f509d23c7c9164e2997de38a46e54e2f90f6158c7878f110ffe387a67bccf7208932e69208cb918c632dc7178f01197232ec68b8caf203e281c6758ad71c323aac2f884531bda36b46a28c7c9c5f38bc6da4d4580361a046d98d4517dd31f65fc8c7d23e71c347504cb9970232e475a8f01222a370480f8a070f3643848f9855b238235048838f0119721e6c6af8b1f23c247cc8708b8116122be47fc8e8f1a2e42648d2926b17dd35067508d151a82453c604903717161cc464c8f71154e49ec58c8fb8a06f345c386926f15d23b928d2ce83234947068838f0119721e6c6af8b1f23c247cc8708b8123822c2457c8ff91d1e345c84c905d030240dc9358fc51d062fba8e0ceb5140e3c0465c879b0ab6407c75091151b82470468a5099998a281c398909909122fbc1a38bf2a3832a5c5798c4914ce3ad48e08dfb1c161bac585909f247a0c545634d5f952e1e6c5798c4914d2299c75a91151b82281c6af8b0d1f4634548518e0aa38b442c86acd5f181532e665c8f01220e281c86a8ad118122e0465c8a271d6a3c0488a9107171646bc6638bcb24fe471466d910b06b2342a86acd170f3637a4386917b1c722c7a65ccad118123ad46cc8e190be22f2c7808b8115ae37b451391151b82281c5c58af30f3647cc65c8eb51e0247cc3cd8af318122f2c9518b81144e44546e08a07171643548a78b0d1a2932e66e58ccf24fe453c5868d14a1ab3ad493d8d7f18613c068838f0121aa336c41690b7163e0d6468550d5a1aa32e465b8e9d2152457c7828d9ca1ab3c0486a8e9d144d41ee854907b1b3943566e891c500162d2486a8b81159a2b2c8e2905715b2309282bcb8b1812415c8258d169ba3144420e8d3c9a172a547744f0197de3ad45658ac91e0214bc8838a0715ae3a746858dd11d3a289c88c90b7197645ba6e8cb1f152a45ec6e88edf11222a1477b5107a20e322c5658ac91e062b5c8838c8b215a366470c85f11bda2b245668acb19f6342c5d190f723293c0e5f78f011e06002c67d8a2722332d2485b4f019e02345a645d01f1d6a281c3cd8cfb1916318c65d8d171bd231fc38691191e2d322e645800b144e47cc5c48ebf026a483c02e8dfd1f11446657391189917289c9078c8aa20f33ec5139107241e2b2c5668ac9258e2e8c87b8a27220e483c5c48cd3140e2e2c65d919517de431c82b8c24a18f3afc66d8e79218d351e1d98ea0a09736b48d68db30036030c0ac904a9e0314bc78050af96322c5c65b90af1a8e37747c64f03a1ee32ec5648acb1712334c75f90eb19b6431c5f789b50a5e3c0a87bc6830c1234f25d1cdad0f36345c4288f0117de46b46d9801b0186412a780c68123663c0282bcbcb24f5465665d8a2717122e2c8758c25179649ea907d0e123e6483c65d9195241e32ec8708b89140e2e2c5838d411ff2302493d9056a32b301c6629195203e3a84503834717e546565f78489232a43aa907c79b140e345c6f488511a661fdc77251f39d6a44543cd91f3235e2fbc68b920b1bd133ee75a8e9d222a33ec8d78ac11a2d33ee75a8a070f363a7467d920f1d3a438475a911517122e2c65c8ba321ee2e8c1478cb91d3a43843cd8b89140e2e2c75a8ac11d1e451479f8ced240642d4005927f17de3a046678b3d064643ec6f750f79a2e46bc79f927b1849) (ReplayFast.packedGroup 6 0x2d9656c8e872019331653d91031d0e32fc94d8c249a1724f43818d0aa20735145f78e8f1aa2327456b91031a023a1c8d38cc4a20729ec5f78e8f15ae440c3a08df10e7e2d947568ded19be45246cc8adf2366351c65f90e71b7a407c6048e2921512b7e5f7861f15e6455c56f8dfa99bf403456c8c249d5b35148818bef0c3e1d047568e8f1aa217c47338e1919be40346cc8ad315fe312c57a8a950a0e2b7463d8aa51822428c7d64b659a8a2fbc7478d51193a2b5c6028e6719be2b4c2838d45193a2b5c60285f11c3236647478d511cce3de45f791030c3e37c439f8a7b15a62d948388d1718c631c46de912b19f204f492c8eec99bf20045f74ad395a635142f88e191b323a3c6a88e6717de2dfc30f8cdf19a63b04400900d221e2bfc5528add1d42304480f4ad38be238646cc910aa20735145bf8bef1d1e337c6a88c9d15ae459c8818cd315a6471c60285f11cce38646b38d991d82319c5519115181648548395103a20636647479149184a2b6480651039a8a459c5bf8bef1d1e354464e8ad722062dfc5f78c3d22162a5449e89551dd1440e60285f11cce359c6339103144e18845f88a971ade0e6c7035103a2162a8c28391031eea407a839c1f520e5471e8d88ad3167a2dfc74786df09d2413c6b791c7194a25645d781d509563d9460b4c1198222a5c8544cc5980a345c30f90e11ccd36f67878cc71849423e8b08731211d443e6428efc9d1f3a3c8d38cb7170a43dc5c58c9723ca443c87b8b8b1d6a1d046f8800b22de33347e08dbd198a49e2887d14d221e309456c8cc7179649ec66690071c5d49e67b892791f71469e51d8c249d1f3a3c56c8c249d1f302468b8cb7170a43dc64e8eb515ae3a3c2f88ded180a3a1c33291a71a7a4a847318741001636448a78fc0a34f302468b90f71d6a44546e091a7179e453c618800b16ee372a8d3cc091796469c68a8ccb1c224124845861f23813a3e68b8e8f1812345c64e8bfd1c32366485690af163e2a7c5138a970c42345c65b8b8521ee2e2c36b8af303123fcc6089245236629fc6818bef1f9a356466d8df120223fa46b092f319313f366728fcc97fb445497a8bfd217a2c8c5f74e8f9c3236645518c09254632dc5c290f717163a3c0ef861f031234cc5f7910b180e35fc8754e8f9a8a38646cc8aa3222a37046048cb7170a43dc5c58de91c221c3468a8e8f229e31b48ad91e51acd34f65e58cb7170a34f46f88b771692483480a8dca9a7b0454005905d229e060469e8d911f521d04244920d1a492c8e30f920b1bd135ee8858189152a2aac6054c3da41a48b27d4cccb2115403655f8bef17e2302453d900d1a2e32fc94d8bf1193a2b5c60285f11c323664551901f1f522fc464e8ad7180a17c470c8d9915463de455f8bef18124a8c53d8c3d164635ea7d4cd170dae3ea294dccc71796199426c929aa01b2bcc56b8c73201a1b5c083921f1b0a407c5738aa31e2e36646418e191b962f127d4c107243d35ee6e58afd180d30f665f8c09157e2fbc53d8d4a957f2bcc55f4bf198122fc461e8bf1201a31cc66f8c09193a2b5c6808023180a17c40838e1922f62ab45bf8d7a987b345c51d8c3d22212afe30f880122ae2b7c6fd4c3d981235dc61e500d98e6302453d8af30dae041c8708d8520e22bfc6788ae719b62fbc5e58ccf17f215f43b2900c97e3302464e8bf11a0228ec0118d171ef2041c6398dcb15e636146418abe97e3289c54b8af317e230247d48ac1144e30249518a7b193a2b5c7488f79180a372c2f8800d15fa38646cc8b7f1646441c6034bf19a2e1b5c08390e11b0a29445738bf11f353ea665f8a27152e327456b880103d622145f78ea11d22407c7bc8c051592372c2f8800d1f5238646088d611b3206245c390ad163d3a466638e909f53331c5e58a7b0e823ea467b8cf9180e2b3472d4afd83d6437a6b9cd4518122c4c68b86d70cca008c5e591672436359c551910b08a6407c36f84e918fa413c67c8ca51ae52c4e0118cbf21ce1d045894a7b94f634346848afd15812c4e82786df221543de68691af21ee445253dcad91849299e6a88d4497bf2f7c75a83ef1b5a2b5c6f64bdf8be2386253bd2a51b5a0fbc64e8a7717be29a2952ca690be229dc6f64a69953638646cc4a9b953629a49524a759e3a17c453a8ecb1b5a0fbc64e8c049d5b3ab45338a2714f63eda78eca9d1c323662765cecb19b23c7254eca6715392b065f78aff15be455a686d2411a12327456b8d170dae34346f68f790be238646cc8ac1154642b4579917b163e327c6da8c7717ee30de5758c369583351480f8d0d1a2e1b5c684921f15823b3a686cd170dae3424686901f15e637ec6c281df1a660d1c750521f95e6487c8708d8503be2c4c6998ea09a1b345c6868bef1a8a374454f86d71a1232746a88ad715e645ec65c8dd1123e3c7c74386d71a1245ec5798c2f1bf6361452888db220a30245738bcb0cca2fc485b866517963a1c66f8f370a0631cc7d350b7954636648a48c731f4e1b7c7cd8b1f16b242da65ccc050be2399c70c8d991b0a2a8c8568b1f17062bac7498d7a9e3f1b5c684917b15e637ec6c28a5111d644145f58c0915ce2bac3328bf91d2633e46ce8aa3215a048c78f8b1e9a1b345c36b8d0915fd31462298f1718a2343257fcaf30c3e37ea5f4c27317d133b66768c0a9d83))) (q (q (ReplayFast.packedGroup 6 0x3dde0058f770e6148b66d68c011bda17c47a9922c98772cf464b8cbb17021b7c8278c3b167e3e6293dcc9700161cc493d8df124ba453480d4f15993a36048f08dd31926303a93dcbcb24f5324e6648c931e2a3ef42b14b459b5a4a947658d45170232ec8478c2f180237b42f888e723ca377c5a288e71e1a37c48a68c9d192e2e0465d908f171643f46e98b771992406c7178bc124f13c3664e8b811976423c6ef88e7022a002c39f8fe91e1a13647878cc922fe374a5a2d25b168a36b46178c011bda17c46cd8b1f152a239c6f8914d1dd21cc488d8fbf1dfe2f7c6cc4ee99fd2336c0c48ee8968b0454005873f1fd2333482e8f0d19c613645a28e771f2a34145ef8d671b3207dc701837f2459377e4738c9719762e2c90686bb141e1d046f88ddd1bbe21a40058f311d063dc45e08bcb179a34645e68bcb1782283c0ea8b37162e12ac1a689671f7e3f0425d819317762efc906838f1b2e3abc29086f71e16421c6874d198e82483447390f122d234649058da49ea738646cc50afa15e00e47a950939b822f548498d149647332478a4f53a15e34046d6924116322c5c6178c011bda17c45c08f53085a06045918d091c3236d465b86211ac21d041c78df11b2e002c85593091ca6340c8b78fa122ae40ba76dc503024614ac76d4f539b5a30bc6008ded0be242947518df11ea52bc66d68c9d1f4234045688a071b123de45e58ccf0cca36446e990451c2e319457888311f5d42be8578ae5144d2b5e5e0901a9fff002c8528cb7170a3ffa857cdad185e30046f685f1215e2c8c684917b1b362c7a591cdad1702289c6178c011bda17c459192411b5a30bc6008ded0be238646da4b23996e188459190a522f237c4933928d15ae3de2591cdad0c4232dc5c08a27185e30046f685f10302390c82e800b1be238649468d991ef2410456bd1e1181d42be6d69241185e30046f685f1215e38646da50af9b5a30bc6008ded0be2366c85752a59b5a4a92765cecb1b5b36b464ec3ef2482327456b8b23180a17c470c8e8f1b6a29ec8c78d16964729ec68b8e8f1646407c551918f1b39407e747901f16d2487c8ac8d9d164629ec68b86d7203e2da48bd910b09d22cf46868e8f15ae350c9168ced1d862fbc6e581a309d22cf453d8d0d05820f9c2be91d31e5e13943b28e251f66416c5e68ff89b97372c6f685f1231e4b9290fd24114f6345c36b8b69243e2bcc74791491b0a36d463b8aeb17ed45665798a7b1a2e1b5c63b8bf715d63612591ca7b1a2e3a3c591918f1b392c8e591915916022b2454f8acd144e29ec68b8eb50dae2bcc68690ad22962b8c9208a7b1a2e1b5c6408c090cca2f2c6868e8f15ae48e47f981891b6a041c8d98c111c3245245f7800d0be22e047a78d631bda295c6e583e70afa400a571cb1f167a13a42fa8b8315c61ce452d801103aa3f646978c331bb234dc7428caf17de44d49039131260a33e428990dd188a2e346e98f371b66041c7be8ad51bf12c8e53d8d1715e63a3c80f8b6916463a4c6ce4b23a482289c53d8d1716462fbc97a901f1892343474791ad02c620cc54d8b811c9225d49088f8c95372a6c53d92391a2d2a6e54d8db4a35b490453d8d1716462fbc97a901f18923a3c56b918f1b6a38642f88ded235a2a6a749cc371d252da653d8d170e1a189c7504a9ba2922da454d51ad9b5a407c53d8d170dae46b46d980c318fa079c8894b2394f62c8c68b4e8583023a1253dca7b21ce45246a88aff17dd439e64e8ad721ce30142f88e191aa22fbc57fd2411d1e36d401c8d9915fe351c80f8ae52151439e8738f5521ee2b449518c09198e38ba873cf5521ce3092717c731197639cc6668e2e9aa3490453d8e8f193a2b5c6a88db51c3245242f890f7197630147aa929b184935466a8803915cb2b9483e8c5715d62a5c57990531f3535466a28a7b1aa2327456b8e23193a2b5c53a8cbb21ee3d5494d8c2494eb29d453b8c050be238646cc90411d322d9492d4e239cce45247118c051b323c74534904121523a6488a925b240a2b447aa8c0925361c84631906a96cb1c8401c907ca427123c6054a7ba4823a3c64e8ad714f634047aa8c050be238649098db494f72bcc53d8c9d15ae2d942f88ded180a2fc46788bf1193a2b5c5b285f1180a29ec74780391b3a40345688c0925363a446318aad181533c657f8dfb17de33c44758beb184a1364747929b21ce3a447098c631982296c4ed8c9120e22cf466d90fa95373a3c6ce8a9b153a2a5c63d909b21463e8c54b8aad18ae3e72806cabf17dd2fc664e8ad716ca17c46028e8f10022da45f7901f17e200e41d48d9d18222a8c56e900c97e3327456b8b650be230144008b69203e3a3c5f792131b3a2a8c568900d9d2230225b2d2411d1e38646da803924253a3e6a28d51193a2b5c7478b65180a399c8068d451d1e354464e8ad716ca301473385f11c3236645f88aa3203e2da468091a7243e345a806cad120192fc66a28e8f1aa2327456b8b65180a399c5f88ad918492d965b28cc51a2e3a1c36b900d21c229448824b659d1e45246cc8b7f1d0e2d946bb921b1546309456c8e23198a345c36b8d73031245ec3868de896cb3514612866517963a3c5bf8ecf16ca3314881891f1d0e117c8218b911c8e32946e58cf91066413c74b8b9a96cb1b7c2818e8f184a2d948a48d991af5) (ReplayFast.packedGroup 6 0x36d46a28b8316fe486c33287411aee2e446c88dd315fa385a5c1ca071ef14106820880b217630bc600925b0be22e0c70c8db51a8a34ac6a05041944e30bc600925b0be241045138b19162e42ec885911316fe188449c92670e820e3c6f88fb91b2e21a439f842d09fa4ad46608d7d1ef22c8c6e98d811d562c7a820ce191b6a410493387411f0e43fc7138dd318ca32148484f878c422c5c58c904124ce1d047dc8ddd085a3e1c67490bb1a8a2dfc6178c0124b617c470c8d99144e35bc7bc8ee51c722c7a6a0cf7915e61e6c5868dfb219707ac8654b83967a2e0c4058b19162e350465f8621221a092c60c8741071e35dc69f8fb91b2e00445a98b57256a393453c8b6f127e104c5dd92911f2535066178c0124b617c470c8db49dcb156c1388ee4a08342ec6a2862116fe30bc600925b0be238646cc904117a236945138edb1ef235bc56c91689db747846074d6f9f4236242818665004635bc3a08d771b22117c70b8edb1c3a1bac6a05113985e300492d85f11c3236d2885ca27185e300492d85f11c3235146cc910b25c6444a8e8cc2f1802496c2f88e191b692c6e0f58b1a9983330435d88e723a142468488e16a17742ec01c90bb185e41f43908ae51d9545ce8f089b522e53c8e6d68f22966b36b459a4eab9b5a30bc71c8c011d5533666d68cd922c629ac6f685f11c323664920911d1b162c7c8b68a931b8d35166d68ecf1a89374e64e8dd2a4b736b46f64db59b6a490270ecc9d1c393de66d68f789d973b2c952925a9acf359c6a2520d9b5a49046008ded0be238646da50bba48236b46178c011bda17c45c090bb241a49046d690bb215e30bc6008ded0be232ec7518e190d061b9c8d78d991b6a30ec8158ad9261130ee6cd8ad11b5a34045c08e7f140e3de461d8d0b1bbe48b261dcc3b163d3a8e6d68c2f180237b42f88b451d45483670c8db5196e4834684902f1b3636b46808a071ef233346d68a071ef230046f685f11c3236646808d0b187a2bc43a04ccd963e1b7c8278af10e8148365e88da5241a2b648b4520d9b5a34049068a071ef12d166d68d01168a33345038f78968b36b45a28a071ef1333665d8b81171630ec59e927b199942ee9208dad215e30bc6008ded0be242ec70c8db51cca2b4464e8dad235e1b9c64b8c2f1a1230046f685f11cfe2f7470e8d9b22f62c7c053926f147645a437f8f5ea4df32746848bdd1c3a029c3418609235e325c30f926f068e1bfc68a8d1121be374c7af8f9516ee45a2732cda517a2399456c91689ccb32746d68e651b4a3e8465b8c97185e30046f685f11c3236646848b81171636248158d9b24122c7c6758bdd1c3a029c77e802317662ec47bc92790a5e296c287926f1a060d1c68a8b3d0dfe2f94726847116dd3bf66d68c9d1a122f7470e8c2f180237b42f88d9b24122c7c7328cb7192e2e2c30f926f1a060d1c5e586ff2196345477e90df0d6a2f8c6328dd324fe49e40388e610f32411c66d8a6d1f163bb467c8d6c99d736946758b071cfd42ee9208dad215e30bc6008ded0be242ec6d692a51d962e045c58c2f180237b42f88cbb211e3a8c64b8eff15b245e447389651ef22dec7f4905d19b635a47068f3f21d648b487889b51d9a310439a8f071f36316484a4e0d9b5a4a947658c2f180237b42f88d9b163e38340d98a9504e231847cd925b1dc22a1477251799b5a4a947658d45170232ec8f28eff185e30046f685f1171645e464e8eff15b22e0465d908f1716453487f8dd2a2f33de48bc8b3d24f63fa482e8f3f19b648b48f08e0d24b6318454351799b5a32749528ecb192e30bc6008ded0be232ec8bc8d9b17162c7c87f8e0d036609c478a8dd318b23184632925b19263bcc91650bb9b4a38646da8bd121762b648b450bb9b5a369485d90af170232dc8478e651f422e2c6c4802319323de48a78d15068e2fcc73f90eb15e63492817cfa119d640bc583cb07083a46a2904cd0922f540ae5c09161030240ac3988e531cfd4c2681590f09ebf2cf45c08b8b24ba296c2878f5f0f964c22815d0412056482469d8fc51a16442a85dcad11b5a30bc6008ded0be242bc65b8d9b1cca48347bc90bb1b5a3de456d8fa11b122e0465b91e51716002c3988d7f1be2403c84b8e17209e323c8d8922d193a2f2c6678dd30ffa310c71d4c8f993a4a947658dad1ef22e2c58f8c8f1d76374c6c0925b10a20d6477b50bba29e34541a38e749a4b36b46178c011bda17c46cd8b1f03122c325e8cbd117aa46a277bcee50fc63bda906cfa11b1242bc5c08cb7211e325c5c5920d1b5a30bc6008ded0be242bc5c08cb71c3236640058df1209e1b7c6bd520da29e46a46658bc924f216943a0920d1a4a122433290ba9d9b496c1bf8ecd1d6135a66d68d45180237b42f88d6896f7327456c87311eee2dec93c8cc91912374a543d2931ad13bce7728ef3150e33e47b48f0f19b63884003514d992e33242e38f0f0e7e158c6f89279229a2b5a77fcdad192e30bc5c08cbb17163bfc59e8e7911ce259451d8f791b123ddc7f48f3f21d6336c91692d90a5e26d47688d4715d23bb43fb8ee69da33b449374e799b5a4a947658b3d192e2e0465d908f171649ec7f48ccd1e7e43ac66d8c3b1ef248b48f0925b1cf24b645ce8cc7179649e47174eff9b5a30bc6008ded0be2366c58f8b451ef238646cc90d51dfd)) (q (ReplayFast.packedGroup 6 0x31b42298c511e2e338c63f8e531d424b6430f8e109fc73de47f18d9b167a32dc5c58b81192e41046178c0124b617c44e991b1185e478463c8ecaa36348b414788592362377485890b31ace33746368bb91a762cf45c58b8117962ecc8ad92791d1a296c51a8f5a97732ee47bb91e31d19497e6178c0124b6299c733925f1ef247cc79f8ef5245947ce6178c0124b6299c733925f1ef241046cd91f3185e300492d8a671cce497c7bc85f11ce6359c6cd8271152a30bc600925b0be238646cc8aa320822bcc4e991c5161a37ec765870d03ee2c142298d5d1dbe2a04069887095032a0483a8e02a3e736241388af313a62c348f98dfaa3c7338c62851b1996e0a3c8d84fe3a08234244e9917a973b1b7c2748b3d173a008c3328fe323c63c841c78d3f110e3f5c00891db210135ee6cd8d0920821b5c8bd525f996e2e2c5c08c97208230bc600925b0be2497c6b38d7b1e7e2cf427486df245a423c6c48d77209e43bc6808f7708a643ac96c809118f935ee6178c0124b617c470c8d991af535de59e8b8b17021d046f88d771a7e4974005801120ba453c7268f9712ba4af2847cb81196e423c5c58c97173e008c8278fc10e813ffe7ff90a5001632dc5c28a2716322c5c7918cbd0e820e3c3108e43030210b46cb90ab1db63a345f08f7916a6140c7ed4cbd944e3c8c65e4fe380463f8a79fccb7170a3cfc14788590016295c69b8e811866308a77ad041079630bc8f0841b1dea3b2a7e0cdf10016453c7e08bc9199649e263cd04113a630bc600925b0be231e420d8bf91e863d1c6828c6119b63d1466b837f17d2359a739cb8b196e2e14739915b23c9497e739827324be002a8f1c665004613a436f91e2997b32dc65e5041985e4104600925b2176299c8e58e66a08330bc85d9041157248349098c0124b6299c7338d091b4a300492d8a671cce342465f8e4122a536966d28bd1261e309a909cc2f1802496c85d8ab914ce399c90690411a12366c54a8c0124b617c470c8d9924262aac838906f1ef2318c6338ce31ace2dfc139928d0e822ce41c751b190b237748d8530f9a024c3c55e8f789c830e3c6cb8e410e82300492d85f11c3236645c38c71245a21646ee8cdb20e241bc6338ce31ace09cc60e4c7198e23e148385153a2a634246704b399c82365c60ecc1d16723eda6eecdf11a7e3774434801118452ae68208c2f157242ec91b8d451b4a2cd45e88a27152e312458c8b171a122dfc31092670e820e3c7dc8d97085a31ec3108b7f0a062d7263dcc7b1ef12af6579879b1bf531ee5798c7b0f362af48448d030831499e5bf8a2724ce3b6c7bc930f243548de91b8d4499c32bcc68088e71bf61e6c7bc5237962e2c6465f8a271e4632f43a08fb9085a37c4434838f1b2e39043108b7f152e31246848c2f1802496c2f89237127213f46708d6718ce41a291bcb17163232fc5138f23197a1d047dc838f0c422dfc76d8f790a062d72834cc7b20d22af4671825499c30d4c6708923246d2d762168d97144e2a5c6248c7b157a106412a8be116ba3f6a65ec62116fe289c933928d1db63de255ccc0124b617c470c8db4a08342ec6178c0124b64104533920d1cce2ae465e8c2f1802496c85d8a671cce45cc8498d0111ce3de46e08af30f3637ec5868baca12730bc600925b22e642ec5338e671802496c2f88e191b32424c65f8b87243a37c469f8ddd10d200445618d6718ce433c66d8f85245a21646114cbd9b4a2f4465e8d01261e350265ed20d184f300492d85f11c3236646d28b87184e48b465e8859236237c469f8ddd10d20044611863d157e39fa613cc711f0a309c8659070a2a7300492d85f11c32366465f8b872362454c8279167245a337436f8d6718e23e147bc91e11d960dfc9498c4f217e3c4a561cdf10e7e0e3c7208741197e2d1c56150cf9b82309c5d69070a43b300492d85f11c3236648d89167245a359c7c2921d03ea302a7c2c8d71815308e61190cf1f092eb60f58baca2e730bc600925b2176299c73391731a02239c51d8f7922d21e6c58d8f00a2e730bc600925b217617c48b98e191b3145ce8b98df10e7e0e3c7ee8d970e82458459e8c2f197e2e1c64b8c0124b6299c7338cd3178e2f0c5d28bd5163649746538f0f1e221ffc70f82730f12338c8e7906925a631c473f830f2459334e8b98df10e7e1d0465f8b8719a62b6c7df8cc717962c4c8228f0f1ef2339c67c879b1cea281c5748ee6a17f07d46055173985e300492d85f11c3232fc5c38a671cce459c8d8904f1ace48b436f8c671ef247848b98ecb1cfe0dfc85f832322ba374c66487530afa352c787873f000e40748b490111fd6246c82c883f1e5d473e65f906f243a20049168e7f10b246c46f888690e7e473a73fce7f15b243c28e7c30f0c7a473a55cd041185e300492d8d9b0be238646cc8a951aba302a555c2711556302a5a3cb7f197e325c8b387411be21cfc5a34d9b985e300492d85f11b362c7a54acc2f1802496c2f88a9515712b0e7df8811196a2b0a5a3d161198e2f2c5a3927919863f0258dc88516354106568904095872b0c7e05041a08230bc600925b0be23e8470c8db5101634ac5038f789f43410468090bb185e300492d85f11f4241046808a2716322c5c85d91d122221d046f88fb910d21cfc885893909fa2c8c6608cd91ba53e867d08e191b12) (ReplayFast.packedGroup 3 0x2082463c568917b185e48328bdd041020e45ec6178c0124b617c470c8d99208231cc5568c0aa2f7289c8bd8f231ae2327c7bc91e1181d45ee8208107208230bc600925b0be2386436b8d9922f642b458f4ad195a230bc5338db51a8a3ffc6f88cbc9b6b30bc600925b0be238646da4a67a41a30bc600925b14ce399c92f8d091fc62e0465b8c2f1802496c2f88e191b3235ec5ce8d890dbe2cf46848b8b192e410487784e9167a34245c58b81208230bc3a08d3f24ba004493292771c9a4b6466d828f014e187c9168e1d181602441658f08a1df43bc945904f1eee33741398d011ace))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080001000000000020480000020000401400410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080001000000000020480000020000401400410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,28,34,46,48,58,77,103,106,113,156,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b24,b29,b38,b51,b53,b56,b78,b87,b93,b102,b120,b121]) rfl
