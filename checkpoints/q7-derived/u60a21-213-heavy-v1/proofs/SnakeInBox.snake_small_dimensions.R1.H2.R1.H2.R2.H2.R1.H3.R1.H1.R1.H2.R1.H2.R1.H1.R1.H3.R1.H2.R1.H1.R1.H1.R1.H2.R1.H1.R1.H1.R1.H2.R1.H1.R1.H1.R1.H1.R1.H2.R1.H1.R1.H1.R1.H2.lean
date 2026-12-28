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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70927023824991)) (leaf 985462536780692576485103419406)) (.fork (leaf 99515801968661) (leaf 57252663))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 48185458718)) (.fork (leaf 635) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 689) (leaf 106113677910169)) (.fork (leaf 121509793800269) (leaf 4465183))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 62129856897103)) (.fork (leaf 124808194449539) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 138003542139035)) (leaf 61029942616163)) (.fork (leaf 124805644050563) (leaf 47782756376))) (.fork (.fork (leaf 139104664330421) (leaf 4522493)) (.fork (leaf 124801482793059) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 601) (leaf 1064700371882249584611865968782)) (.fork (leaf 55073325) (leaf 124801482776643))) (.fork (.fork (leaf 53205321) (leaf 4424081)) (.fork (leaf 106114751766673) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 931005867666333557036501762104)) (leaf 4571547)) (.fork (leaf 53332689936415) (leaf 54628696190))) (.fork (.fork (leaf 4325659) (leaf 4227441)) (.fork (leaf 138004481663099) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4538825) (leaf 72018749874179)) (.fork (leaf 16079734143533146123) (leaf 137997233135739))) (.fork (.fork (leaf 56548065) (leaf 106115288703145)) (.fork (leaf 443509318355) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 671)) (.fork (leaf 136904298930329) (leaf 432904823479))) (.fork (.fork (leaf 49796268086) (leaf 46732801155093)) (.fork (leaf 4506061) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1124119076506712518494186946630)) (.fork (leaf 4432411) (leaf 39058595863))) (.fork (.fork (leaf 141304358985951) (leaf 734096635537178628)) (.fork (leaf 629) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 57432909)) (leaf 653)) (.fork (leaf 44) (leaf 54319569))) (.fork (.fork (leaf 435992208065) (leaf 61029808365607)) (.fork (leaf 106114751783085) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 4407735) (leaf 87421577486363)) (.fork (leaf 138004481728715) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4227361) (leaf 931005867666333557036501631032)) (.fork (leaf 57088803) (leaf 123708011454617))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 140204577906811)) (leaf 4227333)) (.fork (leaf 641) (leaf 50467438656))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 69827109511255)) (.fork (leaf 58186665) (leaf 4325753)))) (.fork (.fork (.fork (leaf 54139323) (leaf 54335955)) (.fork (leaf 4555201) (leaf 70927023743041))) (.fork (.fork (leaf 106115691372719) (leaf 4391245)) (.fork (leaf 114912724066449) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 871577492225609516479219892256)) (leaf 4456953)) (.fork (leaf 4407767) (leaf 139104933028021))) (.fork (.fork (leaf 48934106603593) (leaf 62129722466349)) (.fork (leaf 122606352326811) (leaf 4522453)))) (.fork (.fork (.fork (leaf 58384713) (leaf 767577834835439091427274276886)) (.fork (leaf 101716972740661) (leaf 92919001391241))) (.fork (.fork (leaf 4243837) (leaf 134702322065461)) (.fork (leaf 693292364427837485998026178568) (leaf 97318390292525))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 846815668756404478836625424406)) (.fork (leaf 137997098901619) (leaf 460154348287))) (.fork (.fork (leaf 112706183635021) (leaf 128108608643239)) (.fork (leaf 464718308107) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 69826975162423)) (.fork (leaf 141302345244833) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 106113677861009) (leaf 4440549)) (.fork (leaf 123709622509769) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 110512261243017)) (leaf 58383297)) (.fork (leaf 137997233119323) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4588005) (leaf 1247920940039705221737177612408)) (.fork (leaf 713101822022495500225963294736) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 4588029) (leaf 1267728283084220674327277207680)) (.fork (leaf 123709622509721) (leaf 455858856691))) (.fork (.fork (leaf 4440533) (leaf 133)) (.fork (leaf 55253571) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 47832447000599)) (leaf 123709890928845)) (.fork (leaf 693292364427837485998026178580) (leaf 226))) (.fork (.fork (leaf 17044108140551) (leaf 55777923)) (.fork (leaf 54303183) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 4276485) (leaf 812149115899509319876720771140)) (.fork (leaf 58384761) (leaf 4456951))) (.fork (.fork (leaf 123709622509781) (leaf 4456873)) (.fork (leaf 136904835801289) (leaf 812149115899509319876720754696))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53332287348761)) (leaf 42336097181701)) (.fork (leaf 57105189) (leaf 440556167885))) (.fork (.fork (leaf 54352341) (leaf 66526963769417)) (.fork (leaf 4522421) (leaf 4489633)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 4506085)) (.fork (leaf 53959077) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 58384665) (leaf 442032743119)) (.fork (leaf 4555181) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4456865)) (.fork (leaf 464449839883) (leaf 136905775325399))) (.fork (.fork (leaf 134702591025205) (leaf 72022508003331)) (.fork (leaf 99509627953173) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 55827081)) (.fork (leaf 101716973658265) (leaf 466060649233))) (.fork (.fork (leaf 55528894341157) (leaf 1044890913106860332580175134758)) (.fork (leaf 822024830477183337389646970892) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 56515293)) (leaf 134705544077493)) (.fork (leaf 117111747322053) (leaf 125906229502117))) (.fork (.fork (leaf 57285435) (leaf 69825498701855)) (.fork (leaf 56531679) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4522465)) (.fork (leaf 100617059360903) (leaf 4407683))) (.fork (.fork (leaf 123709622493337) (leaf 4407751)) (.fork (leaf 56171187) (leaf 4563499))))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 85218258313243)) (.fork (leaf 123709890896077) (leaf 452637237995))) (.fork (.fork (leaf 4571561) (leaf 136903761928345)) (.fork (leaf 457066963705) (leaf 4555237)))) (.fork (.fork (.fork (leaf 4424189) (leaf 476799378221)) (.fork (leaf 101716973494325) (leaf 101717107974297))) (.fork (.fork (leaf 44535388905489) (leaf 89619526868995)) (.fork (leaf 1158785629363639204299945443412) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1030033818471898054197563752480)) (leaf 139105067163771)) (.fork (leaf 45636067449) (leaf 4505987))) (.fork (.fork (leaf 106115288719541) (leaf 96217938927759)) (.fork (leaf 68726792233005) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4391281)) (.fork (leaf 30238247673863) (leaf 136904298930391))) (.fork (.fork (leaf 42334217707533) (leaf 4456897)) (.fork (leaf 140202833862815) (leaf 65427854876743))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 31339772813337)) (.fork (leaf 118208171548823) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 66526426882073) (leaf 53401953)) (.fork (leaf 137997233119347) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4538755)) (.fork (leaf 69827243729007) (leaf 58384753))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 84122371432583)) (.fork (leaf 673482905652376172523805573128) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 118207768879239)) (leaf 931005867666333555936184696888)) (.fork (leaf 127008828317795) (leaf 26941055115281))) (.fork (.fork (leaf 51809779796) (leaf 990414902064898750246649135120)) (.fork (leaf 123710025162959) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 106114751766697)) (.fork (leaf 4407711) (leaf 118210990497927))) (.fork (.fork (leaf 44535523156041) (leaf 4571545)) (.fork (leaf 134705812644067) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 112705378295877)) (leaf 452368769771)) (.fork (leaf 4235779) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4440523) (leaf 693292364427729395758477246472)) (.fork (leaf 787387293610801321311109234718) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 35737416605713)) (.fork (leaf 4497955) (leaf 123709085573325))) (.fork (.fork (leaf 141304224751841) (leaf 139105066262651)) (.fork (leaf 136904298930377) (leaf 1064700371882249584611597336622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 7129)) (leaf 30238650343447)) (.fork (leaf 53330676293663) (leaf 4473271))) (.fork (.fork (leaf 56367819) (leaf 467805692693)) (.fork (leaf 55401045) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 106115691389089) (leaf 4268551)) (.fork (leaf 655) (leaf 72019286777859))) (.fork (.fork (leaf 54663675) (leaf 44025258081)) (.fork (leaf 58006419) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 54122937)) (.fork (leaf 4456905) (leaf 467671458581))) (.fork (.fork (leaf 4506083) (leaf 141303956185305)) (.fork (leaf 57645927) (leaf 53221707)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 136904835915977)) (.fork (leaf 85214231748619) (leaf 78624276406403))) (.fork (.fork (leaf 4522423) (leaf 4456929)) (.fork (leaf 436126442177) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 89619258433539)) (leaf 111610833232003)) (.fork (leaf 95115071037453) (leaf 62127843418185))) (.fork (.fork (leaf 114912723574861) (leaf 452771472107)) (.fork (leaf 80823433846787) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 125909315919971)) (.fork (leaf 1188499817268455153417153937504) (leaf 68725987057749))) (.fork (.fork (leaf 57465681) (leaf 478410187567)) (.fork (leaf 66526426865737) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4555257)) (leaf 1163737994057491022557568221270)) (.fork (leaf 122609976598687) (leaf 128108474425541))) (.fork (.fork (leaf 58384741) (leaf 4555265)) (.fork (leaf 54494462076) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 4522401) (leaf 62128917192781)) (.fork (leaf 4473315) (leaf 16084238292916330507))) (.fork (.fork (leaf 444985893593) (leaf 97318524526737)) (.fork (leaf 130304007577645) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53975463)) (leaf 250)) (.fork (leaf 56187573) (leaf 38521659407))) (.fork (.fork (leaf 128108608430249) (leaf 460288582399)) (.fork (leaf 141304358772929) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 4407763) (leaf 435857973953)) (.fork (leaf 70926084202545) (leaf 53332555735117))) (.fork (.fork (leaf 47834058006599) (leaf 466194883345)) (.fork (leaf 639) (leaf 48934106112023))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 455590388467)) (.fork (leaf 1158785629363652716749034520660) (leaf 96216999387271))) (.fork (.fork (leaf 57056031) (leaf 42414448713)) (.fork (leaf 129208120270947) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123705863905425)) (.fork (leaf 1059748007188411278803332268172) (leaf 4473337))) (.fork (.fork (leaf 4473267) (leaf 4555189)) (.fork (leaf 4473241) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 66528305913909)) (leaf 55958169)) (.fork (leaf 1049843277800734667185862017064) (leaf 56335047))) (.fork (.fork (leaf 42145980485) (leaf 172)) (.fork (leaf 68727329169461) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 89620063739907)) (.fork (leaf 69826572574823) (leaf 42951385169))) (.fork (.fork (leaf 140202833862871) (leaf 54483429)) (.fork (leaf 965653078595662189055595044870) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 55531042086981)) (leaf 18144022437905)) (.fork (leaf 53823291506) (leaf 124808731320451))) (.fork (.fork (leaf 55530505183301) (leaf 66524279119913)) (.fork (leaf 53331750395977) (leaf 4538849)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 56351433)) (.fork (leaf 4555177) (leaf 478275953455))) (.fork (.fork (leaf 4473321) (leaf 70925010083873)) (.fork (leaf 46843117578) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 136904835899561)) (leaf 990414901474535384244131266576)) (.fork (leaf 66526426865689) (leaf 4538829))) (.fork (.fork (leaf 62127843418129) (leaf 4456919)) (.fork (leaf 434515632827) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 55433817)) (.fork (leaf 99517816021045) (leaf 100615985504407))) (.fork (.fork (leaf 130303739125805) (leaf 57826173)) (.fork (leaf 4587989) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 74225826193411)) (.fork (leaf 129207986053219) (leaf 85218258280459))) (.fork (.fork (leaf 138003407790235) (leaf 1158778375661147563935220793428)) (.fork (leaf 4587977) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 53598585) (leaf 85221614641283)) (.fork (leaf 665) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 95119232573485)) (.fork (leaf 4456879) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1188490447982663666200514658400)) (leaf 4596271)) (.fork (leaf 50601672770) (leaf 141304358985967))) (.fork (.fork (leaf 4407727) (leaf 139103053717709)) (.fork (leaf 54532587) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4301323)) (.fork (leaf 53332287348809) (leaf 127008962797667))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136904835899593)) (.fork (leaf 45501833335) (leaf 4522395))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136901614280857)) (.fork (leaf 57613155) (leaf 69825498701903))) (.fork (.fork (leaf 95111044505613) (leaf 4473289)) (.fork (leaf 4505993) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 70927023808625)) (.fork (leaf 138003407855771) (leaf 441898509007))) (.fork (.fork (leaf 58203051) (leaf 139104127590573)) (.fork (leaf 87421443301511) (leaf 66528037642313))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 103916265447477)) (leaf 1153833264669796396540917596242)) (.fork (leaf 1143928535577249675705230868558) (leaf 4407707))) (.fork (.fork (leaf 94018647187587) (leaf 124805778268291)) (.fork (leaf 1010224360840251973481320841240) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 57269049)) (.fork (leaf 48856629288) (leaf 4522393))) (.fork (.fork (leaf 623) (leaf 55530236715013)) (.fork (leaf 4530727) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 970605442699177659059233914888)) (.fork (leaf 110511187435657) (leaf 4571565))) (.fork (.fork (leaf 70926889525313) (leaf 141303956119745)) (.fork (leaf 58384717) (leaf 58219437)))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489627)) (.fork (leaf 52883652708) (leaf 139105067032699))) (.fork (.fork (leaf 4440475) (leaf 4334095)) (.fork (leaf 124802288115811) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 62129454243913)) (leaf 445254361817)) (.fork (leaf 48051224604) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 119311307448517) (leaf 127008828055651)) (.fork (leaf 35737953558581) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 470758843163)) (.fork (leaf 68727597867061) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 44964896879) (leaf 138004481728683)) (.fork (leaf 44535388905541) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 109410601984131)) (leaf 4571537)) (.fork (leaf 58022805) (leaf 54893079))) (.fork (.fork (leaf 123708011454609) (leaf 4235779)) (.fork (leaf 5014110) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 52828443) (leaf 141304224751809)) (.fork (leaf 935920755438411884356153589818) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 451160662759)) (.fork (leaf 53332555767885) (leaf 88521357615247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 127005338427527)) (leaf 56892171)) (.fork (leaf 53008689) (leaf 55810695))) (.fork (.fork (leaf 16079800114231795843) (leaf 88521357615255)) (.fork (leaf 940910596906454227163330347068) (leaf 56154801)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4407803)) (.fork (leaf 136901614297269) (leaf 4456871))) (.fork (.fork (leaf 7194383321030331514884) (leaf 871577492225609515379708264480)) (.fork (leaf 1143928535060736335292688089166) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 69823350956087)) (.fork (leaf 4432411) (leaf 112706183602245))) (.fork (.fork (leaf 55531042021381) (leaf 47245819920)) (.fork (leaf 66528440279095) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 15976151900248694787)) (.fork (leaf 70926889525345) (leaf 4473305))) (.fork (.fork (leaf 457201197817) (leaf 792339658304644129070137147424)) (.fork (leaf 110512261111943) (leaf 140202699514015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 99517815234611)) (leaf 4456927)) (.fork (leaf 140204578660475) (leaf 4456911))) (.fork (.fork (leaf 53330676293657) (leaf 117110136316053)) (.fork (leaf 123709622493385) (leaf 52642485)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 463241732871)) (.fork (leaf 105015642808479) (leaf 123708011454623))) (.fork (.fork (leaf 88521357598865) (leaf 4522487)) (.fork (leaf 4309253) (leaf 4571571))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 841863304062557166928214392852)) (leaf 53332287332425)) (.fork (leaf 31339638497305) (leaf 48933972287557))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 68725987057741)) (.fork (leaf 141304358985975) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4506063)) (.fork (leaf 55530505150469) (leaf 119311441666247))) (.fork (.fork (leaf 113811198697607) (leaf 470624609051)) (.fork (leaf 72022507970563) (leaf 113810124972175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 657)) (leaf 1049843277800734667185996464168)) (.fork (leaf 68727060930605) (leaf 4440499))) (.fork (.fork (leaf 70927023808577) (leaf 1010224360840251973481186525208)) (.fork (leaf 66526426767385) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 154) (leaf 110510650499207)) (.fork (leaf 4522457) (leaf 53385567))) (.fork (.fork (leaf 51407077454) (leaf 91818415939715)) (.fork (leaf 1084509830362490931464203714614) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4473301)) (.fork (leaf 4588027) (leaf 679))) (.fork (.fork (leaf 4407791) (leaf 100615582834823)) (.fork (leaf 46732801122309) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 136905641074869)) (.fork (leaf 473846227747) (leaf 451026428647))) (.fork (.fork (leaf 57662313) (leaf 55417431)) (.fork (leaf 138004616012003) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 437468783299)) (leaf 70927023743073)) (.fork (leaf 1247920940039705221736103870584) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 55450203) (leaf 58384727)) (.fork (leaf 121509793341517) (leaf 55237185)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 136903762026697)) (.fork (leaf 76425118900227) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 55614063) (leaf 1188499817268455153417690808416)) (.fork (leaf 139103322218701) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4489665)) (leaf 91819355463811)) (.fork (leaf 127007083520135) (leaf 140204578791547))) (.fork (.fork (leaf 48453926946) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4506089)) (.fork (leaf 130) (leaf 127004935774343))) (.fork (.fork (leaf 4210971) (leaf 58384765)) (.fork (leaf 120407194820635) (leaf 1208304440598833875863278780520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 70926889590881)) (leaf 129207851311203)) (.fork (leaf 4374789) (leaf 29140078338053))) (.fork (.fork (leaf 4587983) (leaf 141304358969537)) (.fork (leaf 615) (leaf 57990033)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4522389)) (.fork (leaf 473577759523) (leaf 56629748359175))) (.fork (.fork (leaf 72022507954179) (leaf 1030033819615609698666218192928)) (.fork (leaf 4440573) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 473980461859)) (.fork (leaf 29138736029701) (leaf 70926084087873))) (.fork (.fork (leaf 40132468775) (leaf 141304224768245)) (.fork (leaf 4497955) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 43488321625)) (.fork (leaf 871577492225609516479488393248) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4587981) (leaf 58384657)) (.fork (leaf 122608365592731) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1105924)) (leaf 99513654485013)) (.fork (leaf 61029808365639) (leaf 476665144109))) (.fork (.fork (leaf 39034206347267) (leaf 5021748)) (.fork (leaf 80814775779332) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 54680061)) (.fork (leaf 58399683) (leaf 56695539))) (.fork (.fork (leaf 107211712913411) (leaf 57730333745223)) (.fork (leaf 4260193) (leaf 112706183602251))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 56138415)) (.fork (leaf 69827109511271) (leaf 134702322327605))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4440451)) (.fork (leaf 645) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 4538837) (leaf 141304358985919)) (.fork (leaf 593) (leaf 43891023967))) (.fork (.fork (leaf 100617059377319) (leaf 1129071441200555326253214793800)) (.fork (leaf 51944013910) (leaf 693292363247137775041065943048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 473711993635)) (leaf 95115071070253)) (.fork (leaf 443643552467) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 43756789853) (leaf 62128917192783)) (.fork (leaf 812149115899509316028228730888) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 122606218076311)) (.fork (leaf 4424129) (leaf 138004750229731))) (.fork (.fork (leaf 4571573) (leaf 4243813)) (.fork (leaf 439079592649) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 123710025162911)) (.fork (leaf 631) (leaf 475188568873))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 66528306044981)) (.fork (leaf 128104447402121) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 4563499) (leaf 52228882915351)) (.fork (leaf 66527500755017) (leaf 26))) (.fork (.fork (leaf 4530727) (leaf 53188935)) (.fork (leaf 140200686117039) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 633)) (leaf 62128917192777)) (.fork (leaf 990414902064898750246514917392) (leaf 120406925860891))) (.fork (.fork (leaf 56630687899719) (leaf 55024167)) (.fork (leaf 437603017411) (leaf 4588003)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 67626341195803)) (.fork (leaf 4506031) (leaf 66527500738633))) (.fork (.fork (leaf 4424109) (leaf 56498907)) (.fork (leaf 98416693764227) (leaf 457335431929))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 56924943)) (leaf 599)) (.fork (leaf 4489725) (leaf 58384719))) (.fork (.fork (leaf 4538779) (leaf 1005262323854377006304043515926)) (.fork (leaf 96217938911367) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 119311441764553)) (.fork (leaf 4424105) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 62125695672361) (leaf 4522489)) (.fork (leaf 955748349207967563039883952259) (leaf 53332287234073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 105015105872015)) (leaf 1109271653573455062324326301760)) (.fork (leaf 911196409186092210184164016208) (leaf 43354087511))) (.fork (.fork (leaf 106115691307167) (leaf 1064700371882245078263190896686)) (.fork (leaf 24740152582149) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 4399639) (leaf 56630151028807)) (.fork (leaf 112711552868493) (leaf 4555259))) (.fork (.fork (leaf 4276601) (leaf 35738221977645)) (.fork (leaf 107211175518211) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53331750412365)) (.fork (leaf 120406926319643) (leaf 48933972287513))) (.fork (.fork (leaf 4538769) (leaf 58384695)) (.fork (leaf 68725718556749) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522391)) (.fork (leaf 4506055) (leaf 4506059))) (.fork (.fork (leaf 647) (leaf 4260217)) (.fork (leaf 53330676293649) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1129071441495734758279226654792)) (leaf 53942691)) (.fork (leaf 70926889607261) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 122606218076303) (leaf 14844413698051)) (.fork (leaf 1129071441495703231432567619656) (leaf 57072417)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 46440415236)) (.fork (leaf 62127843385361) (leaf 123709622395033))) (.fork (.fork (leaf 67626206978075) (leaf 70926889590897)) (.fork (leaf 123710025179351) (leaf 141303956119769))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4473257)) (leaf 70926889394241)) (.fork (leaf 128106594902153) (leaf 116008879808643))) (.fork (.fork (leaf 122) (leaf 99513654485043)) (.fork (leaf 4407703) (leaf 4440571)))) (.fork (.fork (.fork (leaf 4506029) (leaf 96218610196615)) (.fork (leaf 4506001) (leaf 55974555))) (.fork (.fork (leaf 4489679) (leaf 136904298930389)) (.fork (leaf 4522491) (leaf 124806046703747))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4309327)) (leaf 841863303177095435342177665044)) (.fork (leaf 4325729) (leaf 99513654517813))) (.fork (.fork (leaf 4571543) (leaf 681)) (.fork (leaf 35737416605737) (leaf 55630449)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 121510062301261)) (.fork (leaf 56908557) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4473317) (leaf 47830433718279)) (.fork (leaf 35737953542169) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1084509830362490931463398277174)) (.fork (leaf 52212482138) (leaf 54155709))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 110512261177481)) (.fork (leaf 54876693) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 38655893521)) (.fork (leaf 4424149) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 575) (leaf 41743278143)) (.fork (leaf 461765157637) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4292941)) (leaf 101717107974313)) (.fork (leaf 58384725) (leaf 5014111))) (.fork (.fork (leaf 110511187370119) (leaf 125907840344261)) (.fork (leaf 57449295) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 55794309) (leaf 139104127393965)) (.fork (leaf 4260169) (leaf 66524816023605))) (.fork (.fork (leaf 53565813) (leaf 114912858316945)) (.fork (leaf 52822711) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4456849)) (leaf 4456943)) (.fork (leaf 1005271995260933923337441165334) (leaf 65428391780451))) (.fork (.fork (leaf 129207851573347) (leaf 53746059)) (.fork (leaf 99517413531813) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4211007)) (.fork (leaf 140204713140347) (leaf 140204578824415))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 64328208916533)) (.fork (leaf 4588001) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 106115288703129)) (leaf 55056939)) (.fork (leaf 141304358969569) (leaf 66528440148023))) (.fork (.fork (leaf 476933612333) (leaf 698225385127853240133640929290)) (.fork (leaf 4309361) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 41877512257)) (.fork (leaf 583) (leaf 42280214599))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 39192829977)) (.fork (leaf 69827243532351) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4440493)) (.fork (leaf 123709085556881) (leaf 62129722662957))) (.fork (.fork (leaf 109411004637315) (leaf 66528037642343)) (.fork (leaf 1015176725534081272640691126410) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 440690401997)) (.fork (leaf 123710025212113) (leaf 55531042054213))) (.fork (.fork (leaf 136905641205941) (leaf 4227453)) (.fork (leaf 141304224555201) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 54499815)) (leaf 52231030431771)) (.fork (leaf 1079557465668652625655670014100) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 62125695672337) (leaf 53002939)) (.fork (leaf 72019286728707) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 4473219) (leaf 141303956300009)) (.fork (leaf 70927023611969) (leaf 54712833))) (.fork (.fork (leaf 130307497500845) (leaf 55990941)) (.fork (leaf 87420906365063) (leaf 56875785))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 871577492225609516479488393296)) (.fork (leaf 99509359501333) (leaf 4407687))) (.fork (.fork (leaf 4571585) (leaf 56711925)) (.fork (leaf 53778831) (leaf 625)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4325657)) (.fork (leaf 1223161534459014884902752075886) (leaf 57809787))) (.fork (.fork (leaf 131403384971431) (leaf 463107498759)) (.fork (leaf 454248047345) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 585)) (leaf 4596271)) (.fork (leaf 136905775308983) (leaf 141300197744801))) (.fork (.fork (leaf 65427854778423) (leaf 475322802985)) (.fork (leaf 139100905971885) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 39033669476355)) (.fork (leaf 46734143692805) (leaf 140200686117023))) (.fork (.fork (leaf 92918464454791) (leaf 1193447346517305449837751713954)) (.fork (leaf 123705863954577) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53582199)) (.fork (leaf 437334549187) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 136901614280873) (leaf 80823165411331)) (.fork (leaf 98) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 4489723) (leaf 1109271653573446052925511303232)) (.fork (leaf 455456154355) (leaf 119311441764563))) (.fork (.fork (leaf 464852542219) (leaf 87421577519247)) (.fork (leaf 1188499817268446144018875940960) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 5 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290e2c480609483144c4e14a3f8b1211f251ec589078e0b2a51dc5cf138928e618689c4946f00f44e24a35901a2712519c57b138928c614189c4945f27140138210945b27142d3821094571f844e24a298a9a2712513c2531389289634789c494470edc4e24a218e72271250fc4791389287618189c49437270c2d889c49433270c15889c4942f271420d89c2942b271431b89c29427270c1b489c4942327142ab89c2941f271412f89c2941b271440989c2941727140f48210941327143158210940f271410089c2940b0dcc4e24a038ac22712500c26b138927fe2c4817693fb270c4e2853706d2106c11c862f0b21272e4e580ec93f71a2445a821c93f3270c35882e90de214cc00789f7858a0fd24dcc9b9136a2094015846b048609340ee812f0b2a26fa4f9c9d3082e025c10149f592f61cd42af842313e2120c1b289f5136a20944dc897103ba04bc4f0859504ee26fc1b8824d056e11ac0f980f1023227ca4fac24305e622cc12649f38a4a27a24f8c971097a27aa4f7c1e70c4e257c4b1871c93db12f44b989eb8cca27a645882fc93cf217c432886910d617824f0c9b5104a236446a81dd025e16544de49e593a6221c44289e5110a278410149e58fe6247410185010b52025a4f1c47f101527864e982a9012e18a42d4847f0a02202c48f81c113b9277e3ca84f7040d27763df89dd10b2216c3a583cd00d20e3a4eec9b30e26030c33080690e9621841e649db93a6105c04b820293b3153c4e9c18f13af1acc0e087bf13aa275c42d886113a5275e4eb82230bf61acc13f81c10fe601a447983cc93af030c1c78713136621643a588eb11da0f343f9851f04fe17ea4eac85d10c6274e40d89b30e9627463308712939f090c1798364939b217c43285e10295272e1af82a901a2184440f849b01561e9c05e87049393217c432881b13661d2c02587130cc2271e19683cc93871ef44e149c58a36270e307834293830d544688620937f234c46b89bd86aa265c31049bb849a234c39a899906a926e63ec89b78efa26d6412829a9367162424b49b18d9e10d24d7c4db086926b60f084349357187421a49a986a610d24d3c7fd086926962b58434934706bc21a49a1886a0c840ab499f886a084c0ab499d886a192c0ab499b886a1bf40ab4999886a10e40ab4997886a0b3c0ab4995891e14324c9c19f0a1926462ee850c931f19242c18434931b192414884349317192435d8434931319241f98434930f15c432449858caa19224c1c3850c91260605c864892ff16fc324497d8c9210ac1bf497b8c92053c1bf49798c92140c1bf49778c9208141bf49758c920dd41bf49738c9202a41bf49718c921fd41bf496f8c9209b41bf496d8c921a741bf496b886a05b40594969886a0b740594967886a004c0594965886a210405949638c92193416549618c920e04165495f8c9202dc165495d8c921c04165495b8f9e14324acc3c10a19255e39e850c92ab121428649538baa14324a8c3110a19253e020850c929b0bd4286494b8a1a00bc10849498a1a0f5410849478a1a1d5410849458a1a06b410849438a1a17b410849418a1a1ec4108493f85960214324493d85961f5c324493b859614f4324493985960904324493787d602ca49ac117016524ce25d80b2926317fc059492f866202ca496c06d016524ae3e180b29253148c059492786de02ca492c0b30fde1bea491c0b304ce1bea490c0b307961bea48fc0b30e8e1bea48ec0b309221bea48dc0b30cae0b2a48cc0b3070e0b2a48bc0b301760b2a48ac0b30e120b2a489c2a70a19244616584150165243e165813d01652436165878b0165242e16584ed0165242638882ca920f112c165490582de0b2a481c843059524062d982ca91ff1b9416548fd859603dc00048fb85961d1400048f98596123400048f78596066c00048f58596176400048f385960c5400048f18596010c00048ef8596205400048ed859615fc00048eb85960a2c00048e9875e055a473c2f902ad2396400815691c7085c0ab48e182ae214421a48df82ae171421a48dd8586055a46dc1570f5210d246cc157041210d246bc15706f210d246ac1570ff210d2469c15704e210d2468c1570d4210d2467c3390421233603c8210919714c410848c984660842463c66f042123163dc837e918714441bf48c184360dfa45fc64f06fd22f6381837e917711041bf48b986fe1d2432448b786fe125432448b586fe1b0432448b386fe0ff432448b186fe0d0432448af82ae03cc37d48ad82ae1cfc37d48ab82ae121c37d48a982ae065c37d48a7823e0842452c76b0421228e26282109143071c108489f8c0a084244ec3370421226e10887b30a19226610882150a19225e108843b0a192256108815d0a19224e20f86fa912313ec37d488f8df6181c059488d8df601dc059488b8a5e1bea444c6fb0cda02ca443c6fb019e02ca442c6fb08b202ca441c6fb05ca02ca440c6fb003602ca43fc75d042121f60dc821090f70c9c10848798002018c37d48778002145c37d487582360002439c4bf000121c600083a7059521be000872d059521b6000846d059521ae000802d059521a600085690595219e00086a50595219600083d30595218e00087530595218600084a10595217e00081ab05952176000831f0595216e00080570595216600087af0595) (ReplayFast.packedGroup 6 0x14c50a86c6936b267c4cd81dd136a2ab44e04b13817a2c4a584cb090e092eee1de82d697732b1c37b4bb78d62271a5daca450dee2b1c4ef4ac997562b244ef4add85a22b744ef4b45952a258c4ae8b21103a2d140c44bb38eb619425d8c1dd0a7d2ebe09a86cb0f552eb64ad84ff01f21baa5d5c95d12be06725d4c1290fa92e9e542895b0dd60bc42134b2d858a1bd24fdc277166206840928235003e13a439b89fb0c4627d45964ba5932e26744e7c355139e09325d1c2e105092e464a88127172127661d089d90a012e864fb884a96bf22c45af4b83950a256c1f7838b17052dce5b988d115612e7e4aa891d123e049c5c882bb1096098c1b5869910ae28f426b89c6962f268439a8483162e0d9259ac377166a0af25c9ca8117252e761708090962f267c58b88d111a618841268aad16830bcc0ee8242962f2d0458b4b9b8e862c925ccca3910a52e5e1d2835109b21b344e048dd848a001c46e4b958e2e108a5c8c95b17212e4e356868a97232a1424086ea971f25744af85da96e72db41b2830f09061fa439a8b7304992dee2878b7a93d325cc4dd89e8971b10740af4b8b87be19425c4c9f108452de62b78b78970f2a9430b4b85899a19c40d94b3d967a1cd25c1c3ff15ca13fa5c0c7050cb210ba5bfc08b06aa26d429f4b7d809a0bc440e4b7b94d616745814b7989ba2bda5bbc473058a02625bac9ed08452dce41d899d16e30e943108b6f8d9a0d425b6c40903ba090c179824c96bf0e444dd84bd05fa25bc5af4b5b956212f41c882b70abe0dc421182770e2e2d6c3004b09888a2c224dcc9b9002927ce0ea89f296632cc40ff49bb937614924dec40913792d565aa872a96d71fa441d824c96d308745b3c4750be52d96162847296c70ef40014b61953e168c472818096bf093439a82f316792d76554848896b7266c4d08355049a1cd426c85d3074a20ec3f44b598dae0d625abc3f70ce12d5631086cd0c352d4e0508b5181f60b325a7c2c50ab92d0646b899b133e26841aa862116821cd24dfc40906a2136436689be969b0e944dec35109b21b344de4b03948e2c0a558cab104992d2e558824c969308ec2d44b17962e09325a3c3f707312d1634085e4964f167c5934b4383f61fb25a0caad090613641b283a50b592cfe2e98600967b0d942414ae995d21e9a59dca670e5d271e52289c696730b841184b37847603f402884d0966b03f4028877496671fc440c4b31908e26e611489bb823226ec4dc81f2964b023c36b8b250e452cbe2cf8622963b2c742684b2d8b3e0c64595c4cd07312ca64f586e900652c9e0f1805c936f0bcc4db808a964b13343b88399020a167c59081e304320172591c41d0b092c863ff89c50ad92c7e321869e963b014438280fd0cb210bc1bb4b1b86ee03f40284b1985c2047258bc99b13420d544e7c735136a273c2414b15818e1e7a589c7a716231844055849b103d2c3e33284229377065407889bb06c92c360c3894c9607017c40b8b030be12c2e4c582de9613141c3fb81a50b1a0d244f94b0790361d2a582c41d02b12c0e3408264960329140a94aff922a246448d8a510d5217d407d80da95fb074457dc70502c219643794af991be0c8a57bc897044d2bd6523897312e20aec2dc82630fd61a642378a3d1216243c4a64af38866240410649db93b60e84308881f093602ac3d380bd0e092bc655d87f295df1844382881f017a126c3d380aa95db23ac1e64aeb88fe18a41014ae9817a1c12563cac710ad2b9e1668add02a12b9616880fb0e99271e53086f693ab219c4e389d495c70aa42bc847f0c52080a56aca8512a603bc56a4ae189ae1bda56fc8f111ee277256ec79902cd2b3e489826f15b62b3c3d24adb922626541c5826f0d212b66162885695af1a043f34ad5824e1baa569c2e106952b463cc82d0959f1f9c340884e959b10742214acb8d020622564c55d158f0b140074ac585ae0ef40044ac390ae2b06162884a957f1f9423f4abd81a20aa44e98629082e16a423f83a10a02052c44088ef0fe6277455dc80b038127ce23289f2957323bc47a89dc93d712f44f549bb8e6a26644ce89bb155a188446888d7156d26ee2d683a503ba136412182f313752ade1aa824d136a2ad612182f295672ab43104ab183ba090c1798365061e120c3f4873510762664557c3a509b20d52556c8250b2926d64da812e936f26dc04349d98dba27624e9c09713a5275e39d89d6955716243b94aa981021f42553c53704712a96339839c954711840c14aa185da009254fc8330b492a7615286da9537104409d4a998f1213aa54bc1e70c4d2a561ad809295271f7c2a54a9184a21a32547c3b501cd2a3618080369517201c2ba4a8984f61aba543c3e102192a163af84ae950706f42fb4a818656019a53fc0c10e1929f6223816a94f70b6c0084a79907e16ba53bc2af0dc129d63ca84f694e707dc31a49c38832270a538c141138529be3c789c294db13cc4e14a6b83de270a534c6311385299e4e1833f0a19256e4ad89c294cb11744e14a6382fe270a530c2e91385297e01089c294bb20bc4e14a5b8b42270a52cc2a31385295e36c89c294ab103c4e14a538272270a528c21f138527164e1865b1389293e4e18169138929364e182d91389292e4e1883d138929264e182ad1389291e4e186190a1929164e1834f0a19)) (q (ReplayFast.packedGroup 6 0x330e16286e29983029c11589fe997f10fc0dd8a50997b10fc33e894c924f10fc2108926997710fc09b4cb985c2128c4d14c5185c20a146284cb785c218f4493486d85c2197c4364cb585c205ca659c2e1016932c61708598995f0b841ab488b8a86072c4454cad8a86133a517c4a5036228ba655c4a50e3227fa654c64106be0eea653c6410fca275a42cc7f30ac60c1c0884bd38fe6158c5e98858994b1a043ab89a299471a04006897e99431a043dd8a50993f1a04237894c993b1a040fe892699371a042ad8a3c99331a040a24c978bde28ba64ac5cb145d324e090888a992311444ff4c8f80aa27fa646c0ff1345322e13989a299130f5c4d14c878e0e25fa642c32914a1320e0a38926990313f44934c7f8f3a249a63ec4f9147931ee36f87e898f320443004c7782ea1e7a63ac6d7011d31ce1c482c098e31c2c2174c6f81a20aa2636c35f01d927ce40f89f293a30f944e84a958eca274619689d095932a2c5644b83953e2e0a5a2ca9f16892bfe54a8afe96f72a2c45b899316f52f7e5538bde96fb2a7c5be4b99952a2e6254bca970cfd31ae54b847098d32a7c0264c67953e0a52547ca8f0479319654783a298c72a3c33c4c6194f21f6a62fca9903f1317653d85aa98b729d42164c5994ea1e9262bca750a09315653a86f098a729ec1844c51911a1ada627ca9700312a065408476989b29e43414c4b954e1012624ca9507b1311e5538644988b2a543544c43952a0402620ca9504e930fe54f858a987b2a7c3614c3b94f20cf261cca7900f930de54f83fe986b2a7c40e4c33952e1c72618ca9708a930be54b80cc985b2a5c0bd4c2b95160c5a614ca8b102d309e545819c984b2a2c0224c2394f214ca436c86d071930865538820983f24fc04e4c1d954e142260dcaa7015d306653d8838982f2a7c4184c1594f20372609ca790491304654f8180981f2a7c22f4c0d953e0baa605ca9502b530265538590980f2a2c03d4c0595160cea601ca8b0f913006554874097ff2a7c2d14bfd953e008a5fdca8b09912fe6545860897ef22dc3764bf594ea0fe25f9ca8f0f192fc654781ec95f3291c02f4a099516176a5d1ca7502a12e4644683dd14ba0d1c093848117221adc5d182ba97b7256c5ed49e392b2278a4f0ca9513c12e3e5458b8e97572a2c5d54bad950a2eb25bcc28d16f1271e53f89c696432a545904a4d94f22932521c915148527fe50489fe945f28bc57c49c1954e27025e4ca7917912b564ad8ad4976f255c5db4bef94ba2e425adc8b316b527264e4831a97db2a2c203880300f52fae54a88a9115a0afc50284369367256c52e8bda959f0efc53a896112ba14e456749ed820a1dc43914b37877a134a5e1c9d508fe23f45e1823b02952b8e540868a95772a041d94be3962617cc382818b08ea12b45f18abb0cb207042178ae306ee2cdc0a54ae1948a29fc0df8ae095832b0437a49e993d20adc2af8371084609dc58b89ec95db212c583c2c50c49218654780d290b3147c111838f10b2218442d8b0690b32bb442c4ba98c861a7c18e8ba8939b007c11a89b5824a2d7e0d08b319662028c15b8b5f048626d41c889cd097927ee15b837096271c145898abc9613161c03f845b081a15245b3cb67064a2c224f8c10b10cb21944f889bd13f527364de827690cb2c5c4f84b67806a17cc17f8b6693b7276c2f9847511f6219410e49db93b623e40a54b6796ce276c4e64b67977a08724dfc5ad137e0e9255dcadf043a217c40d8abb13b92fa65f48b6713652fa647b8abb043926ce4ed88f5029527464e889b290df2f1c076835f055208ec4e64bc7978e219642f886510d20c6a55dc85f10ca012a5f3cbe7157621bc42d8be497cf219c4e487f297cb206c4ee4be393ce23f410e4bbd91fa2ef24e4c9c917c602cc3b782ca97c72f8c37d86d501652f8e0008783059527264e48be30002138c1654be38df60a8405949c98166048c1654bc790d221ac5e389c8939b21a443589cc97c32a9c10549d595be070447d88f70af2202c3b289d50fe52f7e51a822d08092f7655087ca97b72a1427f4bd994fe29145da86f7177217243bf87eb08de1da44a64b4b8cea135c5dc4b5f91662d7a5dcca7f148a29d45dc86f0955b145416049bd91b6236446a89bc979f2a043b049d393a6080a5e2ca79039d22f65538405117a164255ec9251246248455e820293d723f44f3821d13d6039446a88d90c462f144f68bcf0c422ab44598b4a978b2f142cf4bd7954e285c5098820949b182c52687cc93e322d44f84bd5915e22a4465842907d12f4e40584b497a32a042584bc7978e1d925e7c9ed11662e925e6c69b103127964f28705162603425e5c60d0e4526de4db824c97930ec45098544976f29fc5db4bc7860e1fca4f8c4bd07220adc05181a1024a08d400f84e90e6e1a24311821d0b3e27c45e2c399084613342af831890b3030c1c787130e9621644d949bd95622db65d28ab293d723f44b989e713d2087415b80e50c46167c1cc84cd0632157c1b8842304ee2c5c4f549bf937e2db24f0c3a5115222b446a88d913c226f429f820f011628d40ad4b1b963613425e1c2a90c52080a5e0c95b150a1baa5dfc96112ba265428e8690956b236c4f08ab504992ef64ed814a93c7256c54280ef0f412b8e492892305522b8c3b2820313aa18a44f187f29383) (ReplayFast.packedGroup 6 0x14644498ab3145a2abc44b8a151929376622b829f1baf2acc5574dd5964227bc6e9cb3905ed30ae63a8b2b1532258c4ae8b4f16ca2c844f684530e362c9c4db895f12ba15dc3908c2a9ba32d4c6824dcf92f62e2459e8457053e22cc5b68b409b9b23ec56f88f113a3216442e886310ce27426e5ca011b81372667b8b8116352b064a88a5f0e4e14ac5f08ac11b51371e4b88d669b8b27d418c8bbd10e227b46ae49bb897a370c4b889ba9b872ef44388bcd179635726e0c429191d2c564bd8971162936fe4588b0e9b7b076c6814dbb9326016c67f4c2f92c6257c6174db988921b146344db7923e247464d4db59a8220d4443888513ae33ac48f891d17ca33cc5784db391662e9425e4db1937a12f26d7c8a1114a368c59a4dad94c6340a6d5c53918a936a61fd8d0c9b4f1dec6814da5910a2d244e94da390ca2e026d0c9211971307e50682c503ea307a6cfc99b18fd36764a681669b37157c45889fb161e2c5c25e4d9984b62aca6cbc1bf0ec632a44794b6796ce2f2c2af8b3306322f8c5958b269b2b2d244e94d9393be2b1c6824d9199ea274a6c7c29315c5363667b89d69b172dac59f4c0d8a3230326c4ca231829361e67b8aea9b0b33ac5754d8399ee275a6c0c94f1aff298c5794d7d906a33c26bdc85d10c635e640d8d0096132f345848bcb18ea2f8a6bbc7331a4d35d657489f29ae728ec6934d7190fe281464749e98abe27a44de8b749adf020c62c4d6d85c632525cbc409172d35ae6af8d631ad226f45994d6992e6359e4588cec9acb2ba45884bd391de2f9c5e9885d10c634026b1c973097a26ee45889ba9ac325f44b98b149abf279c4778bcd16122f2c4f28d5d98ea355258acb3f1629356e4b98c79162b22c458a4c338d0a30ca6accb2f13aa350441a8cf298f334ac46d88d911aa31e459f8cef133226745aa4d2b9a56236c5b54d579a8220d44438d5719e62f4a6abccf713ad34de45488ab1822173460749d9915e22a446583e89a6b221c4428d3513b2274c48e888719ea34d469b49d997a627626aac18b16d212b458e8bc29aa727545e98ca29aa334e455b4d4f93a63504443888519d62bac4ea8bd3165e2d246a6c4ad163934f658d8b2f1a79352e48a89171789352646c88d51a772ec45bf8d39932e2aca5e9c8f91a6d351e4328b81163634d45888ae9176627ac6964d459a82221c4428d451a8e221c48e819309022f4c69c88651a762baa6a3c1f119d62bac4794d459a8222146a18d41106a221c48e80ef19e62f4a479cbd311e6158c2bc811091e723b447989dc9a8733ac4eb4d41955a19dc5d48b1b1a7f27ac69ec4ad170134ee58e8cf69a73221c4f58ab9095a21645c08cf1163619dc41a4d3795e22ae269acc6f15d534ce52d8d089a63296c4a781db03a234be6848ac3178134b667b8aea9557222444389c90bc2068c5554d2b91b223542048b4c93f3274c443888519ee2d2448f891d17ca2bac5784b03916e2a2c5814aab9036012c5554a7992ae29e44fc4bb592ae29fc5da4b9f94fe296c5cf4a9580960f343a587f3060e2a524e8c04b079a1d2c2b1803913a12fde21f8793183d282e50584a50b762fda59dc8df0d020eac59d4d298d0218cc60f4d27941605545fb4d2591be036459d4d2391be091c59d4d2191be022459d4d1f91be150459d4bdf94562f7a5eac61510fe2f52573c95714fe298c4898a4514ea15dc1e8872115ce08325d7ca4514fe0f8c5d74d1d922e29dc1274d1b922e29dc0714d19922e29dc2a34d179512257c30f4a9d953a259c04a4d1595060d12516ca2d150a178a689caa50ef1344649d8a7d0bd12a4e54989690879343e4af8a8909c13436542895b084d342e542895b0f412c2e5518b0a94e729cc48684009a13291453f86f6960329fc5804d07948a29fc3d54af394fe29145794d0594fe29141064d0394fe29142194a8d92c22a344b5863a9a03012c1e6874b0af22a52521ca070956290a57cc8b701f61d6457c4cff916e0ef42548af899fb22dc16281b715f133ee45b86810be22be267cc8b702122be24f8c70502c227c428a85c2955b1c144f88aac963f0af458f831d080527ce15e89f30156126a5a4c14b169214024ecc9d902952ea65d4814a99ef052c11d82a899eb052c1d0841699e7080c32084ef0775275e10186410c52275a678c20309de03b25a0cb41049933be12682ab04b926ee17e80330cca1ba24fdc2fd04ee26ec4fd4ced85fa00cc4dd85b4961f2c3c17e4b15962a0bf24dcc277006626e41b84b5f84ee0e444fd4b33966609da584cb0904d209da5abc10503662d7c5ab4b47820a2d7c5a349b5936a14d40d949cd843a01744e6878701c92cbe10e8b2f01c933ae014850099d30d5404584d90cf52d565aa835496df022c3108b6f0cf52ec65d8808a96632cc424983da96b3177c1ed4b6780ba2d645b34b3f967e1cd2673c735007e01ba672c033072216d25c5c0330e2e1ba2432c865171527fe2fe839313fd338e2fe883699c317f41974cdf893a03244ff4cdd893a069a4d1c0fb0d4e268a4a6c0fb0752253266dc0fb0aa9336607d885492ff0ef40b2897e99af0ef406b894c947b0ef431c8a3c99ab0ef42654cd3877a1b9a668c3bd05cd333e1de8286999b0ef41ae4ccb877a0d82664c2c505aa25fa528c2c500ca2942663c2c5013e28f2662c2c50399))) (q (q (ReplayFast.packedGroup 6 0x2a6c3484c2b93aa23f46c34e2b9c4e38a44ac89131c1e2e2458b89f506322cac4bd8b3d137e02c44598aad11d223ec47b8a5f17b600242dc884b177632747158b1b170214e42568c59031612dc2c783d118ea2c9c5c288a1163e30ac5f64e2b93aa23f46c34bed894e2fb2714c9d511fa22946d18b1b1b0d389e6f58835114e33c46e64e2595a226ca70fcc75137e258c54c85290e3627b45928a9b0a3a2adc4648e1e96db20ac3c08b6c96c32d845ff8ab310562e92711ca69167538862a988cf1056387a70cce191681387e5188c949c2b28c470a4e1d92a614e41dc8c59187a386e56683ce9c3308bc0e28de69c1f371c4598b8912f62cf44ea88fd1c1e361c58d8e191be622946d14e1984de244c5c4897b13aa23f46c38b1b162e23a447d88f712c225744a988a51b46382c0f58adb19160fec68580090b722eec64e853918b1385e51a88cb06ce38562cb8c9497331e8c5cc4e138f46300a708c69704fa2b22707cdeb106a33c44538dcc9be737cc5a04e0d8716322a705cb89162e23ec47b8b8d124e049c6854e0792a22f6a6f9c33507de379a6fcca5b17b537de2a889c09ba32e04256818b18ea2f2c599899b133e375a6e2ca910b1e305c32e8b849c032e04256818b18ea2f2c599899b133e288a702c40b05c62db2474c9d511fa361c58d88e918ea370c58a89d511fa361c58d88b31c0a157c18c8b2b10e238044528de301de353c5e58b33133e266c6e28b6b1baa06a46f58aeb19d620d40f88cf31ba22ab458f8a5b12b237c46fb89bb0f5a13547048b670aee0f445c78721185e37e2474c18b095a2e026e7ca2309aa37e2511c40b05c6375a6fccc1717fe14642a98dd69ba3220c4408dd1179228046fc4e09910622040d48dfb1bfe068a6fbce01028622946f14d5d8abe0c645de8871170a3572702ce0509aa38046e388a51bed3816702897b17122cf44df87ad0ff622cc5a08e011b8a37ac41a89d511fa382407783bf1b0e33cc6e38b1b1b46288c6e78c1717fe28b42a988e916d93826702897b17122cf44df87ad035222cc5a08e011b8a37ac41a89d51c12050c5758cf31b8e33ac6f98e07182222445e44e0993aa23f46c38b1b114a368a703cb89116625ec59e8b410aa62e942058ab29c0b25ec5c48b3d137e1eb458b89f5063222cc5a08e011b8a37ac4ea88fb11ee13d40f880eb032637946e38aeb18fe2c6c6758bbb1702368c2568dcf031631d448989531be62a442338ba301062e126f9cc1717fe14646f94e03974e3062700caed114e37326f1c8651bc537c665d8df117012bb66f5883519e137465138c14958734345618dbc971f37445c74b539a0a2d4c5044a8195da2a026ffca011bfb21fc6e04dfb82922f226fcc149034537ce5598553174937de0a18da31636379266cc92116662e046f8cbcb095a31d40c54dc59b8a37ac41a8cf11be2229466c8df71bd620d46788df1114a050c4328df29bef13544dd492f81de353a66cc9d511fa361c58d88b31bd620d44bd89bd162e2cf45c089f5168233646d184ad06322acc0f88143031623446798c75156e2f2c5998dc7019624bc4f64df581062e8a6f9c9d511fa361c5c08b1a96ef2ddc5904df19b8a04b46e64def8da205f46eb4cbb937a2c5c5994deb91fa2ab45d449ef98ea2ccc5e54dc59b8a23f45568ba9106a33c44538dcc985f102c171871f1a752fd644a8bf49a3730bc68d4dd59b862c544bd89bf1a562cf45c08b89095a062c63a8bcb166637a64cd899f172d371645988fd1b8a25ec59e8aad17522c5c4fa8319137a27546f48ab71baa2c6c5c084ad031631d45e58b33114a368c0f881431bba371c06589ed125f244c63a8bcb13ea0c645958a9911f6258c47b895d0a3a2c8439883ad05ee332c4938b39177e24a449783d113de2c9c14e8b589bab275447e8d869bd325ec6e28b3d16822c5c4de88d11566229466c8b1b13aa23f46c34cd991fa2ab45d489f506322a644ea88fb11ee2e046d184ad01de07c40a1818b1906377463a8cd917962ccc6e380cb105201cc4f68b59136e29b43938a5f0a562f826e2cdc51712157c18c8b2b10e237a44b28dd51bd22a6c4b280ef1bd62e246e18b151bc62ccc43288ab1a561eb43358bfc9bd72f2c63a88711aaa2ef26eacd4f1bca2ccc58d8bcb18ea062c2568b809b8b26ec0a18de5163622946d14d5986ce28e464a4893912633ac5754ded913a2e0459a4de99712157c18c8b2b153221c44b1895d1bd2062c63a8bcb1bda24844948193125e356406588291b8a37545ac4ded9bd2062c63a8bcb1712157c18c8b2b1b862c544598b6b10e2353c599899b133e2e5c47e8de9031631d45e58b890abe0c6459588711a9e2ccc5568ba9133e266c4b38de31b862c544598b6b153227544b1895d11e22bac6758ded1bd2062c63a8de5163623446f581f1114a368a6f6cab3155e37b443281f11bba032c414807313da2d6465d8bb09bdb267c4cd8553112537ae47e8bcb1712157c18c8b2b10e2353c5998aad1752266c4b38dc3162a22cc5b58a9913aa258c4ae88f11bba032c414807313da2d645bf8cbb96420eb417b8cbb167230bc4f7823f1a3137a62568de29bcf377c55b4de593aa23f46c34de393aa23f45c08b1b1b0d37865bf8bb11bbf23445594ddd906a33ca6edc3d1175615dc4508b1e912737643d687fb17fa) (ReplayFast.packedGroup 6 0x265c6744c4992a63122726cb811c972c6c6964e49963a361a71fcb3514aa38fa723cda5123e24746bd89dc9c8b135c68e4e4394b6254448f891d024e35ec5e089dd0012135c5b18d1c97d70afc5f58cc100b139065b08b3315de2af271fc1bf0cea244c4a98ae116962b640078729174609bc62e4e038e52212c7018bc096ab265466b4ac792260f442bb8ac7174531ee50f82b918c1347652d8d1c9c1b208c7064ab1937e10241878b3d156231ec4cc899d11ae2d5271ecb0519f12dce2048b729a3b34746994d8f927e24ec6c74e3b9a12347612b8d0295c70f4452d857717692aee55d8ae3011a3472624c1bf14b62d2a621cc430dfe312271cca1f084a3182719c1f11c66315271bc91304de13d44ef4e35922607c47078e33977629740048bc09c1f0f444ef4af99326143c57c49638ae6258a506c95114ba07442b98bc117422f12694ca0d1a5138be06f81d310d935966b28dc29a332bbc6e14dd1957e359467a4a79929e2f663b184d7138d376e3b189c69b3f0afc64749fd931e262464f4a9590362a525c9c2931725258e14c8ae2972724fc49d8b929c6315f45ee4b9f91de1d8c5cf4e09987a096461f4e0d849621b270ec5391226254c1378c59159a0f3c70e8e0d186d37ae6798bd31b19370e4e98c6f19ea2bac5e94bb994c22ee2474c5f912a629845a54d7b9af62bc2479cd7b11e52d865778d349c4f350441a8cf29c27199c7094aed95da229c6e64d71801635c25e1c687119b23346934c2b916630aa609c3cf18cd2b1629c895914b615dc56a8ac518ad30ae6158c13155a2f0c4508b1f14b6389c5b0895911d214e456a80091776244c62c4e2796c2389c6e183d11779370e5488c1316c2370c58a8b6b1c4e37ac41a89d51c1237c46ea888719b2200c058826f137638c46798adb8f8e2b6a718cb6118262f0c5568c2b12b223a4489853917de00245dd8e3118a938264ea88fd1636361a5d5c6b11a092b265c68d209ae723346b94c139c4e304c6f28b1b1be22b2426a89ba959337945568ac91c4e304c3928d5d0c2a2ef45488c2b16c225644748577175600245dd8e089757389c6098de51636370c58a8615177a30ac5b0895914b62a442bb8b8f0e4223a43928d5d17562dac6ea8bdb17822eb455483ef1bc2258c04189fc9593228458f49fd9776315a5d5c27d0d2e2eac1b68acd1c13020c62b4add92b226cc13e8adc9827370c58a8b6b1826375458d8de490e3154c518882b145d2b6e6018c0708521aac0d14c1398562d844ac8e2711d237ac4ea8c131bca2ab456d891315d633ac43880091776277c7188ddd1c1227f45de487196c2389c6e18b1516d6304c4ea8deb0abe0c6459588711a9e379458d89131c022b6c55687ad185625644748ac916c2389c6e18b1516d6304c6f28913155a2b6c3d68c2b12b223a447d88f714ba38c45e08bad13be213c0078bbb193a2d3c6cf8be31b9e31d454c8ddb1856228458f8a5b0f5a2d844ac8a751b862c545b5895b1c4e157c18c88e91bd620d44ea8e091b9e33cc54c84531c6227b45ec8a41104e29e26edcddb17792b266ee8e09177a27f45648a9917fe305c2a985191ba127f62bb88a1163d2b6e7138de51636157c18c8b2b10e2353c4ea8deb18261be43d6864716c2370c58a8b6b0b1e0f446ae8bbd1c022bac6758221182e2ff42a9879b1ba2011c57b859b17e538a65298e289c131f1c7044c139c4e379458d8df113762ab46158b6112b2370c58a8b6b11d237ac4ea896112ba244c1378c13001216e45c68bbb19960f3c4ef8adb13fa2aa42be83351c6237846ee8c4f177a15dc68c49fd84de23a447d88f71c3e3272609ce271bca370c58a8b6104de244c2af8319165621c46a78aad185625645b588e918262aa42be833507de37844fe8b1b1c4e2ab41648c2b12b223a452e8bc103a22e044f884ad1442062c63a8bcb166625944b38e3113be213c0078acd15962d3c1e78e2f1c1e2df451a8bbd15321f7462549fd93fa30ac4ac88e917762d8c66a8c5913be38cc615895911d225dc4b88a5b0aee2f045ee88271a0538ce4508b1e93fb258c5e08a5b1a31304e5568c2b16c225644748bdb14b6228458f4c4f94560b240d487dd0666312c50b8c14953b30dc54e8c669a33228458f49638b26126403a84e713aa37ac6ee8a2b1bca2c6c16481a91856389c2af895f11f625dc4b188f711e2074463f89f11a32344c4b2896717c6313c5be8c7515322f2c5ac884913fa304a718c6b111422c7a717c55f0632258c4ae8bcb13da2ccc0cc89651641237620582e311b938b62948781182d2fb619a83ef172d33664448cd89b8b165c55b4b6195da229c6e64b45968a27b251cca39145d2ee63588bb89c3f25944b38c66910f221c66c4c2b914a378a707c95f12ba383a563cac71a112a761cb8a9c969b10240be86d116992d161898b449c5715dc5644e0f8d2e309a5dec55f06322cac5de8871164e35526a8cb41053e115c6a84e2983a22f02713c97b17122cf44598e271c52379c4db8e0f137e1be45a084d51c422e945bc8ab29bcf2d0429584c31bcd38a645289d511fa368c58d8d869c4f383c26a8e0f12f62e2459e89bf0f5a2c5c4fa831911662d04474896112ba389c4898e2912b238ac4db8e2116da2e9455b8ab3132a30ac58d8b811c1612b40f583ad031631d470f8b611b8a)) (q (ReplayFast.packedGroup 6 0x2c6c46c8ab3123e24747268d7b13ba34d446a88af115222ac7208aad175220d443f885b137a225c44d889f11462cd45d98e4f1bd6280471f812714b6247c48e8d7b13ba135c1a38bcb179a0c641f18e451c8617241638ad914f624a43498b1910da38bc4258d8b0f8a2a243428b851a1a1ddc5518b5915522fcc4148c1719c608da71fcb271cdf07642148cc10ba20fa26c5cd8b16522abc4c9850f003a39a65378cfa9b1739a46c54d2f824e03bc6974e6d832623a26c5c8b31b1531ce42f8b691b862ba45884e639cc6240e4818e49179631d45f489db17ca31cc6bd4e3592b238d2664c9551991398e2af83191656217c59784ad10fe216c73185671cda39047268b691cde38fc45388f30bf2244c5138abd16222e044a9867516de23a462a8b35001e059c4fb8ad111a638fc42d8e6d0abe0c64595885f165e12b47268e6f114e23cc2fc8e41144e2af45c086751226254c5b78c5502ce2b444748b3512ce25947338909136622745d948d3964e37045038a0f1426234c57d889d176629745e08bc5150629dc4028bd1027e2d625b7c55f06322cac42f8b2f095a39b4726885b114e23cc7208e3f03e222945d94a278abe0c645958d4f166538fe736855f06322cac42f8b2f095a39347378e4116d2398c71f8913144e398c2af83191656217c5978e6d1c822da471f8913095a39347378b6f12ae06fc6a78b3313422e0458d8d830cea135c6ff8891164d289e5138957037e354c4d08b811636360c33a84d71bfe31547328b269aa7157c18c8b2b1a9e2cca513c9131c9a39bc43f885d0352157c18c8b2b144e2cac6a74a27966625944b4896b13422af45c08b1b166a360c4a98675144e28046ff8d71191e2c9c54384b307a2383c2e0884f15ae2b2c3488b2513262a646a98c4d14ee3832448c3d111212dbe53d84ad1c9a39bc72081a90abe0c645958b6f095a217c69a892f17022ecc44e8b3496df2ccc4b2896712d22af45c08b1b166a360c5138a011bfe35c46308b6f182a2c9c53b8b59153230cc6e98b249c7f216c2568e4d1cde39040d4855f06322cac4798e3f095a393442d88f31cde39040d4855f06322cac53d89ff157a2c445c08b1b1b0628046ff8b2719de227c71c889b11462cd457d8e03176527fe2af83191656353c5994e3f9c7e2ccc55e8b1117022c6c6c18a011bfe2c9c677844d113e38e44518b3515f62ecc1f18d309c7f2cac6a74e0389ae07447014ca3905a1e146514cef93a62c745a44e71875a2c8c61c4c5d891632465368c409cdb2f2c63a885f16d23592731ce63120639245e58c7517d2276c6398c259af62f926f6ca7f1bd934be4a981bf09ae296c6974e638abe0c645958d4f1cc5242633a891312a617e462a816719b6003c5a789f7159a26844cd83d1180215645bd8a4d190e24242728c249cc7398c7368c751796157c18c8b2b10be2cbc2568e4d1cde32445e58b330abe0c64595885f165e39042568c5d12262e0455e8c4911422cd262ec8a51765399e2fc8697015a30d470d8e66938b27146904c919cda31d45e5855f06322cac42f8b2f1c82398c64881f1114a2eca648ce6d18ea2f2c2af83191656217c59784ad1c9a39bc53d8e411cc6353c5998abd1166274c5888b8116362d246c18a0119222f2c4d08e6f157a12b45c0867512a6244c720885d09660f445d1884f001e2eec56c80d518ba050c5d9889d166a135c58081351ce1317655e8c5d1c8a228459a4c9196ce398426f8e3915f6324467781431766227471f4c91940210a443f8c910f8e0d3446e89fe9ce300746a94e6f8abe0c645958d4f1666248c492898b9af62772448cba31ccb003c5668ad9160204d47324e61940221fc73049ff940227fc26f82371792224460b498f931e262c0384e6d90be2da46b24d8b9b162e2a664ca5b199139ae33a8ba29cd325bc5944e678cea315a701ca5b1a3a2b647014e639cc631d45e58e670abe0c64595885f165e12b4726885b114e23ca733ce491207240c41a4beb97d627b25cdcc7513da2cac5cd8b269cc72fa44ed8c731af6398c5f24e65803a321a5d7cb63175e2bcc00e897e99932f04004884b16c62ebc579801d199131ce0c584ad18e62ea46e8883516d233c45e34e6390be2da46e18ae91621398621489fe991b172456c89fd19192dce42f8b691ba126c60c983dd12a601241a38a6111d2135c5708943058e2c6462889b10981234e52b857317892ac655888d316e5397e48387c4937b26f458b8b33179631d40c584ad17022c6c4378b6915d22c4467a89d292e7255c0778a5b17592c1e52d8af292c7064c6a74a49844a3652481caad175128360e98951157a2c444b5896715f62834714890300122cdc6314a0d92a22af45888afb15fa38a4506884b14922c1c4b14b9d9a8220d46744d4f9a9e35046be8bc695772bec57e8caf173a2aea4bcc979127625cc0048b8d16c633541e78d031c6338c470f4e5d818a361272dcceb15d5396649c893d14ce395e4ca8c9e9cab28ac5b7cc150f6a3182677c99f13362e5c5e68b8b13422cfc4598b6a91b7236c5b78cee97d728145f54e5389ae34225d0c3dd17de2e845264e5189023692727cb9f1a9d39262af8319165633a45998923124a2f946bd8cf11c922f1c59784ac9af735ec4338af099d327e458d8b81095a2cbc6788bc696df102446c88d516de) (q (ReplayFast.packedGroup 6 0x12f45ca8b0f116625bc4c98b3f16d62ec4535882d1c7a3602720ccfd1a45240e67d84309a7b33f404c486990d234f4696486f90ca2ba45c08bb3163621bc5974c7198e222d45b44c738abe0c6463989031c822cac5e98cbb1c4e258c6b089eb095a2e0469a893b1226357c6a389530a722ee444e8b349ab729046504d5f927225f449d893d134d32ee5e989eb095a2e046b08cbb1a8e223c6af8d5b0f5a23bc4f289e71aaa31d45e58d3512fa24ec49e8b2b122634dc4f584ad170234d4447893912fa24ec49e89530a72227459a85771b3a24aa69bcb27113a2cd44ab8d371ad614e44f785c1109e2c6472c8de9194934de1a687c71a6d2b365668c129b3b36742e08b191bd232e265dc93912fa24ec49e89a69ac32cac6a74de98092070a68cc3b91c1136764ca8a67122636744954e4198e6279c720892116662f2c63a8b6915d22c446e14e4198e627ac7208d191766279c5b48c7517962ccc6f487ad1612358465d88b316d6267c4cd896912ca39346a08b1b0cee240c5e9893b0abe0c6471b8903122631cc4f58e411a322ecc4f38b6918ea2f2c5998de91612358465d88b316d6267c4cd896912ca39346a08b1b0cee2f4c49d855f06322a2c13e83d11aea37b455e4d759aea255c5308bb7176a2b1c2e48a7b09ea2b2c6b18b9b0786224c2338083170938de5b3889d1aea255c5db86b10b922b64565800f1c6e358c1a68dd91b0a224c57583c30aa633ac4f68aaf14822acc28c8c171c5a2a646488de09bdb27ac2568dec9a33393452e890312b207c44ad8c73127224ec49e8913114235d45db86b1176a17243b48c9e9b0b08946c24d59919e3562720cc731c822f2c63a8d189c9b39344908b33179631d463989e716d22ba45888dc293df244c1df826f18b12c361a687c7179221d4603492b87a2244c707892b174539366a08b1b0cee31cc5e98ddd120639346a08b1b0cee31cc58489e70abe0c646f48b0d16d231d45e58cbb166627bc48981a912d225944f58dfb1516370c5888b1b0cee255c4f584ad127e24ec4778a5b1a3a2b8c2e482c714f6050c5658d631576287c5928bc9182a0ae45008ce89bf722945d949ef96ce27ac4f78dff19d235844598b6b133e266c16480b10352255c5e98a5b1bf629ec72e8d6304de25e45ed8aa90afa378430a880314560ccc6038c4b10ea285c6264dfb94b637fc6748d6111662dac4cf899b12ae2f4c6fd8d63028609bc4bc8bdb155215f46278de093df22945d94b0d9b862ba45884b259532032c5924e5b8e2a396a6fdc1a90f8e37ec6758aea934f14e44a9891312b6049c4d381c30ed22c6458649a78a72049c077895912b6248462c85c1109e059c58c8c9f15a213044f189ab134e32926bacd4118e6279c59a8d75157a27bc5b44d1993ce2da468c4e4d9a82393463a8bcb16662af44508b349c9b31cc4f38b691a3133a65e98ce919d62baa674c881110617826a0cc7313d612b45c04de998e62c246b089e711662dac6f48b33179631d45b48d18920731cc4f584ad11ea23bc4ee88f917022c6c33b8d7d114e2742639c55f06322cac639899f1206390459988891a8234d441a8ce910be2cbc2568e4d17022c6c7238cef115e23cc1cf89130092254c4d8855f06322cac639899f12062ccc6a0883519d2280442f8e4116d221fc66f855f06322cac639899f12062ccc6a0883519d2398442f8b2f095a393444488af11e6244c5c08d351636391c677839f1c8226742598c5b1716397c59a889d1765337e593842919be203c5ea49b19aae17e44d88e33166a22745d94e618abe0c645958c73133e240c5998d41106a33a442f8b2f1c8233bc2568e4d111222bc47980ef17662e0458d81931aae34d44a989131c8e0e7c5b48bcd133a398459384b3113a392459a4e61940221fc6e58e6118f2137c6c44c5b92260f4462d48af98e6267c4818b330abe0c645958d41106a33a442f8b2f1c8222bc6738c73133e240c599855f06322cac6a0883519d2217c59784ad170234d463b889f166922be4518bb299cf31cc4cf89031666157c18c8b2b1a8220d4674885f165e39046738c73133e240c59988890abe0c645958d41106a33a442f8b2f095a39345c08b1b1c8e33bc69a83471c822da443f88af115239446ab8a01113e2cd47318b27112e39ba673c8a3176531de6778c73133e240c59988890abe0c645958d41106a33a442f8b2f095a39345c08b1b1c8e39045b48c7510fe26745e68c7719ce1afc6648a5b12aa2c9c5d681d9001216e44258b6313ee2bcc5508ca311b6355c1ee8763178a29345208a9917d5236e214887f1402372c65588db051e0ccc6014b8b92ae19d426b8e6518a933be481855f06322cac639899f1666350441a8ce910be2cbc256888519dd362653d83bf1b121f1c5c54e5f81de254402483470b82059c58c8ad113c626b44d58e5f18a12a067148a531501240e4818bcb18ea217c5b48d649c93135c4484e63929e135c1fd8e4514b60b1c56c8b1910961f144d58d0c98e731cc7318c75179639246a088349cc7398c48e891f18e62f946bd8aad175220d46788bc716d23742639ce630abe0c64595885f165e12b46398c751796393442d89bd11e624845998b81123e24746bd89dd1a6a39044508b351a5e22945d949bd9cc6157c18c8b2b10be2cbc256892118e631d45e58b331702) (ReplayFast.packedGroup 6 0x2e042568b2f1656261454c8b6b12c60b244cf899b0a1e357c04c8cc71bc234dc67283f116f62cc2663c3c914d633f269ecb1518e62c5c25e88b1161e264c6a188b3170212b45b588b5133e266c550856f100637844e68a6b0a1e34f251dca3b118e1bbc4b5c0e11a4d350e58a8b1718e622cc45a8b81095a2cbc5b589630df212f44cf899b0b1e09bc1e889b519ca27345118d35900634026bdcb15162e31cc45988b5170212b45978b2b130a2a645b58963059212f44cf899b1af62c544598b6b133e266c69a8b15162e31cc459899b133e2dac5118d43116a2e042568b2f1656261454c896301622dd4492892309161db44e68b31080e25ac663881b1006041c2148bfa92d7258c37c80b1162e12f44b589670132075c6af8993161e05340708af717f62a8c54481b5151e26d269acd371bc135ee67285d7062607246f089cd16621f745bdc09b138236062cb8d809a6f2c544598d3716d5350e58a8913162e31cc45988b5170212b45978b2b130a2a645b589630df21eb40588b75097a267c4cd896b12ce24944918a8700b6040c58789cd118e35dc0708de11a4e175c07a876d146e33945988aaf1446101c5598af717f602fc55180471512305c4da8d43151e331c0eb4d3d9a7a357a566c96712ca2b3447f4b4b939a2eca6ceca611a0926164c28b1718e612f46ce891311622c3c5a58b7b168e35ec4c28b7b168e258c6b8881a9af72c544c98b1718e622cc5b589630df222d45ba899f133625ac4b289251246326c4ee8cc70bca35ec04c8d351ac21a446ac8b1b0a1e2abc5c08ab3095a0a344e688030c2a2bda5bdcb7b162a367458b8c7311662dac25e8abd1622267c4cd8aa9144637bc672886f12b22dda5bdcbe31b3a31cc58b84bd11622c3c4c28b4b124a22d459784ad17022c6c6b0886312462bc44ee8b7b164e18546398b171b3a12f44c288b5165e24ac49284ad17022c6c6b0886312462bc45f28d7112c524ae55e8b111256249445a8b2f095a2e0458d8d6110c6248c57889dd16962f8c55e86751ad600c440189e5166935ae49288b5165e12b45c08b1b1ac2218c4918af113ba19d44a989630df22f8c63a8abd162225ac4b38d0115ee2d5c55188a5114221844378b350256297c5828ae09257339444d88a510de15f45bb4b7b89662dea4f2cae7164d2d2e58a8913162e31cc4598b6b12c61be425e8be318ea267c4cd8a9104de0f442c78ce514462d2c59388031a022bdc5ab828d1ab2375a5a5cb151336267c4598b6b1446258c37c88b5157a2d1c4da8d010062200c4e684ad17022cd4531892516363584431892315e227740df89571336267c51189630f5a35641e18aaf15662d2c32e8a7b17f928362bb8d049a6b2c5458b88b316d612f44cf899b12ce25945548a231a69250e4a184c09bdf267c4cd8dee96ef259c4b281431aaa2b9461f4d9d962a267c4cd8b1718e622cc5b58de1130a22d45ba89251246367458a8913133e266c58b8c7311662dac6f0898512c60b2437c88b516ea12f45f18c75157a2c444b5896510362ddc40d896305a635da5bbcb0f0ade264c5bb8a0d162a267c4cd8b1711662dac6f089630df212f44f28ad70bca18b466d899f1336259c4b28c6916fa2d724f2c9e519c92836348850f119634dc6728a0d162a31cc58b84bd11662dac69b8ce512c61be445a8b13157a2de430a89cd114a22842568bb31702050c6248b34941b2acc55785971462385c64a8b4702e22cbc5938af7095a37fc45f8581114a37246108b5710de275c50c8a21028628326cecc9b13ba17946bd8d6116362e042568b2f168e2c5469f8b1711662dac4b182c9097a15bc5bb8d9d162e12f44b3896515521c7c69a4d9d97be34dc6ee8ce509ea30d269bc9630df2267c4cd89e589aa38845bc8dd69a6b31a46724d81955e13745594b77962a2c5c4598b6b12c61be425e899f13362a441378b7919ca2acc7108aae9a87206c58b88b516ea29ec6a18b77162e258c45a8b75124203144e98b4916362e042568dff13992dde6c18b1b1702368c25689cd18922dda6a1c1131a8523fe62c88ff13bd30d64b3896504de30d25bbcaad12c62c5c5ba88a1163e37fc6c1498591622612466c14d1199261658b8c73097a2c3c4c2896912ca016c4c98b771abd261658a8c73162e12f44c28ce5161e270c4598b6b12c61be445a8b75157a267c4cd896912ca24944918a9100b6163c5908731144628f46dd8aa115ee340414689b511422acc5978aaf095a38845c08d81166936666cc8aae9a8734fc49082251a8526161378c73162e12f4587898500b6270c58b8b7512d2259c4b2892512462c843988acb177628f467f85e51292252c5be8675174606fc69a498598e62c5c25e8b0f12d225944c0898516421cc46658d5f92d6259448986909a6b228455e8b35114a368a6b0cb1716ea361a4b1cb15133e266c5cb88b316d535de4638a331aed340629d88678b022bda6aaca5f0afa2f6a5b0ca6b0bae36ec2e38c1a9b5325446d448f397ce23ca5cacabf10de2c4467a4b3f96be2cf425e4b15861e12f44588bcd162a31cc59f896f161d2cfe5e68b1518e62cfc5ca4b099a7e35f25d4c8351a7f19dc58d8d3f155a2ea25e6cbcd179631d458488b51aaa2d82431c86310ba206c4338d009c4f2dd44be8b3c96eb23f45ba8c7299772fa44ed8c249b03))))) (q (q (q (ReplayFast.packedGroup 6 0x228458b4be597ca2cfa69fcd3f1b09397669f8e5c991b2f946464d7d9a7e35f270ecbe51c3936c64c98d9a9bbb34fc6ee49b997ca157c4dc8db119c927ee5f289fa962b34ac58a492797ca249a63fcbe518fd32de5f28cb699d734fc6754b1f955a2c7a640cbe51901268e5f289a299132f946444c8b97ca322a652cbe51949320e5f28c8297532ea46784c9d97ca32725afcbe516bd33ce5d48cf296d72dac58a4b3397ca2cca4facbe513e9267e4ea88fd1a59223e4ea88fd1a59392e4ea88fd1856044c6d18e4a962f2ab458f8de49cb734fc6158e5b13a92f965568be5185629ec6f28b1717122bb44af895d111e267c4cd8bcd15222484550861509aa00c45b389bb163e15dc5048957171e02845a18a6314b6336c24c8b5d1c3d24865568d3f17ca27544908ddd15da37944508b1f12ae2f345488c2b14f62c5c5c4888f0c2a13545b389bb12263842490cb15155a34fc4908be515da37944508b1f12ae2f345488b171712157c18c88b316d630ac53d89d512c60b245f18c75111e267c4cd896712ca39744dd8d931bc6296c30a8b670aee2e3c3908de11b022f7c5a24d939a7e2f9461589d51242396a6b9c84d1ae52f365568be51bca2f344508b1e979b2c5c5f28aed179a364c69f8be5179a24845768957148a30ac53d89d51cba36146ee8de3176e2984358895b122617245b18bb9176a00243b48a9f1781364e4dd826f1b262f945768957185629ec4bb897114b635540048ad116c633543a68d031a3a38c26aacb151a7e296c5f28aed12ae379458d8b1711662dac6158a7b17122754447899f133635ec6aa8e29155237844f88a2112262ed457186b116ce377440183331179364e4528de2953f1dfc64f4bcd979a2f9452d88a51bc52f365e68be5162e2a7c4dd8de51636076c4f88d93162a2f94576891312ae2c5c5c4855f063222cc5b58c2b14f625dc4b8896305922f8c63a899f13362a841bd89df001e2eec6628499186a387c54c8797155237845ee8a2118960c4c51a89ec9b272bb44898957185629ec5c4888f1b2615dc5b38e1509320f3c5dd8b8d18b2209c5e088a51bc5385658a8be5100622cc5b58c2b14f62bb44b180b1133e266c61a8e1f15321e5c6018de112c61be44cf899b119621143318b79156638545574d9397ca2bb44ab8c2b14f6364a54fcd3f17ca2f344908aed12ae30ac53d89d511e2267c4cd8967153e39746c28ddd1bc62984358891303b6277c2e0800f02ce32bc59c89f715b22b4466d8d05136630042b2849f1a3629325e6cbcd162a2f946f28b1b162e22cc5b58b8915da25c44b186f9111e09bc2c783d1165235745b38e011a692f965f284ad17022c6c6b08abd114e23ca584c7911aa924962878cfa97cb2c5469f8abd114e2f9443f89251612248c42e885913ba23cc58b88b5165e271c5228c7311662dac4b184bd133e266c6b88b471a8637846e08b151a7e267c4cd8b1718e622cc5b58d431bc222d45978963157a229c5f28d71168e23cc59581a9097a24844b483130e86131c6728ddd166239745008e5492d334fc4e389251612248c55e88a717ca217442c89dd116a2cbc4b18d71168e21fc479896912ca281c58b8c73116a2cbc4b18abd114e2f946b88b47138e12f44b48965150e0b4c5908b0f0e6200744e18dba940f323c5008ddd14c2281c4e38b1716ea26844a78bae940f1cc410c8b209b8327342148dff1b82377450b8a07141e284c53087631b322f0c58789c3164626126cccb15162e22cc5b584bd033236646724949938636ea6a1cd3f162e22d45978963157a229c5f28d71168e21fc4928b091246217442c89dd11e6271c6398b75097a26844b4896514c6350c4a48d3f14c621fc522896312d225944918dff1b8237745038a0f0ec603d45918c4092932734245872112921c8424583e314c625a44b28a411ce231744838d070e6125266ee8a01191e2a1c1698b21161e1cc45d7894919fd341e5b18d0696471cc41d68b63164630e448385731bb62fdc4a38cbe9b03267c4cd8d80938f2ab455e88a1163e358445388f29627232470a4d9985f6366429488bc95e307446864e7194ca25a44b28a411ce231724c2c96912ca281c5028c41168d350e4b18b17097a29b45358b47161e28140b18c8e9207240c60d4be596122494491881b13a22f926ccc99f13361e044158dd6917b258c164899f133622f44e08a311b31356e4e18d5a957b2af46a1898511422cd24c2cc73162e12f44c28ce5124a350c58d8d6110c6248c57889dd037e255c5f28963116a2dd458989a1122609bc33a84d711222e8c0078ad91a66271c6c188a51bfe2d2a4c2cb15124a350c58d8d6110c6248c57889dd037e2f944c28a99162e22cc5b58963116a2dd458989a1124221fc6e78a7b1492244c62488e917162ecc6c18dcb1399373e4cd899f12c61eb458b8b751242373c6ca4d7b82862f6a6a1cb15162e31cc45988b5170212b4597898515322dac4b186f9016212f44cf899b1226350c6bd8b4711622c3c4c98d3d1abe273469b8de116f622d45c084ad1abe18544e64b7b96f62c5458b88b316d612f44cf899b12462aa45118def19ca368c4ad895902862b3457a8d5496f72bdc46087a317f534de4b182c9133e266c70b8aaf1566331e26e825b1381357e58a8d3d18e62c5c25e88b1161e264c6a188b3116a) (ReplayFast.packedGroup 6 0x35be4a98d6e9ab7291c6ad4ac792ae2b1a5d0c4811741383e4898e0e9773255c5dc4add83e22b726bdc9591af5331e2b78cc69c6b09f471a4e45929e391252bca571725369e4a78da69adb23246b64ae192ae2b826fcc9551bf134764aa8d1c9c5325447144d45950a3512699c9551a6535e65f38d789b3722cc5af8d9b097a25bc4e74b899b862e0459a4c73926631ca6dec94f14aa36f25ccc367173124ce4598933171227d418c8b2b1bca24cc4cf89bb15da2c5c4a7897b159e14e44f785c102ce36845688973114a378a6f2cde51a9e2c6c5998bcb18ea062c2568b80933f2bb44998b8916d6267c58b8c2b14f627544ab84d5111e24cc5c489f506322cac4528de31cb637946a78b1b16662f2c63a818b095a2e02447c88f1cba2c6c6ea88871c9602c46798a5b15aa00245dd8dab0aee2ef44018ada9cb7396c58b493392662c6c6f2493392662e04256818b18ea37c447e8d35162e253c55880b112f62cf44fa8319165630ac53d88fb11ee37cc7058df9001216e44258b63193a27dc6ce8d19164e185461e8a99033236146014933914a368a61ec3cf162e29846158a7b12f6382461e83b912660bbc3b48c8b138a30ea72dc94f0d6238ca47ecd35162e253c4ea897b167a30ac53d88fb11ee23f46f28b1b190637745688e5b1c3923f647e8ba9114e373247ecd3512f62c5c4a78acf0a7227bc2e08da102ce2b444b988a513aa23f46d18b1b1b0d34d658b894f12f62cf45a08c2b14f634d46e38e051bca2c6c5c084ad03162e0c69a8dc71bca2c6c58b894f13aa30ac53d88fb11ee298469f8b1711f62b7c4788bb70d62229c5d489d0976f379458d88fb15be23c45db8b17129e38cc4528da2976f229c5d489d09a7f2bb46408c83193a34fc48986b115b22b444278da318aa2edc4138bc09707392c52d8e5d024e2f040048bbb170631d458b894f13ea0c645958c2b14f6244c29c8dab0aee3164593858f100621e45c24b83970634aa72ecc2b13aa39746ee4d359be22c6c6f24dab922636aa719c127122614e4719487995621be46804d9d962e27d418c8b2b1542200c6ce8809164d38766d18df31bf1392e4ea8e4b19e533664048d9c933f2ea44cf88a71b99267e4ea899f1636336470e887904de371c2c78d3490f30f4470ecb1712ae267c58d88b313aa33645c48b81095a062c4bd8b3d16822dac6ea89f506322cac70e8879164e15dc55689b712be2acc5d28a311176267c58d88b313aa33645c4897b167a2d044af8ab3174a27d418c8b2b170212b40c58879164e2ab42cb89b6917722ec54c899f163622cc4ea8b81095a062c63a8bcb16d637541648b1713ea0c6434b831307e233cc4f68b5914562f7c6048aa10c5e2e3c52a89f0917738846e3495f93ea0c644cf8b1b1166275466c8b89170212b40c58c7512be2e144bd8b3d1c3a2cac43c8b27155a26dc58b85771532255c45d8bcb16d637541648c2b14f62b144cf8b1b116625ec4ea8cd917122cf45a08b6b1baa0b2437c8b1716da25845c78aa11382239c4ae4ac59b8e1a5c18983f119e627b45ac8a2b158a28d42a88865026630224aec53b15ed25864ea8b1714b629847258cf292bf267c58d88b312f6275466c8b89167a38744fa831916562e04256818b10f22c9c55689b7162e15dc54c8957117631d45e58b4116d637541648c2b14f6257c4b0895d0fa6315c2e0800f15a62d3c6318a0901d21f8c12a8aa11b8e2acc5ac8b6d1bed21e670e8b1712ae22ec5228c2b14f6257c4bd8961151621e43e9891318b21704427800f02ce2b4c56b8cc318c6319407487e304aa32945338995177e253462f81df177121e670e8a8b162e255c45d897b13aa267c58d8cd917122cf44598d3510f2371c4db8acf1b8a2fc270ecb1712ae22ec4cf8b1b116627545c084ad031631d45e58b6b1baa02c44fa8319165630ac53d895f12c238746798a610d62244c71589df164e17040078ad313ee2b646118a4d1b3a290413c893312622a844f68b5918c604c45c281b50f4606145fd4e1d92f627544cf8b1b19b22e244598b81095a062c59e89f506322cac4898e2b164e38745548cf11bce37cc4db8dc7066621da678c99f16362e0445288649c3b267c58d89d519b225ec58b8957117630ac53d8e1d122638ac58b8957117627544cf8b1b19b230ac53d8009171a2eec61e8c591b8e1f4c69a4e1d9bf2392c70e8dc6917727544418ceb15d538ae58b8957185629ec7154bf1933e2c6c4598b6b1baa0b2454c89d519b20bec4e08b89170212b40c58c75179625ec59e8b4113ea0c6404d825b16b22acc5d28e211ab2371c0e489ec90ef267c58d88b316d6375416486f905f6101c4e088bf15ed21e64fa8319133e2c6c45989d519b22e04256818b18ea2e145958b27030a2a645e58b6b1baa191c058887910ee34d46e385d70d7227b45ac87a3036a2fc445d8bfa9a6b27d418c899f163622cc4ea8cd917122e04256818b18ea2e145958b2712f62cf45a08b6b1baa1be47028d34955b2c5c53189570aee1c841e88b8e99b3220c66c8b3e970730ac47d8adf11e22e0a61ecc2b14f625ec1e78c3d186e0ee41c58c8a9a3330ac53d8d1897071d9c5c14d1992a2382c68c4b839752274268cc3cf14ba30ac53d897b0e9e1a5c5c18d189a5733cc4ea4d199a32322a6c2c7a313d92cfe6758aea962f)) (q (ReplayFast.packedGroup 6 0xc644588db511aa31a46ef818d066a30fc5958319116231a45538ab512de36d455c8449168e2df43c8869313c2392a5bec8b11bbe0cd40c68e09079e2e346854c3f987e1a4c3c88b2b063222c455a89930a1e1d3c5be8499079e17946658acb19a62d1c4e1891b124e24444858690987f30fc1e78b8d1a15334e55388b1156a25bc55c8e4b13c32a9c44289e119d608b44eb4d0b87f625446854c6991aa36d46348b2b063222c455a88d512a20fbc4c88a6f08f60c141c58b3b0bca1d3c4588ab513220fbc5378d1f19a626346658b3b089e104c2dc83ed0d46013c6918d25132e256c52388b9153a050c61588ed122a24645398a5114a6296c0528d111322265c28786911616250a634c38b07de2cac18c88b1156a26445378b3b0bca1d3c63448d591aa22c46da8b2b063234845a38d4d1a422cac18c88b1156a36d4537899107de26cc1f788b1156a26445378997154e256c52388b919a2396c5c6838b1baa3494691852d0d9232cc6158a9311da245448b891914a2294c6898c31185a0c1468749b38716347a6a6cddf1b36063419a8d4d12a226ca6a6caa7157222d44f489e1072a08b44e68d4d1b19267e47588ed18fd3486595831911622ad45238db51386348446a8db516560c644cb818d1b362cac18c895111622ad402d8993066a270c4ad899f0b722b44565874d1236382457a869311d63272690cddf13220fbc3878d211a3e34946918b8d16ca016c48d8c2b92b625446158a33196d267e19a89e9133e369419a8da91142296c58f48d592b62cac18c88b1156a291c4b788b31b6a26ec16486f911aa237c5188be51bbe37cc0c68db91c2e26ea6dccb471386165c589856f02e2016c57b8867154622fc44d89b518421b146dc8a1909320f3c57f8b37171a21844cf89269237246c48a8c4493671e444d98ad10e9a38226dacb2b06322ae44dd8a9905121ae40e48b4713c222c455a88b312de2f944db8e17168e2cac18c8a99157227844b78b5f1b6636d26d5c8b1156936d645889bb0592377c45988df157227845f28b5b136e331c55949e193c228145018db49c9722cc4dd8be51b36385c4db48619222243443048879482275a6eaca6f07162cea72ec8b11569396e4c8838b1a4131ce0e2822f1bbd375e5af8b5b1b662aca4fdc40708162bda6efcab5157225bc4598ad717ca366c6ef8b40956b22cc55a89fb16d636fc46a88d9133226746eb4cc18b3a2ad44598b6b1b7e26644ce88b115ae27ea655c9bf1c4e22d44dd831916562cbc2568b811636361a64bc2fb1805233e51888cf10c6154c4158073192e222c5ff487f940221fc2148caa90e3233c4384a3986ce28e2579c00916c629ac52f895b13de25545798ace94e329bc5674c4792b22f6a4d4cc1b1352311a431c8b513760c645958b2f095a2e0458d88629b4f298c6d34bd794be36a2433c59710cd337666e8cc70c2a1d446708b7899bb185426e82fb04b62de403584b919ba2f5c538881b10fe10a46604a718c2a2de43e08b93137e2cf42948ce51196235c17d88b513760c645958b2f095a2e045f48c751142379453888a5111f26ec18c8b2b10de223a519c90f1216335a538cbed137e22d44dd831916562cbc2568b8116362e4c59e8e2706660e544f68a710e1e28cc5878991167616e46fc87911b0528ce519814d1415222e4e78b15018a222a732c9bb06322cac52f8a6310de27ca499c9331cc92246499889090d324cc4344c71926631c25cac933172921be499886e994724cc6514b7392662dca5d7c933175d2e764998b9c973f24cc5cf4db7926636da549c93312362a4a676cced18e533966728c729ad335a46394b2f92662cba643c933190d25fe499897e98fb24cc63e4b0f961e31ca51ec9331479273649989cc993724cc64d4b6992662da2447cb111b8527564ca8b3a9857049c3498d0a97972ba45888d9097db22cc5f68b6a966734a46504e6d922639b26f1c3e3160125ce3db8cfa9cd326542878e689b4331cc4a8895b172626fc59e88b316d6102450d8a31146e2ec45878b97132636a4567ca47159d2e5e4598b6b0a56130c5cb4925932629ac49249ef972626fc4168dbe959f16e457a897b922a24646504b17926636dc2dc8bee95db24cc4df8e27116a26ec18c8b2b165e12b45c08b1b1b05262e5c989bf003a36fa4edc933116a26ec18c8b2b165e12b45c08b1b1af92fa649989bf1c4e2fa44ed89f516e6262a4ddcb93137e2c545f2499f8d261afc6854de5966a370a4e8c88113a52ae64598b6a9c3730dc70d8d6e9acf359c6394ab5956a22c44fd4d7d91e6361c6be88ef91de23e44e88ab8963b2c746c349f5926622d45b48dd1197536fe6df8c7291af235c4708cf5972e2daa4e9cd2d13a62d24612c91f123a262a6cacd2d184a3652653ca6514c6329c59a8cf490c726fc7138862939f24cc4df8b1517262f9418c8b2b1c4e21a45f34c25923e24746124b9391662dac4cc899d172d218e69688629b7f2cf46df4a8d932e2dc45b54e4791aa38844df8be495af235446c8dd69cd712cc7354c9999322b5c4c686909a9326dc6a48be492eb31cc4ba896d161e27ec55a8b3c967f221459f4a8192a207445404bab94c2255c5d54a9593922a52444c88917a6391a694c9191a51307e48c8c1e931b26344888a8c967b2cf425e4bc98f8e2f22719c9511c65) (q (ReplayFast.packedGroup 6 0x1ac40a18aed051a339467089fa98bf10244658cdd1762349445388a111ae2294732891713de29a44ca8a8b116a26ec18c8b2b165e12b45c08b1b00120acc2e389f31a3e307460d851d0cd235f46238c5e990f381c0048b8d159e2d8c6d38c86941727bc47588ed1afe2d8c0048c7f128b37e44968d0c922f22d44dd831916562cbc2568b811bc9232e45088b513760c645958b2f095a2e04465891714b6379248bc8a5111d232e452888f114222d44dd831916562cbc2568b811bca38646928b711b5200246678b8d081222cc55789bf1136185440188cb17262cf448b894513262c3c643814d146e282c3e08af715460fec3bd8602922f3864522895b081222cc5578b71114e226c45a80090b72212c5b18c9f13ee370c5888ae916d231d448b8e19114e226c30a88b513760c645958b2f095a2e0458d8cf710c6102440d8b071ca610a44f78d97192e2ec248bca3d122e368448a89191942384c401887f1c3226fc465840911662abc51c895b16e226ec18c8b93167a206c4fa8a3d18ea245448c89ed1b42328451789c30cc6282c5874e138c2a200c4dd831908120a3c2f38e1313da29b469c8bb0922f386445a89bb06322cac59784ad17022c6c51e8aed1afa245448b81f10d622f1264bc87f06660a3c64b4ce199c208dc2908863139e2c543e3888b181a324a692c8a5172626fc59e8d2519ca2fb44474d258812349466e8bb1172e22944474d25955210244598aaf1a4a2e5c452888e9a4b18544018409176214a443885e70f8234944e0497d922639aa5ecc347024e1f126f1c4d71bc5367e59e8af70df226fa613c8b1156934be2958da8921b2d8c00485c914d2269c0e88b3295ab386448f800915a92b9e70c895714c61c845738d05121a326c2e44c259a5e3092482c905184d21ee5b18d1c940b281443d8d9e988f29746234e6d9cda2f6249cc90b121a315247cce19131226444bf4b179c322c5c2fc8e32951b26644ce8ab3155d27866728ced12de2cf24eac28113a927a659784ac956f265c55b4e199c3227a418c8b2b1b862c44452886e96d727845b54ad795ae2daa459c8b3151937866f08b6a969b2d345b54c2f985e2daa6f3c8b31bcd37ce4598df2956f22cc55b4b7f96fe2daa557caaf16d52d064598b4096e32dc45b54d3b9a762daa5d8cbb116d526de45989b69c33386447c893912fa23d449e895b17c227ac0778959193a320c2dc8a5912262d544d149eb93d612b45c08b1b114e35f25f0c8b317c2389c6f38a5f11f223d470385b9193a22cc5f08e271bce297c7038ad10e9a16e44a8895b1c32333c4df86f9127224ec49e8127126a180c5518cd711662f847138de7137e1be401d89950ed22adc6338d6918de2f4a66bccd7061604547118c67156e35a45e98c6f89aa0b8c6378af71c322d8c5f089eb095a2e0449d8aa100622cd44aa8dac9c332f8470c8a5f15de2c446378bd29c3322cc70c8939127e2f845758a6914ce32147138b41132e2acc5218dc3116623e447a8e2718fe363c6b48c73001207944f584ad170226fc3fd893b16222ba45f78a5717662bec6a88463143a28b41f3889d175223bc59a89130a722ee270cc8b31c4e2bac5f08a69132a27a418c8b2b0a3a347c5e98de718de2c44452886e95d700244be8c8917a631bc5888a5915dd2f4e5758bd29b1f22cc6c78be11c4e3864639849913ce25f44f98ab719120ee47048a9904c2175c1e28cf316d22ba45888dc299e7389c4df820f13d20c645958bd318ea2c9c4f68b99140633ca4f9ca69132a0e2c68f4d8f91f223d463f4c73801231cc52c8d8f1622370a6c7c9e906322cac452886e95df27a418c8b2b114a21ba52cc8b317c2389c6f38bd698e722cc5f08c7314be27a418c8b2b1c4e29ec52c8b41156628645318aef1ad2363c4378b111b85363e4f584ad113a363c57d89f295df2bbc4f584ad170231b44e58c6f1766227459a4aef91f223d463f8bd311462bba639ca5917c200244be8c8911f223d463f892d134e31cc6e148a3877e228c4774c739166389c5a08ab314f627a418c8b2b13d612b45888afb18e62c4447c88f518fe27a418c8b2b0d2622944374c739ad221bc50e8d8e934f130c4a88d0c9b1f22cc71389bf0ff635442318a2c94b307945f088f911ea296463f89291b1d24de5298af0981b146460686b5182d24d649d893d126a24dc0e14d3994560ccc6254be19166389c4db89eb095a2e0458d88a717c234e46b48d7d11f224e44be88f5127624f44d38c731a4632742dc4be1914a2bbc5e94d399166389c4df86f91682388426a8ab716f234e2691c8b31c4e37cc6bd4d25917e2bda639ca5b13d612b45c08dc311422cd2596cbd714be212c59689a89583368c58d8d2d13d62ecc5744aef9b462c6c6c38aeb13d631bc5d98aee96d722cc5b54cf5916633d2614cb0506da30a2634c05b19f52f665ec8b63133d299653280f518352476686892d17b52bc64a88af0958707445614c1992aa37e468285771831311e0f88c469b6726045674b5b96be2d6c6d98b791565247e48f891d1479327e487890b193d36d659583191b6a22c46348d49156a29ac5608b2b063222c455a89931b6a31a46a48a5f18e629ac4ad8a471baa0e2c2dc84311a3e34946918be1047e307c528891518552b065608dde9a9322c455a896f1166352455c4c699656) (ReplayFast.packedGroup 6 0x2564401895b11be28dc67a8ab51c6634ba564cd9b14d22b245af8a8d10060a344fd4ac993720e2c5648d7a962f18544018d4916b61aac589866317f1388e6138be50c2a37cc6f389b91a9238845ad4ae5984e2f545f28ae51bce22646a44ae5984e200c30a8bd515ca388c5ea8db1184e2f944ac895b14ba2c5c6b68b1703e229745ea8db10c2a2564401895b184e226465b8e5d188e391c70b886700122b3c4dc8bbb1386244c1378d6f18e935b66a48de7188e38cc55b4e239bfe2f5430a88031c4629ec0a18d831372223c46f8a3705c6154c6b68cf5156a22845ff8a1b163e2a644168b2c9c47297c5ea89131b6225644ad8bdb001216e45dd8e2314be25645ed8009199e2eec61388030c2a2f545af89131b62256c46f8cf5146e2ad471988ff0cea0fec1378c551372240417189411546367a711cd9b1c4612dc47f8dfd1c66285c4638ab495cb352465b8e471462165c58989b915ee2a6c0a1826f117e27046108a99143230dc5728d7a911f2d7c4018a8d051a27ea51bca37119938ce5358ace962f309c5ea8be511d623b42fc8b171132311c2dc8e3319392c5e47688eb1a92379c62385b9162e327244ccc2717ca37cc4dc84d51c4232da693c8991a4d2cb62958b2c981b154c6b64973938625ca6d5c01d1b55326e5c68df897b331fc5ec8c9a947b206c02589c9147928164538d7c9bcb28146f249ef93de3032433c88f10cd247e70c891e93f7223c4fd4b5b911e2d6a4e8ce1913a12c4e5898de493a738644e94d959c323652653ce19194d35666ac8de49c2f385c6f24d739ae637926bbcd771bc928ee51d8de4926738644994cc7972e331a5cccbe91731372670c8dc89a03223c68048cd919a3792586c9bb13ea2c32651ce19194531ee4dd8c7a975f38645d74b9d9c322e726c1ce191b0537f66fe8de4989f313c6f24dff9bfe37926dbce191b6d38867108de496af385c6f24da59c323692647cc8f1bc935c66b88de49a4f349c6f24d6d9ada379263acb5718e927b64f68c7493f338644fc497f9c3225fa63ece1918f928f670c8a3c970b2e1463a4b27964e31c264dce1919352d2670c8b4899ef386467b4d879c32361a4eccb7313b12f7e5cb8bde992b32546f24bd596e62f525bcc88f16f12a5e4ed8a9698d7276c6354c6193763182626c9bb1899312e5cb8c4a937f26fc5e749c1972e2702610cb971841305e4f78c16982b26ec60a4c1193de3042607c9ef181d302e5f48c0a980f27d46034c0593ea3012601c9f518052ffe4f78bfe97fb27bc5fe4bfb93ea2fea5fcc9f517f12bde4478af69197232c5fa4e0d93222ada59ecd2d11112ade4588ab491f335ec4794a71801223e45384c7598ea31c2546ca8d156e2cf265accb51c1a38bc5854c719c3231c442f8b69179531c66388b1b1976386467b8dd118da2f1c5b44d8d936e36344db88df125a37826c6cb7f13322cf24abc9f508522fea696ce191a592b065cb89c118422a6450d8b029b2338646c88b11184e368c5608b3511e6255c7368d8c984f25bc6134e6d9c322c6c6968e6c9b1b379470c8da31636206c45a8d911b1a34b45888b351bfe23cc57484d70cea06fc4898bb311222732736ce6d11e532de4478b5a99eb22c46ef492d933a2cf24a0c7c51282149a4b5c88f100622c467689fb05c62a346df8ab7956e2d026ebc88f137227ec1718dd6956f2adc55949a7801234bc09389a719112c7670c8b1c918f379446385bd12d522ce6e18b8116692e5e1648de4911f1be46f249ef8f5a37924edc50b1bc92fa61078de496e70df46f249f5816237924dfc5671bc926ee0d48de4919717ac6f2ce191bca232c45a89bb06322cac59784ad17022c6c4df89f5137e229c6f288cb13760c645958b7317d2276c2bb8b2693eb27d45938577114e35f25b9ce191bca232c4dd831916560f8c0df8b2716e623ca4dfc409137e2ec46f289ef14c6291444d888f1a0a256c5cb85c9058e2d8c0048d0d116636a44968cf5132a327c65b89151219223e452888e916710244df8bb11bca298c5cb8bda9bcb228445a89bb06322cac59784ad170237924dfc8b513760c645958b2f095a2e044508de5137e229445988d7119622d44dd831916562e4c66e8dc316222ba44378b69164e39144c585c91cd236fa4bec3d112f933764df88a5114e226c45988d7119626ec18c8b2b17262cf45f4888f13b62c9c52d8577131634142e48e69161e26fc5c988b71b7d22ce4598e19114a226c66e8b71119622d44dd831916562e4c47588ed1b862c44574886f16d2296c5938e63175e0d1c63f48b3937e2294453889b19ba10244598aaf16e2232c4dd831916562e4c59e8be9111e2c9c52d898b07f6276c71a857715da34145b18009174e339426a88710736233a66ec8a1116a26ec18c8b2b165e12b45c08de4919710244658cdd116a26ec18c8b2b165e12b45c08dc314ce229c5a688b513760c645958b2f095a2e0452f8b93137e2cf44658e6519ca349458d8917172626fc6df899315e5245e6bd8d7c94cf228459a4cdd976213742cb8cdc969b232c5a6888e9ccb102420582e319bb22cc55748cb914a223c70c88a5114210244658cdd1762399446b8a69132a299c44d8d251726245c4f78a0b190e226c465840919ba2ec445289bf11423994453891713de200c5c98b3d18be2d8c6558d0511e6)))) (q (q (ReplayFast.packedGroup 6 0x15bc45088a7113639b444288a511b22ff46298191195a34546d18af7143222b45a38a5b116234044618ab5136a270c4df89f099ef2c7c67b8b3d1a5a355c44388f314ba308a4dfc363184228444df4a5594aa00744a781db1c7a38ea50ccaa90ade22b45a38a19144a28ac5108a291c5222dc55b4e29956a34044e189b5114e27c645488ab155213545fe8af714f62a8c44d8e6d1b4627c44ad89931c5207440048acf199e074c14c89409cdb370c58d8b35167a39b46ab4a8183b62a02456c8a9115a28d438d8c0b1426312a4f7c9ef13a531a64e18c6893f327e459f88a51b4527564ea8dde93f327e454c8bd5163633dc636881b13a2220c54a86ab1006185460349f99b862c445ea8b1b19ee31b440d89d111062a544fc8b5f0d5625f46138ab714d62f945a08db1167e228459a8a63105a200c30a89031552367c14688a5151a2acc4378d591351240e4168a6314d6240c5438bf897ab2f544ba88c7142e37f25eacdc316222f545af897d1bfe22846538b35167e2adc416895715522b844dc89f316c2366c0be886f1ae22d1a4abcb1114d62f545f28b4116be200c30a8b3f15ee0a3446088a5151a2acc4ab886f1ab22a644d4cb47135225242e3497d9b8625f44f48dff1a922c6c65e89b91cba2cf44628a61167e361c30a84f50d622d6c489826f0b2e2ed445f81db1ba925f64508b34918b33dc4eb4e5d9622352458d8e5d13d2231400b839517aa37fc42e8cf7167e18544be8b5b114e2a6c471894f1b2e22fc4528a1910de394c5958b470b922cc44e1805b110e2b2c62148c597aa2d7c17d86151c4623144ab4cbd8852352417d8529069a300a441c8831b2930163558c07070630124f4cb1b13f2352417d861512fa2d6c33188e315ee23045fc4dd596222894510886515f527ce4168a6314d6264c4cb89f31baa30745b18dbc930f0e2c4dc4d099a0a261c6844c8391d6320a523ca4715a216e44c08db3193e320e4768c829b67260c6d9485f90be27a467b490f92a2296c3bd8e3a93d327a458d490b9216243c5228b05197a292c71d4c2998523412646c9fd12fd24364ad890d19192c465888dc293d327a45c049ef818a27ba62dcd8d16fe0fbc6724b4387de0cd46524933908a198c4be4ae188162b8245fc56f196e2bdc51888bf184127be6138e4700e62a343c089ee92fb2c4c5ad4ac78cea135c4898ac7149606fc26b894f12fa291442789fd12652f966138be498470f442fc8c230d7a2eec5a1890518b530763648431183630743348b8693ab275467d4b3f9b862cfc52d8e07185e2cfc52f8d4914a62d7c4018a8b116a2e044f884ad06c62cbc59588d51c45381e4508b3491ab005c2948b3111aa26e2711c9c1198e165c5464b3f92a22cfc6138c2f17ca2d045af88030c2a36c471184291c0e28dc6bc8c2f167e185445388f31bfe388c6d8895111c2234467a8cb71a922cec584888f137128de5468ab3146e36a455a8ddd12b616e45238c9f111a38cc4768c9c9bbb35242cb8af711822fe2584cb091bb9381e6bc8c2f167e185445388f31bfe388c6d889511c0e23844688cf5196e352459d8d0d024e33ac4478ca9161226e2703cb3f100618542148e07184e200c6178b3f16be2a345f28b41156628dc4508e231b5200245b185b9156a35e445388f3157e37fc6d8895112b60ad42cb8dd71a9238cc6518b1f19ee2d2465483b91721381e57b88c117f12cee53488030b722cec1c589b9051a27ea6c3c8a71af92cfe59f8d79114e361c4794b3f91622ad46138b1b170212b44c98c2f12a222d4597881b17ca2d044ad86151c462cfc6138c2f1c46185455a8b1b170212b44c989751c0e254445a8b2f1656206c5f28b411af2200c4ad8d4f1b522bc467a8ab313e22de414684f11a92229c4fd8af711e626e44728db50f2227cc5988ddd147a041c09885b718d52cfe5a389c3159e36a467a8ab30a3a2de468f8d49114225244168b1e9a9f309c7198a711c95381e6138c2f12a222d458d8b81095a2cbc40d895b11622ad44ba89931c46381c5678e3314e2270c7258b46985f35e46178d4f0d262cfc45388f29a9f353c52d8bd513f2228458f4d4f985e353c5ea881a9a9f2c1c7038009123e353c4a888ad1156381c69788b7156d34be4ad8ab51a5e2a5c6a44b0787de0cd456b4c2f985e26e2651cca3160d30be61388ab115230bc6bc8b9d17aa206c53a8b3f14be269a5cec8a711e535e66bc8b9d115622a460888b51af22e746968b1b170212b459788a9115a22ac5728aab1ada385c5644c11937230bc608800915ca206c53ac91f167d30be6178d48973b2d7c61388030c2a2b945ce8a1914be35245ad8a310b2e29d46104b9d973a002440d8e2312b22f6c0778b170096272463f4a75917e367a5cec81b162e28f26bccae5103635e458b88ab115a22a45ce8d6d1c2e206c6bc8b1712b229d4401895b14be2b244dc8d451a5e2ada6a2cbdb14f62c346a24ae185c62a3254bcb2b1b6a2cc400b809b020e2a5a617c407185d309647688eb14b630945708b511905304670b8a5f115222ac4ac8a7517b635ec53d8d4513721f1c2038c109c2f14ac2618ad69adb2cac30a8d490d5630bc4dc8db51662005c04d8a96985f14a46178c0e9a5f264c7194ac994be206c4ac895b1af62adc4c98e32962f36c47118b1714be2b2458b8a5f1b62) (ReplayFast.packedGroup 6 0x378262cc91312a2256c4fe884f07da316431f898e9afb2b544538d7c91f322c45958ba9178e2cbc2568c2514b62c745d889b719b22c9c47c8b2b164e22e46c68b0f12a2296c561895b001216e45388b63199a34a45bf8d05147e2eac46289f9132631a44f6866714062e6251fc9f911022f9c5958b2712b623cc51f8d5b13da379454a86ab052e301a47ccda915660a344fd88a711f227824cecb2b17522f1c59784ad163a229c4794999933226746f04c0797f2194c6034cd99b1a2c3c612895114b636dc522895b19b22cac5d48bc7165e12b44a88a5b163a00245b18d050aee229c4794cd99b5237845378991193e11a42e48cd918320e2c2878e4093772a5415c89bb17912bf65958b11178e2cbc2568afc929727e445b85b9191a252c64f8a6d147627b263dcc7b15f9300e5fc8c0310ea2a646308c1b14f6326c0024989948a29b42458c1b0b8e10c45b18c9f1b4e2622502cb2b148a2ea44a88a5f12b628144898b0d0e421e144168b27161e32346fc8c471af629ec4628ced080e1f1c4b58ae111822ffc3318bfa92d725ac57b4b0d965622045f38913148a254452f8db712b638cc6fc8bd7188e35ec53d8ae7164e23146ff8a95161a33b44b68a6b1326327c60e4a0596562ea45e38b2f095a2e0458d8a04991b002464685b8918b2cac5e38b2f095a33ec4624ae79226291452f89510aee34145738915121938ce52280090b7238cc5b189fd1b4e25fa532c9f91bca37fc4f68a4113ad38ce4c98e32948329b45208a65166610c2464cb2b17522f1c59784ad163a229c4794cfb97022c6a734cb2b13f2363455088b110062c3c593899318d2143c73489ed19f62dfc50d88c90d2a3252612c8a1184926264c4897e928b00244cf8a5b12aa2512612cb2b17522f1c59784ad184a229c58e88f2984b2cac6e18ba9178e2cbc2568c2517022cd2612cb2b17522f1c59784ad163a3092440cb2b11012f9e5f38b2b965627e618c8dc313f222d471089cd095a2e045ad88a1166938865ad8e211b5e2cf44508b1e9b5f2d6c6d788a1163e38845428d490ade2d7c6d188a71afa0f4448988a916b622d456e88c513de2f7c4dc8b4702860f444898a851152086418984491c3630dc1e785e5171a3264685899519e92d1e5a38b2f095a22844594daf9b862d6c6d74e2196b638844508b1e9c43370c7108a8511522d6c6968da5114e23cc48983d112a639ac0b38ad113c636ba710cb5b1c42228458f4e219b862a1471089b911522d6c6da810f0d2e226c4a88ba10f223894641489b9142226c59a4db59b8638844dc8b5b116a228459a8b81095a2cbc6da889a9b472a146a4859709ba2a3244dc89b1b4536d65958b5f150a35242b78db51662026c71181791b0538865428e211a91278e09389e2950b2a144928da3198124964fc88b5124a27342568b811983370c5ad88a1166924964928cc11c2e22c44ba8ab514d63072492ccc1124a2ada60ec5b914be24dc5eb8c1c950b370c5428b5b1b5d226e6e18b5b150a36ba5adcb5b1162226a6dbcdb70b7224725adcb5b1b56296c4aa8e1712b629145618d7f1c2e256c61385c916c600244d38bd7194a38345348c9e9aff369c6bf8ab7116e29ac4c98e3317ae275460e4c9f993e25ec64e4dab905a2ada5adcb5b116e2ada5adcab51a92296c4aa8e1713f2309c45a8b5b095a2cbc4e68dab0a1e2f9456b8e45175e17240048e691b5232925f2cab51a92385c6138be51682377c4cb8da91c9600244a48b469bbf2ad44c98ddf156629bc5bc8cff1a3e13544c34b5b9a922d6c5c08b1b1a5a309445388f296b72e0458d8b3d156a25d452d89551c2e256c5ad817109aa04b458989b91afa366c5388d7a96b72c445c08b1b167a2f945a08ab514b6255470b895b16b62de42cb8ab3117e36a45108db315862bea56bc99314b6255456b8b631292247c66c8b6b168d2b5e06a80091a1a36a40938ad71cd229fc2e4838b19b23062710c4d51c422d6a53fca6f1a3d226e588889b14fe2ad457489f9184e22d445288a710de2ecc4328da31326273458d801d14c636f42e489731cd22d1c7258d91167936f65888ab514c635242b7850f003a264c6de8de315f62cf46be836316be15dc1e88e231a0a2a645278b0294c7007453189250b9234142bb8d7c9c2f22a46f38e1717c921ae5748b1091032204256886b165d22064408b8116352206440885d1b292f9e5f38e1910d122a66e189f9116a22a45978b27095a2e0458d8899167a34b445388f3158e228459a4899962222a46a488a5113221ba454cd4913f222d44548df3139a22646e18b11155215bc4528da3163621944538daf1b5624cc0ed8ab71baa2bec4c9850f1afa0d8c1e88577158124ce6e18daf1b56226c554856f16be24cc6bb8ab51326143c65b81711626366c54689a51cd2331c12d8cff19f22be452a85c915321cc44858dd51602378c63e8c210aee246c51a8e19168e229c4528b9511e532de6bb8ab5155232dc45f8b571baa2d1c4e18a549be72c444528be515d237cc6138e4709aa32da6f9cbb31be626e2454c8a91372229c58388ab14fe22946d18d471b222c6c44448ab9b5e370a454c8a9115635242b78aa913f222d44568b47114e13544528c0f17fa225444d88a1153201cc53d89d91cda2a1c5c08da3095a273467b88a9155222ac26a8c0f00e6)) (q (ReplayFast.packedGroup 5 0xccc4e08c4b189e2a9450b8a7b189a29dc15c8a8115f524de49b81db10f600225a9c50f003a0f442bb8b52929f296c4a74bab8d622eac5a8cb6315b22d4435e800f1271253e26b894f103629e471d89d7164d23e647c8ba9178e2cbc43588a5176524e649c8d4b18f92c765d48bc7165e12b458e88f293af37fc4eb48f9914223e2595cb2b10bd21be595886f16212cbe5958b2e966b2cd46e14b8593f22e12593cb2b164d2f9e5f3888115292bee57d8b1093332cac6e18bc7165e12b45c08b3491f3370c5958ba9178e2cbc256895111f226646e18b2b11f230945d48bc7165e12b45c48b810a562cd458e8b2b1542200c59388a715ce23ca5c4cb2b17522f1c59784ad11922e224cccb81166a296c4cc8aa919ca2c745958aa110062c9c45388f30aee341473485c8933326644db8cd9116e36fa66ccb2b154233644018b2691932cac55088c914be200c5934a5f94be25444ad8ae7122638cc5eb48f99b862cac6128ba9178e2cbc25688f917022cd45d888b113f22cac6f3857d148a2ea45548bc7165e12b44f08d01170a2c7445388f301062bdc4168dbf0b1e316257bc9f9155234045c280830a56130c6f38a4509aa2bdc146858f15662abc6ac89ed18b232244a48dbe976326dc4cc8bb1116e36fa5d8c9f916562ec46c68a5b148a2ea45e38b2f095a2e0458d8aa912a2256c5878d7d163a229c4798c5b1a022e140418d3b003a260c4c08b27193e101c42783ed15ee2a8c1468ab31226163c4d78ba306f6250269dcb2b13f22aa46808b8517522f1c59784ad163a229c4798bb114b629144ad84d515ee2a8c14689930b1e34ec5598c0d1ab2154c4d68a1b13da2b3c64f805b175a184c67e8a7b10c232045ff8a9915fd316e4db8c5b11be278247ccdc3165630945d48bc7165e12b447c8b2b11022f9c4a8895b17522f1c59784ad14be36dc5c48a45140a22dc56187210f0a2c9c4a58df91a1a29ec57e88cd188e35ec4628d670f8e26ec50085bd182a323c50a8d26919b2cac4408be717522f1c59784ad163a23cc466814d10fa076450b8c8f152a232c4398bf895872cac4408be71622254452f8ac3140a2ea45e38b2f095a256c6e489f9140a22dc4a88a5f1b6e256c4c48d7313d937265938dc9122638cc6fc8d0d188e29ec4628dff119a2a5450b8c7a9b932cac4fc888117ce29145d48bc7165e12b452f8dc9163a256c4798d73119a05340ec8a6513da285450b8a1b152a290460188c491f326dc5c08b35133223e445b8dbe91f32cac4db88f9184a254452d8db7176236344ad8b0f003a291c5938da915660a344fd89e11af62672672cd8d18b6339446fc8df066a) (q (ReplayFast.packedGroup 4 0x3c5a18e0f174633b453d81f1010613544628b8513a601cc1108c16921f243c68e8d05191a29f40ed8aa115f628841b189bf18422a0c5188ba7151a33b426a8b78964f2c9c4538b1d1226296c4ad8951148a23e45d48bc7165e12b43ee8bab175237fc5158be6975723140f886b117562d446988d3315f629f45108d0915aa244c4ad89511326260c6d98c9f1782213c4138c549a1334246468a0d178124de5d48bc7165e21ac5d98937164e2d4c6238c0511892d4e4538b1c941b2a0c4df4bab94b607c45d5496d8aee0f44489896d003a143c5068b5318520b1c56c86d31962003c6fa8d169a1b229c58e493794b6256c4a88a4511f22ea45e38b2f095a24dc57d8d0d188e244c1e88577118a36dc5878b051a0a243c5508c8d06c635ec67680731c4534364538b1c960b244c4ad89510b922d8c5828ad913fa00240078d0d1b522e8c645877f1cad36de4a88a5b1b6e256c522896f003a341465285c8928b25144cf800914b6255440d88ed11d62cac4a785c9058e135c5cf8127068e2c645ec89d7178226ac593892907c632d24a7c81b1656253a506c01d1419311e52d8955188e07c4358800910962b445dd89f71271301647c82fb175237fc1998c0517cd32965b180091b5232944c88a6f193d28ae47c87dd17522f1c59784ad1456) (ReplayFast.packedGroup 2 0x45088a511622ea44cc8bc710de25145b1894e978f2ea45e38b2f095a2e0459a499993322ea45e38b2f10d62ecc49b8aa9164e254452d8ba9178e2cbc2568b81163634344b68b0f0aee244c554895b148a23e448783d112262aa44ad895111f22ea42e48ad913fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080001000000000020480000020000402400410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080001000000000020480000020000402400410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,28,34,46,49,58,77,103,106,113,156,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b24,b29,b38,b51,b53,b56,b78,b87,b93,b102,b120,b121]) rfl
