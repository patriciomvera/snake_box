import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4292961)) (leaf 24740152582149)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 110512261243017)) (leaf 4243739))) (.fork (.fork (.fork (leaf 601) (leaf 97318390276241)) (leaf 822024830477183337389646970892)) (.fork (leaf 4211071) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1030033819615609698665949691936)) (leaf 55253571)) (.fork (leaf 4391295) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 57285435) (leaf 1049843277800703140339202981928)) (leaf 4505997)) (.fork (leaf 56908557) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 4309289)) (leaf 645)) (.fork (.fork (leaf 130303739125805) (leaf 30239724199943)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4506097) (leaf 4292973)) (leaf 4571547)) (.fork (leaf 110511187435657) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 35736342749209)) (leaf 639)) (.fork (leaf 140204578660475) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 693292363247137775041065943048)) (leaf 125909315919971)) (.fork (leaf 35738356211759) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 43433863553039)) (leaf 139100905971885)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 54499815)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4358445)) (leaf 55958169)) (.fork (leaf 4432411) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1049828770395719859609753681960)) (leaf 45501833335)) (.fork (leaf 1168683104938148213610415063128) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 88521357615247)) (leaf 970605442699177659059233914888)) (.fork (leaf 4358501) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4522393)) (leaf 1015176725534081272640691126410)) (.fork (leaf 121510062301325) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4489723) (leaf 15971647750865510403)) (leaf 4571537)) (.fork (leaf 85214097530891) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 140204444672215)) (leaf 4276521)) (.fork (leaf 35737416622125) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4506083) (leaf 464584073995)) (leaf 4522389)) (.fork (leaf 69826572574767) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4571565)) (leaf 4309361)) (.fork (.fork (leaf 42682916941) (leaf 119311441666201)) (leaf 4506063))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 14844950634499)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 88521223397525)) (leaf 4309253)) (.fork (leaf 53795217) (leaf 55777923))) (.fork (.fork (.fork (leaf 56367819) (leaf 65427854876743)) (leaf 69827243728959)) (.fork (leaf 4424105) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 42280214599)) (leaf 57645927)) (.fork (.fork (leaf 4473237) (leaf 4489665)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 53331750395921)) (leaf 1049843277800734667185996464168)) (.fork (leaf 69826572574823) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 136904835670185)) (leaf 4456961)) (.fork (leaf 99516339658901) (leaf 4243789))) (.fork (.fork (.fork (leaf 4571561) (leaf 138005287166179)) (leaf 58384669)) (.fork (leaf 635) (leaf 688339999733882083300511727622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 68725987057749)) (leaf 141304358985975)) (.fork (.fork (leaf 56548065) (leaf 4456903)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1178586625400023222798062420060)) (leaf 134705544077493)) (.fork (leaf 130303739076653) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 65427989127267)) (leaf 4555181)) (.fork (leaf 64328477483107) (leaf 47245819920))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4366867)) (leaf 136903762026697)) (.fork (leaf 4432411) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85214097530899)) (leaf 98)) (.fork (leaf 106115691372719) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 139104664461493)) (leaf 4210991)) (.fork (leaf 4211023) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 53286355050)) (leaf 121510330736837)) (.fork (leaf 443643552467) (leaf 478410187567))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 58384705)) (leaf 4391281)) (.fork (leaf 732911281978543928618877485064) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1143923699357457876775989264462)) (leaf 139103053652125)) (.fork (.fork (leaf 4587973) (leaf 4309255)) (leaf 56351433))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4243741)) (leaf 445254361817)) (.fork (leaf 1005271995260933923337441165334) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4473305)) (leaf 52822711)) (.fork (leaf 457201197817) (leaf 4235779))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 97318389293101)) (leaf 473980461859)) (.fork (leaf 46734143692805) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1158785629216065251710269030484)) (leaf 4506061)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 585)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 673482905652448238364382052364)) (leaf 42336097181701)) (.fork (leaf 1228113899115946189564484649072) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 131403384938543)) (leaf 1138976170883411369896697167948)) (.fork (leaf 117111747322053) (leaf 4325687))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4456841)) (leaf 732911280207620468745741565960)) (.fork (leaf 1059748007188411278803332268172) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53614971)) (leaf 4407759)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53332287348761)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4506029) (leaf 454113813233)) (leaf 111610833232003)) (.fork (leaf 464449839883) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139105067032699)) (leaf 53331750412361)) (.fork (leaf 140203907735727) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 86322064891931)) (leaf 106113677910169)) (.fork (leaf 138003407855771) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4456951)) (leaf 54876693)) (.fork (leaf 4210971) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4571575)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4489645)) (leaf 130304007577645)) (.fork (leaf 56187573) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 125909316690019)) (leaf 1178595087991454503742496538716)) (.fork (leaf 4309265) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 693292364427837482149534138376)) (leaf 35737416605737)) (.fork (.fork (leaf 4424177) (leaf 132507057823917)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 673) (leaf 4325753)) (leaf 70927023743073)) (.fork (leaf 88521223381137) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 133605898084451)) (leaf 128106595147973)) (.fork (leaf 106113677861009) (leaf 53746059))) (.fork (.fork (.fork (leaf 4587983) (leaf 5021876)) (leaf 455590388467)) (.fork (leaf 140204713140347) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 53332555735117)) (leaf 4497955)) (.fork (.fork (leaf 623) (leaf 841863304062557166928214392852)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 54696447) (leaf 140204578889967)) (leaf 4596271)) (.fork (leaf 4473335) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 35738356146207)) (leaf 120407194820635)) (.fork (leaf 53330676293663) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4465183)) (leaf 1119161876109595754168954421316)) (.fork (leaf 1228113899115955198964373258352) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 29139004497941)) (leaf 54494462076)) (.fork (.fork (leaf 54663675) (leaf 871577492225609516479219892256)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 21442020302851)) (leaf 4596271)) (.fork (leaf 52212482138) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 85222151577731)) (leaf 693292364427837485998026178568)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384695))) (.fork (.fork (.fork (leaf 4571523) (leaf 53331750412305)) (leaf 139104127393965)) (.fork (leaf 458812007165) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 101717107974297)) (leaf 57731273482279)) (.fork (leaf 44535388905489) (leaf 460288582399))) (.fork (.fork (.fork (leaf 435992208065) (leaf 56875785)) (leaf 56138415)) (.fork (leaf 101716972740661) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 970595771292620742025836265480)) (leaf 629)) (.fork (leaf 58022805) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 44964896879) (leaf 62129454243913)) (leaf 851768033450220264447797690392)) (.fork (leaf 72019286728707) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 34638307647519)) (leaf 615)) (.fork (.fork (leaf 4440533) (leaf 66528305913909)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 119311307448473)) (leaf 673482905652376172523805573128)) (.fork (leaf 66527500738601) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 39058595863)) (leaf 53332690001951)) (.fork (leaf 1124119076801860423673539772486) (leaf 4243715))) (.fork (.fork (.fork (leaf 4407727) (leaf 72018481422339)) (leaf 140204444672231)) (.fork (leaf 4424129) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 72019286777859)) (leaf 53778831)) (.fork (.fork (leaf 4292909) (leaf 473711993635)) (leaf 55024167))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53332287299657)) (leaf 30238650343447)) (.fork (leaf 121509793800269) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 57072417)) (leaf 114912455172233)) (.fork (leaf 4522451) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 643)) (leaf 792339655980340863884071403552)) (.fork (leaf 56628003266567) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 42951385169)) (leaf 5014110)) (.fork (.fork (leaf 107211712913411) (leaf 931005867666333557036501762104)) (leaf 55827081))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 114912724066501)) (leaf 53332287299617)) (.fork (leaf 4456905) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 26)) (leaf 443509318355)) (.fork (leaf 34636696870935) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 62125695688749)) (leaf 1138976170883411369896696709196)) (.fork (leaf 101716973494325) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 931005867666333557035696324664)) (leaf 46732801122309)) (.fork (leaf 822053845287203943693542834188) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 4325757) (leaf 457335431929)) (leaf 103915996749877)) (.fork (leaf 132506789388457) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 57990033)) (leaf 4391289)) (.fork (leaf 128107132035271) (leaf 54483429))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 47380054034)) (leaf 24740957888517)) (.fork (leaf 86322065793051) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 96210421899279)) (leaf 122606352326811)) (.fork (.fork (leaf 53565813) (leaf 1129071441495734758279226654792)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 460020114175) (leaf 46574649350)) (leaf 140204578889919)) (.fork (leaf 69827109511271) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 881482221023039860632889884708)) (leaf 66526426865737)) (.fork (leaf 4587981) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 117110136348821)) (leaf 57731273269289)) (.fork (leaf 130) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 92919001391241)) (leaf 68725718556749)) (.fork (.fork (leaf 42334217707533) (leaf 4456849)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4227393) (leaf 58219437)) (leaf 841863303177095435342177665044)) (.fork (leaf 931005867408065628105368862776) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 56154801)) (leaf 4325661)) (.fork (leaf 53332689936415) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 53332555702301)) (leaf 4407803)) (.fork (leaf 437603017411) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4342045)) (leaf 4227353)) (.fork (.fork (leaf 7194383321030331514884) (leaf 458677773053)) (leaf 4522419))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 53328528744465)) (leaf 103915996995637)) (.fork (leaf 1158785629363652716749034520660) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 802244385921482852506127581188)) (leaf 4587989)) (.fork (leaf 137997233119323) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 69823216607263)) (leaf 1129071441495734758279361364040)) (.fork (leaf 85214231748619) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 132506789388489)) (leaf 70926889607285)) (.fork (leaf 444985893593) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4563499)) (leaf 85218258313243)) (.fork (leaf 99517816021045) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 55630449)) (leaf 47833655336967)) (.fork (leaf 44535523123217) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1158785629363652716749034913876)) (leaf 39033669476355)) (.fork (leaf 4227449) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 136905775440055)) (leaf 35736342732817)) (.fork (.fork (leaf 55614063) (leaf 4276569)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4555263) (leaf 4211019)) (leaf 931005867666333555936184696888)) (.fork (leaf 641) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 51132727140421)) (leaf 911196408632676376074215096368)) (.fork (leaf 647) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 48934106112023)) (leaf 846815668756404478836625424406)) (.fork (leaf 935920755438411884356153589818) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 56629748359175)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 47834058006599) (leaf 56924943)) (leaf 172))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 445120127705)) (leaf 1148876064014398190837610709072)) (.fork (leaf 141303956250817) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 1163730740281207899548793618518)) (leaf 106114751766673)) (.fork (leaf 50601672770) (leaf 53401953))) (.fork (.fork (.fork (leaf 58384741) (leaf 4440525)) (leaf 4301323)) (.fork (leaf 66527500755017) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4555249)) (leaf 99517413531813)) (.fork (.fork (leaf 130307497500845) (leaf 70926889590881)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4538837) (leaf 625)) (leaf 56628003282983)) (.fork (leaf 4325697) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 688339999733990172990103502854)) (leaf 4538785)) (.fork (leaf 464852542219) (leaf 56711925))) (.fork (.fork (.fork (leaf 43756789853) (leaf 812149115899509319876720754696)) (leaf 106114751766697)) (.fork (leaf 121506572230797) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 48934106603545)) (leaf 1247920940039705215139034103928)) (.fork (leaf 461496689413) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4588005) (leaf 85221748859011)) (leaf 96218475782191)) (.fork (leaf 112711552868493) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4522453)) (leaf 1158785629363639204299945443412)) (.fork (leaf 45636067449) (leaf 4522487))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 137997098901595)) (leaf 35736342700049)) (.fork (leaf 792339658304644129070137081888) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 53689057392)) (leaf 68726792233005)) (.fork (.fork (leaf 132503030849709) (leaf 56515293)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4571533) (leaf 72019286745091)) (leaf 48933703852103)) (.fork (leaf 53332555767837) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 51133264076869)) (leaf 119307280490633)) (.fork (leaf 4473267) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 476933612333) (leaf 35736342732825)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 648721082183211673325238550535)) (leaf 4587977)) (.fork (.fork (leaf 53205321) (leaf 4473257)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 70927023808609)) (leaf 802244386511814691661852196868)) (.fork (leaf 53332287348809) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 443375084243)) (leaf 46843117578)) (.fork (leaf 57105189) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571585) (leaf 4506057)) (leaf 56630151028807)) (.fork (leaf 80823433846787) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 127008962797667)) (leaf 457066963705)) (.fork (.fork (leaf 4276601) (leaf 980510172086854270676569718796)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 53598585) (leaf 136903762043093)) (leaf 4489675)) (.fork (leaf 95117218521101) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 40266702889)) (leaf 1084509830362490931464203714614)) (.fork (leaf 58384725) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4538779) (leaf 4268551)) (leaf 463241732871)) (.fork (leaf 871577492225609516479488393248) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 95118293082253)) (leaf 134705812644067)) (.fork (leaf 58203051) (leaf 681))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 55040553)) (leaf 871577492225609516479488393296)) (.fork (leaf 4538827) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1138976170440675999679115264076)) (leaf 436126442177)) (.fork (leaf 4489725) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4489613) (leaf 4358455)) (leaf 35737416605713)) (.fork (leaf 4210967) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 679)) (leaf 4522421)) (.fork (.fork (leaf 4424109) (leaf 437468783299)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 52828443) (leaf 67626072694811)) (leaf 461765157637)) (.fork (leaf 693292364427837485998026178580) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 57809787)) (leaf 134702322458677)) (.fork (leaf 4276505) (leaf 475322802985))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 58384737)) (leaf 53331750412365)) (.fork (leaf 30238247673863) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 137997233135739)) (leaf 4505993)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1030033818471898054197563752480)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 16084304263614980227)) (leaf 56892171)) (.fork (leaf 437334549187) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 911196409186092210183895384112)) (leaf 35737953542169)) (.fork (leaf 95115071037453) (leaf 4440517))) (.fork (.fork (.fork (leaf 48453926946) (leaf 66528037642313)) (leaf 46440415236)) (.fork (leaf 4440461) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 1084492905179650891422031331382)) (leaf 124801482793059)) (.fork (.fork (leaf 4325683) (leaf 732911281978543932467369508872)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 121510330671253)) (leaf 101717107974313)) (.fork (leaf 4374813) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 58384753)) (leaf 69823350956063)) (.fork (leaf 4530727) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53332287234073)) (leaf 53582199)) (.fork (leaf 55530505150469) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 673482904471784551806394269704)) (leaf 464718308107)) (.fork (leaf 4358513) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 136904835915945)) (leaf 452368769771)) (.fork (leaf 16079734143533146123) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4489633)) (leaf 114912724066449)) (.fork (leaf 4407767) (leaf 133))) (.fork (.fork (.fork (leaf 4538769) (leaf 29139004465157)) (leaf 55433817)) (.fork (leaf 132507057627309) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4465183)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 31339772813353) (leaf 51129505521691)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 127008827564131)) (leaf 105015105904687)) (.fork (leaf 439213826761) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 47830836387863)) (leaf 105015105675311)) (.fork (leaf 55528894341157) (leaf 43085619283))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4243781)) (leaf 118211393167559)) (.fork (leaf 58384761) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4440541)) (leaf 4407731)) (.fork (.fork (leaf 453979579121) (leaf 55531042086981)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4243787) (leaf 127005338443943)) (leaf 250)) (.fork (leaf 132505178595533) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 88520954912905)) (leaf 955748349207967563039883952259)) (.fork (leaf 1079557465668652625655670014100) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 57629541)) (leaf 72018749874179)) (.fork (leaf 35737953558581) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4407683)) (leaf 4325759)) (.fork (.fork (leaf 4374801) (leaf 136904835899561)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53221707)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4588027) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 50064736314)) (leaf 4440573)) (.fork (leaf 48051224604) (leaf 4358465))) (.fork (.fork (.fork (leaf 53926305) (leaf 46173003905)) (leaf 4227357)) (.fork (leaf 70926889525345) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 16084238292916330507)) (leaf 140204578857083)) (.fork (leaf 70927023349823) (leaf 4456919))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 577)) (leaf 70926889394241)) (.fork (leaf 1030033819615609698666218127392) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 127008828350631)) (leaf 51944013910)) (.fork (leaf 1143928535577249675705230868558) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141304224768237)) (leaf 57269049)) (.fork (leaf 114912858284177) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70926621139033)) (leaf 434515632827)) (.fork (.fork (leaf 66527500754985) (leaf 4571567)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 61029808201775)) (leaf 114912858317001)) (.fork (leaf 25840603750407) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 708149458509379421723259224078)) (leaf 35736342749201)) (.fork (leaf 4522423) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 68727732084829)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4391293)) (leaf 66528440279095)) (.fork (.fork (leaf 51407077454) (leaf 138003542139035)) (leaf 58384727))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 2163392811492445440261135065858036871672676356)) (leaf 55056939)) (.fork (leaf 4210951) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66526963769429)) (leaf 4530727)) (.fork (leaf 61029808365639) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53762445)) (leaf 132505178595473)) (.fork (leaf 4424149) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1138976170883411369896697168012)) (leaf 53331750395977)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1262776220732490710621275799678)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 42334217674757)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4358523)) (leaf 136905775440087)) (.fork (leaf 4440475) (leaf 4473289))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 68726792429613)) (leaf 470758843163)) (.fork (leaf 4342047) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 478275953455)) (leaf 132505178546321)) (.fork (leaf 812149115309177476872504115208) (leaf 467805692693))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 649)) (leaf 911196409186092209084383756336)) (.fork (leaf 655) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1257824460501553204927940493436)) (leaf 4522491)) (.fork (leaf 4325729) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 54843921)) (leaf 435857973953)) (.fork (leaf 80814775779332) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 66527500738633)) (leaf 4538839)) (.fork (.fork (leaf 88521357598865) (leaf 87421711769627)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 70926084087889)) (leaf 85214231765019)) (.fork (leaf 132503030833297) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 451026428647)) (leaf 57730333810761)) (.fork (leaf 57662313) (leaf 4424141))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53025075)) (leaf 25839664226311)) (.fork (leaf 4587985) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 141303419314385)) (leaf 52229017165851)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4555257)) (leaf 4424117))) (.fork (.fork (.fork (leaf 4260137) (leaf 96211495673871)) (leaf 61029942616163)) (.fork (leaf 58399683) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4538765)) (leaf 45631544647683)) (.fork (leaf 911196409186092210184164016208) (leaf 4276553))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 18144022454287)) (leaf 4211047)) (.fork (leaf 106114751783085) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4292929)) (leaf 4407703)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 33538661785629)) (leaf 4538755))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 62126769446957)) (leaf 52231030431771)) (.fork (leaf 56630687948871) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53332690001999)) (leaf 43432789811215)) (.fork (leaf 1049843277800734667185862017064) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4440523) (leaf 58039191)) (leaf 87421577486363)) (.fork (leaf 101716973658265) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 43891023967)) (leaf 44535388905541)) (.fork (leaf 100617059377319) (leaf 4342113))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 46734412161093)) (leaf 136901614280857)) (.fork (leaf 4210975) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 438945358537)) (leaf 4210999)) (.fork (leaf 4235779) (leaf 55990941))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 633)) (leaf 141304224751809)) (.fork (leaf 940910596906454227163330347068) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 54155709)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 69827243728991) (leaf 1228113899115955198962762645616)) (leaf 4506089))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 107212249784323)) (leaf 140200686117039)) (.fork (leaf 53823291506) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 762606125262424593148619816980)) (leaf 40669405231)) (.fork (leaf 132506789404841) (leaf 4522493))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 138005018534011)) (leaf 4456865)) (.fork (leaf 48856629288) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4555259)) (leaf 29140078370853)) (.fork (.fork (leaf 4243837) (leaf 103916265447477)) (leaf 4276563))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 461630923525)) (leaf 1109271653573455062324326301760)) (.fork (leaf 68727597867061) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4243717)) (leaf 439079592649)) (.fork (leaf 70926889607261) (leaf 42414448713))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 66524279119897)) (leaf 54680061)) (.fork (leaf 473846227747) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 66524816023605)) (leaf 54303183)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 7129)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 4522401) (leaf 4555237)) (leaf 653)) (.fork (leaf 120406926319643) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 841863304062557166928214507588)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1134023806189555049689116655690) (leaf 4440451))) (.fork (.fork (.fork (leaf 4571543) (leaf 4473303)) (leaf 4456945)) (.fork (leaf 593) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53331750363153)) (leaf 114909770817677)) (.fork (leaf 62125695672361) (leaf 4227441))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 44535522664463)) (leaf 599)) (.fork (leaf 458543538941) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 76424849481731)) (leaf 58384685)) (.fork (leaf 68727060930605) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4374849)) (leaf 41877512257)) (.fork (leaf 56531679) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 945862961526514563876414799934)) (leaf 66526426767385)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 62129856897071)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4227425) (leaf 4227369)) (leaf 96214716899343)) (.fork (leaf 4588017) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 55531042054213)) (leaf 70926620958785)) (.fork (leaf 136905641205941) (leaf 4424073))) (.fork (.fork (.fork (leaf 54352341) (leaf 4440501)) (leaf 118209782210711)) (.fork (leaf 4555177) (leaf 4456855))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53385567)) (leaf 99509627953173)) (.fork (.fork (leaf 4571573) (leaf 140204577906811)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4563499) (leaf 53332287348821)) (leaf 95115071070253)) (.fork (leaf 62127843385361) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 45099130993)) (leaf 4292939)) (.fork (leaf 53008689) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 99509896421429)) (leaf 4268551)) (.fork (leaf 68727329169461) (leaf 48933972287557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 56695539)) (leaf 62129453998121)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 106115288703129)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 42817151055) (leaf 822053844696854088489839919116)) (leaf 99513654485013)) (.fork (leaf 4424133) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4588003)) (leaf 69827243532351)) (.fork (leaf 4243795) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 443777786579)) (leaf 69826438291503)) (.fork (leaf 136905372803273) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 55974555)) (leaf 124808194449539)) (.fork (leaf 4489679) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4522395)) (leaf 132506789159081)) (.fork (leaf 583) (leaf 119311039013061)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 66524279136309)) (leaf 454248047345)) (.fork (leaf 136905775308983) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 70927023824991)) (leaf 1064700371882249584611865968782)) (.fork (leaf 58384647) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4571553)) (leaf 114912724033613)) (.fork (.fork (leaf 17043571204103) (leaf 99517815234611)) (leaf 54335955))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 87421577420827)) (leaf 62128917192777)) (.fork (leaf 31339638497305) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 140203773255855)) (leaf 57088803)) (.fork (leaf 4571529) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 125908377215173)) (leaf 4473301)) (.fork (leaf 4497955) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 100617327796375)) (leaf 138005018599603)) (.fork (.fork (leaf 4473317) (leaf 47832447000599)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4292893) (leaf 4538831)) (leaf 4456953)) (.fork (leaf 18143888236565) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 70926621089889)) (leaf 53332555767885)) (.fork (leaf 134706081079523) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 122) (leaf 69827109511223)) (leaf 141303956300009)) (.fork (leaf 52883652708) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 132504104607917)) (leaf 58186665)) (.fork (.fork (leaf 120407060602907) (leaf 85218258296859)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 767577834835439091427274276902)) (leaf 53332689952847)) (.fork (leaf 4358441) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 124807791796355)) (leaf 58006419)) (.fork (leaf 99515801968661) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4407775) (leaf 106115557138605)) (leaf 67626341195803)) (.fork (leaf 105015105871919) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 70927023743041)) (leaf 58384717)) (.fork (leaf 673482905652448238364382035976) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 55450203) (leaf 30239724216359)) (leaf 53332287332425)) (.fork (leaf 53959077) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 66528037642341)) (leaf 4358525)) (.fork (leaf 69823216672815) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 836910939368709853920291733522)) (leaf 121510062301261)) (.fork (leaf 54532587) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 455858856691)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 67626206978075) (leaf 4260113)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 54139323) (leaf 4440571)) (leaf 136905372803301)) (.fork (leaf 99509359501333) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4473337)) (leaf 56171187)) (.fork (leaf 575) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4260209)) (leaf 31339772813337)) (.fork (leaf 4555201) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4374811)) (leaf 132507192058031)) (.fork (.fork (leaf 53330676293661) (leaf 58384767)) (leaf 5021748))) (.fork (.fork (.fork (leaf 58384681) (leaf 4342041)) (leaf 4555235)) (.fork (leaf 70927023611969) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1143928535577249675704961974350)) (leaf 4260161)) (.fork (leaf 66526426865689) (leaf 4227345))) (.fork (.fork (.fork (leaf 49796268086) (leaf 120406926254107)) (leaf 4506085)) (.fork (leaf 1129071441495703231432567619656) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 54712833)) (leaf 4456887)) (.fork (.fork (leaf 58384665) (leaf 53975463)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4292891)) (leaf 112705109843981)) (.fork (leaf 631) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 52642485)) (leaf 53332690018385)) (.fork (leaf 44) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4555261)) (leaf 14844816416771)) (.fork (leaf 665) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 441898509007)) (leaf 98416693764227)) (.fork (leaf 141304358985951) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 1247920940039705221737177874552)) (leaf 671)) (.fork (leaf 88521223397517) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4489713)) (leaf 53330676293649)) (.fork (leaf 96214716899371) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4424097) (leaf 4538845)) (leaf 119311441764553)) (.fork (leaf 4424165) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301a623cc07055e3012622c465180d310e0708c069883278c6034c3f8d5e301a61ec32b180d30ee41c8c0698731b8c0f54c378d2214842bc877d04da23540b48877120a10f403e4c2d903e0b325fdcbfb0b120c1a611c7f7180e2b9c5718c0894c70dbc59b8b3514c61e844f285a314d630643668c2309b930d647886ad0a8630bc5d785ab08a230d45fd8baf175630ac19c8463060e0e042c4829b028a06046164c3585f20f1c1834c2d8cd630b2617cbab0be630ba619c28d0f3a2e645ce88cc98631dac0848c2c985f1fa4616caf1079d30ae5fb8a2716322c5c13e819d0de22ff2614c9cb184f168c5014c2597ea22fc5518aa100c60fac48a84dd13ca1f8c1ea8c239266102a531cc1706de031c3d087050b46190c5018b5904ba299e4cd8a6714c2298c48a84dd01161222533cbf5117e040c3f1808b122a299c26e4c0b97ee289c13e819d0de23002610cc1d182e308429589cb0b4621fc0638c03140609740458c0b09ba2a4c5a982b298171a6429589cb0b46031c43f8c0a9843305c60e887f0a56031c54b8a9d183f0acc5a78642983b1a6460bc2151837215c12e899b1832306c5318a67182d306e60d82d70ec6215c1a1825d13ca022c59984dc9837040c24488bf17ea298448a4c1994ca29a460bcbf5122a30563f188be98270be41e38450982311145ad8b55147e00c43168c0f8c862a4c1594c0d88161372605c64318062d6450184dd04ba022a604c25f00c930164cc8c04980f197c602c77f0849300e6018a9315360acc5a889e49807190c5a78b5705662a544f24c0197aa2f645ffc439162a1e4a5fec43917a61e4a5fdc9bb17f325545fbca2706b52fd637185c297e714542a94bf1833e154a5f7c9590aa52fb630c855297d709fc2a94be98f1a154a5f3c4310aa52f9601d855297c727cc2a94be18d76154a5efc2430aa52f762a98987039d2f6e2a982c1039d2f662a98473039d2f5e2a988a9039d2f562a981d5039d2f4e2a98399039d2f462a9844f0f992f3e2a980cf0f992f362a989d10f992f2e2a9869d0f992f262dc864c978f08b43264bc58e7e19325e1c3e30c992f0602d864c977f28643264bbd91e61f325ddc0430f992ee616787cc976f1f643e64bb588fa1f325d9c0f90f992ec638c87cc975f1f3444c8470975b1f343e1847097571f344f4847097531f3435a8470974f1f3441e8470974b154c0f480ec9747154c1d480ec9743154c00c80ec973f154c52580ec973b1f343e9839497371f3423b839497331f340798394972f1f344578394972b26bc3264b93863619325c8c82f0c992e3e266864c971b051c3264b8b920219325c4c5ad0c992e1e10e864c970b1cd43264b8387b619325c0c0530c992dfe1e4864c96fb193401c82be96f7193419882be96f3193427482be96ef193412082be96eb19343a682be96e705fc0764b71882a03b25b7c09501d92db64d080ec96d719a40764b69875a03b25b3c71101d92d961bf80ec96c722440764b6188c203b25afc0ed13be22925aec0ed064e22925adc0ed09b222925acc0ed121e22925abc0ed0b7622925aac0ed045e22925a9c0ed07ca22925a8c0ed00ba22925a7c0ed143622925a6c0ed0fb60e525a5c0ed08fe0e525a4c0ed01f60e525a3c0ed11720e525a2c7030c992d0e1b6864c968321f43264b3f872a14a40764b3d872a06c40764b3b872a25b40764b39872a18ac0764b37872a241c0004b35872a08940004b33872a0f740004b31896e073a597c591039d2cb610381ce965727dc0e74b298d7e073a593c077039d2c964c581ce96470b1c0e74b2188ea073a58fc1cf14ae154a58ec1cf0e42154a58dc38d039d2c660e782b50aa52c5e0e789ed0aa52c560e788430aa52c4e20e82be9623027c15f4b0f93560afa586c677057d2c2e17382be96131fec15f4b0780f611c2582c99108e12c0e1658470960311e42384aff81ea11c257ec8b108e12bee2ad847095f307042384af7856211c257ac47112261f32579c4710b821f32578c47108461f32577c1cf02922292576c1cf12062292575c1cf0b5e2292574c1cf043e2292573ca3b057d2b960c482be95c724ec15f4ae18bfa0afa56fc267057d2b763b882be95b7106415f4ad9934a0afa56bc671057d2b5617082be95a71fcc15f4ad1857e01cc3264acf857e26243264acd8c9e0afa565c2bf05861932564c2bf0aae1932563c2bf03ae1932562c2bf0e3e1932561c447057d2b0629d88a4957f18f44524abd854a229255dc7b911492ae622d88a4956f036c4524ab593b62292559c6a911492ac639b88a4955f284c4524aad869e2292555c8a50eea03b2554c8a5013a03b2553c8a5135203b2552c67511492a8e45287f901d92a86452811301d92a7e452857501d92a7645283b501d92a6e452802101d92a664528a2f01d92a5e452836101d92a56452887101d92a4e452851b01d92a4645284db00012a3e452891100012a3645285bf00012a2e15f833d0c992a260b882be950f24ac15f4a858bca0afa541c255057d2a063ad82be94ff100415f4a7d800202144524a7b800219644524a798306000253bc939000129d62fa800094e71db40004a7180360002537c00111ce0e52536c201000129ae0008845072929a6000891d0729299e00085d30729299600083f90729298e00080710729298600089850729) (ReplayFast.packedGroup 6 0x30026ecc48f1afe17cc1e78ba91bb1374668c85f3091e0e0435684630a860ce44628dd10ed52df62648b7d027d35e62b18d789aef07246bb4bfb97f618ca60ec2751839302e60582ac9aff35fc3354ded860e20741e387ac9bd7352415d4bfd8a222ff26e5cdcb11c937a64e98a45060d379e5d58baf079e23c41838109148a1dac4e987329ba7374c50a4de58006132c3914de3859a37862cc87589bbf2f2c5e783349bbb0e3c2c74ddb8996000a595c6ff165607da6ecc30711e2375e1e38dae9bab0f840834dd388ba35c44c04dd197ae2f7421c830711e2185439984af148a274a6e7c877087936ae6d587549b9b140c3ff4dcb8f2621ac3c54dc981ba371e0ab8396969b33e45a64dc5890e18341084dc3871e1aaa6e0c4af17fb10bc30a886b17f935f664c8d7c9b7f33cc39e4db3871e269a646cb391919346668c830717aa23c42d58db3087136f63d6881c9b77041c40e4db985e21c126c4cbdd1b120c1a6dbc503093d366637d8d989b6b0a8c4ee4db38c2a114425787089b631ccc3b54daf88a216aa6a5cd4b12f936b666388ea9b57204c2d34c19992e30626d4cd2f0e49369e1d882e29b4b0bc40ac80670c1d368e0ac80671299301e6738c06980b278450e4c07880e1d84603814b1809302e52682dd1aff06046bf829b17f700dc5fd8c0b05f1365605d88771b2a23526d0c6fb0f31367e222836f05e2363e6c7860e9b3b1bec1f38d9b8c12127a6ccc28900f92fe61e38bf9016d365e4ba882c9b2b18244a3849f02d21bec6c98289059201f26c9c9f5195a1af26c8c7c5107d363e03388b302b21f742a584689b1b11a40ac80669b170ec40c24d8997ae10e4609c8f117ee304c2d54b4d969a2e745d18bcf03b1361e08489789b0b25f46c1c78101ce171c5104d818fd2150a6bfc14511e135f60408a151ad61d526bdcd09091935e63228d7793d608e43728427183935d668984a50f0228842e380e712fa03f43ac820d0b32178c24087dd0716152c3e28469107e05641f78067032e183c4db82f100621c1422289cb027a168c6018933181a2794501825d1a820b326b9c8d510ed35c629c81d09adf288c58085c89adb33942968c6b0b9135ae40983249ab70f346ad4d69871e23fa6b3c4cb0281350e5a18d429acb325c0e54d6384e2358645981df0fba226a6aacd5514c224542448c21094a1e0451085c701ce25f407e88b29abf2c741fd4d5d91862b2416d4d5b872603ac0358b050141356664c8bab070a1c4c19089d91066162c6438b39167a2dfa6abc193156a09ba6aacbf5117e040c61084a50f0228842e380e712fa03f44594d539a4227926a8c7811166288407e85c712fa039a6a7cc7719c20c642e28c6d0f8135362d187a10565352e07e88b29a5734ac52e4d3f872e34fc0e34d499a7a23fa6a3c9750f49306665f88a0981b29ac6068c189a8b31dc16c87f707d9300e1b786cd07aa168c4e587a10e0a300a6a1c6b7038d350659a8a669a7f25d40f14d3d871e297269dc813139934e638d8d37876210a269ac975073d34ce29c85609a631adc4154d2f90260812696c6ab1a570e3c0084d2994ba349e1c78a5094c72cdc59a89e514d62a6c60c84dd14c6102c60189330e0a34943664c2995262a5432189e50e0a30a2692c9cb0b45348e60b852b094a070a690ca0304b930760e188dd0366307268fc439060e2fdc68ec2f9078d346e68a87929a3309f417c83c708a216ac4784d17895e185421c4d15944e1bc25fbcbf703392fe65fc80b09a2721fc60e4c17818e305a60dc8fb18353446371894a9a1f02b44d94d0d8cfa0bb2685c8030941342608c88d69a0f15fc0fc4d05877e00b2681c36b10f5340629381ac99ff25ac3144cfd851a1e7267dc441018533e64e2869299ef0c344124cf5898204da679c3d1008d33c64fd86c699df0cfc4284ced89f205d2675c92d0bcd33a612c875e99cf10140434ce5820222f2671c56703cd33861d3801499bf29243864cdd86ee221266dc9730c71336614f87b299af14c46024cd5836e3012669c971180933463188c04999f0a5c6024ccd8f563012665c6e30bb133263718248998f3014210864c998b3014054864c972b2e546024cc38af63012660c1f5180932fe1dd8c04997b00a46024cbb946e301265cc6fd180932de1b48c04996b21e46024cb38a463012658c1a9180932be1698c04995b30143ef8c06995730142418c06995330142b28c06994f30140f28c06994b30141d28c06994730140098c06994330145238c06993f30143858c06993b30141ba8c069937301429a8c06993330143c4864c992f3014216864c992b1b8c0414c93932a3012648c6551809323e1688c04991b1b8c51e4c8b8dc623e2644c6e30b41321e37184d3072932163978c0699070f5c6034c81809a301a63fca05180d31f63678c0698f70d1c6034c79980e00bc15f4ae795ce301a63bcc070e020afa63ac9c7180d31ce34a8c0698e30c3c6034c6f904e301a636c4c3180d31ae09c8c0698d323dc6034c678b3e301a632c213180d318e1e98c0698c330143878c0698bf30141bc8c0698bb221c6034c5b980e14dc6024c59980e1ed46024c57980a115c6034c55980e035c6024c53980e275c6024c51980e1a8c6024c4f980e0c7c6024c4d980e283c6024c4b980e0a4c15f4c49980e1e8c15f4ac39586)) (q (ReplayFast.packedGroup 6 0x23c45fb82f91c56150c4f08a1d0efa235443b80bb06ce09b44bc8de7095e2ebc5ef85d506420f2c34d8e9d1d223a4c74c8c29041a24a42f18de7095e2d3c6a0825d166e2cd458a8439116618543ee85110a9627c44c1846902b2070c0338d9f1aea183c09e864305e2399432e8a631d2a280c35884c71a9d3a663c98d151d32185458984389d3b30a43ac80450d2214842bc80a70dba2d547478339065223c45fb82f91c56150c4f08a1d0efa235443b80bb06ce09b44bc8de7095e2eac6188733175e2f7c2ea832107961a6c5cd8b971d3a30a43ac80450d2214842bc80a70dba2d547478339065223c45fb82f91c56150c4f08a1d0efa23541b389791bce12bc2178bab18621ccc5d78bdf0baa0c8434d8cc517362e5c749875316fa2d1467b821715a22ddc5bc8b7b1baa185421c8b151c161e4c1838ad910d60f1c45187ad1b76207274ece9d0f262c5474b84390ea62df430a8b4519ee085c5688dd49a632e6c5cb8d309d3b2ebc68a8e990c2a10e45858dec9bab144468a88a30f260c1c1e387ad1ba93a6e5ce8b9702d2324c66884ec9bab207456c8dd49d3310bc5ce8b971a2a21ac30a8727087231e46af8c61190605a464984ec9d2f379c25788f1175630c43998b4f175e2cdc59a8b1508720c1c4598615078e14443d68983103a184c0e18d750c861974670802a9d2b1f944a8802a9d2730a43ac80450d2214842bc80a70dba2d547478339065223c45fb82f91c56150c4f08a1d0efa235443b80bb04da25e46f384af175e2f7c2ea832107962d3c5ce8b97166e2cd43508859099e10e40b486151b26144468a8cff13061e4c45981c31aea190c32e8ce114713a465cd8b970ea62d145e182169d1f2d3c58b843918521d6402286910a4215e405386dd163222cc3c98e8f1a2a25e430a84af1bcd3a3e5aa8b5316a220dc1948a1d06721df454f81c311aa190c43b80bb1ae93a3667d8b9d172e053466888489d17195c1c54d1996322c5c68c4e8999ce24ba60bcc170565303e59d8b3d0bed36ae63b811b15aa08da6ebc15d1bae36ac1a44d139a1a143457e86e89c9f393c0e184a50a56344c4e5864318362a4c3e0869f0565348e0e18b5b16aa12946918d13181d3a1e1f0848c9c5b2b5463b886f07c21f9c11b8e2d082135de07e8d769d0b343462d8c5714493a0e55382269d032e7c5d2882a9c8f27e47234e7f98d6368a73ecaef15d22c342a485009cf7280c2f54e7983362c341324e77937a1d3c5664e7580c60fac6884e738b9a13826ddcdbb15f615aa738c837143939be3be88d49cdb2b0c11d4bf997f20c1a6b9c0bb0efa35ca735ccf517322e6c1794e698972315c3454e4b99ca392a698cbc31a61382e1838b1d162a1e4c5ef8d150baa09f419082f904060f1c5bf87ad1c15399e54b8a9d183e047c3c08a210b8e039c4be80fd1165399602584fd02f230341ea89e49a8f2dfc4158d47096130be2f9848f0702037c118819105d2009c31288f5103e1e6416686fb185e127c2a186090d5a0f9a731c103091222fc48a8a6117e9346668c8e619c62346a72fc76707d12ff62cc8252985712bc5748aed162e2c646158bfd0d060af405b8c7f03a539762a58d8d9b1a183a60fc36f13961e843828c1e9adf33945618d6e9cb73394561820b18e608ea6ebcc990ca60202715ce2b1bae30ba72ccb0b0766041a72bcb9b172e2f24330882a9cab178c10680bb10ee23543be8a1d13c20ce468ecc2b1a3a0c1a613c20d0bc530a66aa81c298072d7c5ae8b5b16aa0dbc6018c2912660acc60687a1184e2792729c06b18b221925ffcbdb17ae2fde13e8bf71a2a2ffa728ccdb02661f944314d8581fa3612727cc170a5612940e14e4d9502198c4314e4b90aa3062604cae719d62b546378497181139262368ca712fd39066758c771c81391e3c2848c9c8b2064328812e9c8734245e182a90132281a6a7c0d10faa2b5446c8d4e9c83230463685c49c7f337c0974d2d9702336c36584e3168619fc6788e371a5a071a71eccdb15ae166c0c94e3b92521f5271cc27d0d0538de5cb8b99045138d60cb89b69c672e0c6758b9514a223fc2a387ed140d36761c7889e985b0ce4605823103220ba4013862511ea30b43cc8c351b3938c65e98bd9182710e460983069c5f0fa4716c767065935a66b4889e9c572ebc1834e2999d62e5428380990552151c5038e279ace002a712c4a51a26190a711c0250ca628526eccaf11bb136264788bdd0b5636242284da388d2368c1c34e218f3204c270fc3b1017d36265ed8d89162a38763c983071a2a386e1e3827d05f138663d68a17103935ae6b589cc9c2f12bc217861510d62ffa70accf30455379e5788de69c271df408a4e1185f6002458d4e0f918a150a706cb9717321ce2700c63f06a63802705cbc3103937ae0348dea9c13300422885ab11e1381e67d8a589c0b14e40ee4e0389ee1f52700cb9717322e6c5be8df3094d37d66848df49bd72e0464b863f0aee37ac0274dff985e150a6fac6c51be937f668587869bf718243ff824a9b5f36bc4784df991661f742a54df7816e10e45fb86829beb186c6ae4df39a6e1a6a6cac609093e1bec144807d017628d43a9887711aa251c6ca81690b1e0b2422c80c916f937c62c7838f019137be257879310d610ba600c51104fa0be438483c7095e0c1c217861510d6) (ReplayFast.packedGroup 6 0x139c5664f7387563b1a7b8c14f1d053dbe26a8e829edb20d47414f6b8b663a0a7b4c5d11d053d9e49f8aa49ecb014442e4f6387ee21727b0c7eb18713d7e0378c389ebb05845ef4f5b86662f7a7acc4eb17bd3d5e45b8bb09eab196c6574f53880632ba7a8c8e916fd3d3e0de8b609e9b19045b04f4b92ee2d827a4c63b190d3d1e44189d29e8b21dc05d4f4389020e2a7a0c445027930765108c1c982b13f460a4e01926630562058c149bd733946f54e339a1238ca753cce51d4d388e6788e229c8b337c7224de79a1a379a726ccdb1c99355e66d8d569c872e1c7214e599a12396267accf51c0133f667e858c99f733ec0024f3f9a12281a79ecd090e613cee68486d29e7334241ec4f379a1e088279accf505e53cce67a84a69e6333d44044f2f99ea237a796ccdf13813cae67f82a09e5333843834f2799fe17e2673cce702693c9666d88629e4733842994f2199c200d278fcce70b393c7666f88189e3734342864f1999f613b278bcd0d0f913c5667d88489e2733ec0b14f1199f60cd2787ccdf01493c3667e88cc9e1733f40874f0999fa07ba783ccf107bd3c166788a149e0733c41144f0199e2015a77fccf10b693bf66868a249df72bd43a84ef999ce05da77bcd0d0c913bd668680e89de733845214ef199c22202777cce106e53bb666f812e9dd7337c1814ee999f6074a773cd0d06a93b9668686e89dc733c40504ee199e2107a76fccf113593b76678826a9db733d42264ed99a12041a76bcd090ad53b5666d826e9da733dc2a64ed199e21812767ccf10ef53b3668487e69d972bcc44a4ec999b62522763caa911153b1666d85049d87336c3054ec199b6064a75fcb1f102d3af667a80cc9d7733d43d44eb99932020275bccf10e713ad6684804e9d67336c0e34eb1963e28aa6d2cc771b493abe5cf8d0112613ab65d08d030f3d36ae6758daa9d072b9c7414c2b99f630aa736cce51cd938366788e0c9c6f33c471b4df586a237d260ccce51831377e67d8dde984733ac6114d9399f6364a724cd0d1c9132565a38c949873312461c4d5f98f2357a729cd0d1ca539a666f8e689d5733ec4538c5b0aa935766848d5c9cb72b4c2968e5a9c972e2c7254ded9bda0faa754cd0906913a9e5618c7114453a960b4894711a93a8e26586109b4b33ac03282730b89300e68287fc9d1b32447464c1f981a168c60f82f10385304667388229d27339c25e4e959d2a0e2c3e2883f07de065c0e189b7181a168c5ad8b55152e2a741598e930c8537866c28759116608342cc85e31bc230443ee825d027a152c60184691b4a070a72ecbc311f9349e693889e982322cc60887dd1cba201a750c38f0f353a7e1dc82889d2f236456a8e409bab13cc46a87410ef936ee082810b025d382e64383b11065375e67a81209d032ddc5c8815d10ea34243298bc715e63a0404c8dd7194e38a2740cbc717222a2c5ca8e811c1634245d58dbb178e2e445458b951d02382c64c8af31baa0e3c127808119ae03646848ba9012614fc5ef891f1026169c027863f178e32645d588470baa055c1d8837d13fe080c5bf8b3d190e1eec5a885e9105536ee47e8dbb167e33cc48f88471026055c2d3837d009e18fc3dd4dbb97522f7a705cba90d360ec42ea8bde9d032a2c6848bc719322e7c5d28e811a8e273440985a70de6013a6eacbc7175203240b08e8117bd2dde5c888751a122f1c5798cd3030e375a731c2d71cc538d63e2883f07de38d26a7c0271d370ba45ffc1911bb308c4605cc0b01be0e046ec82f917fe123c74d85f29d2b30bc32b88b29af335e44594e998702118a6c2c8b31b0a348a531c6dd1ccb029c6bac5791b3f1484616c69117e930be0b78a6f94de30bc68c8c2c9d37346419c4a6f9b1230ba5fac0450eb230a26aacd550eb2166459b82cc984330840e14d559aaa070a6f0cd41059934866908de117e9348659a82cc9843398c2528c2097eb35540e14c15982a2fd2733cd151cce168a68acd151a4229bc5334d1594d627946f6cded1a2a03b44a183949a2b3454452887301d934560008961072937b66f68d15000218841ca4d15914a0d8c0764ded81da063c1ca4e9199ce0bbc4974e2b95a63394561896f18ca1722749c0310f413a7668682b8981b350412e8b37166a1b345018933181a2792618ce63184212940e14de798fe0b7c2864e8f96ce3a3a5fbc2d915c223641f64e8f98521d6402286910a4215e405386dd16aa3a3c19c832911e22fdc17c89791bce12bc5d58c310e662ebc74e8e931d3a30a43ac80450d2214842bc80a70dba2d547478339065223c45fb82f91c56150c4f08a1d0efa235443b80bb041a24a42f1836704da25e46f38683095e2ebc5ef85d506420f2c34d8d4104ba2cdc59a8e911bda30a410689290bc6379c257842f169e350412e8b37166a34544358615047e260c21c86a10ae628b445987d5016e1f7474d854b08d23384068869f02b2070c0338d9f1aea183c09e864305e2399453186b11406254426387c1021630fc0fb8abf0d1537b63c98b1512ba0d7c21c88b3016e1f5430a87dd1d3614442a584cf130611a467080d10d3e05640e180671b3e183c09e82f11cca298c3588a0312a2131c595810b0f813a4e74985191bd93a4e3c98d150c2a10e41d98dec9d3b30a43ac80450d2214842bc80a70dba2d5474783390652))) (q (q (ReplayFast.packedGroup 6 0x3684848509d96322c5c84dce391bee42665e98d1a9cf7125c3fb8bf91b79423e5378df91b1a2a7c54c8d2520ff41fc6dc5097a1262a8454f8a99212e423c5508a9916ae2d3c10d85a91cf629bc8468d4ca11f1a7c14c900f1a9a2cca84bd093153e2a6484b9093147e2a8454c8b57169e050c7098e7aa12f42547cc8e8b15422a7c5a890971b1a37e453780d11c6a423c73d5097953e36e2599ce7b16661ac4366817896672ccc5335095a01e306a849ce8b1c6942462f18df8a11f403c7cd508d9b1e35e2845ceab1b6d422665c9032a10f05f45658936a10b232479950838cda112c7295081953e2a6460f507f9af22d3c6a64d1195462a846f682351a2141f658c8b170a22370283dd07b15422a7c54c8d791b722d645ab8b4f14ce35346a9507b95422a646928c1720f32d4c5a890779aa6299a6e9ccf1192e374a6adccf11ab5305603184dd122a2794358829110521ca460a4bf799d62fda6becaf319e235f2688c0631a2139062f68cdb15c239047178862a0eb34246f54e0180c6137448a89e507aa3802839c06309ba2454358804b18293b2e63b8ceb07821712723cd09161a391a714cd09170e38a26d6cb1d02ae26fc6d64c4b989626c41d08ecaa0e32f441d8845301a541be62585d70e2a3b2a836cb1d102612cc6d6506b97a2204c3d780d2a0d3312c0e68ecaa0cf313411186d4a0cb2c7417e8daca0c72c740598daca0c32c743438daca0bf2f4431a80d29bcf31d46f34e7d8f0a2a1c73e4d3f971633946608b43192e336c36584e311a234fc15d4d6d95862b6c6b6505d96923374184505b969233743474dfd979a37f282cccef17320a1282bcac319ca0fc282acac319ca1d1a829cac319ca288a6a2cae319d63512828cced01ed413e676855ca09b33b445a4dbf95de36fa70acaef1c29412e6808b9f0bd1412666e8a8f1159411e66e8a8f0fa1411663b8ceb0e89410e63b8ceb00c9410663b8ceb07d940fe5618ce5144540f65618ce50b9140ee63b8ceb046d40e663b8ceb0b8940de5cc8cef0c3d40d66758b950a8d40ce64b8ce5114135966728d64a063339464b82baa05f339464b85509a872e4c66d8d42a05b34045cf825a99e72e6c6798ba50f7540ae5cd8cf3174a0a9a67cccf9152227ba646ca8b099616046464c95988e0e3c1288c94a0532a2c2ac811d1919409e03184dd122a1b347005025988e204c3ab8c94a0472a2c40983c31919408662385e11929407e54588db1919407654581fd1919332e6768b97199533266768b971991406e56889410ef13ae65798157124e3ae280ccaf30996177c75c501795e60e3c1278eb8a02b2bcc40987551d71404e57983ff1d714046579816d1d7130be45981df185e195c38e4d77916635dc0ef4e8b916630bc7454d91870e36441f78508983b0e1c60e80e70b8d36e60e18db90c85389671281c29c6b38d40e14d7983860bc41b74e21838612942954e1385661f0431684c698370acc3e087a118353a66159862d0279386e70d83069aff0f3c19c8d7f1d3136066c083ce9b0f361c1e74e65867213cc73289e100bd373619c848f1d313016602833894c7298c19483389bb305a41258dd91b9935d66ba826d02d136de0b48dd91b6d2ffe5ff86790495367e1258e131b3d3a6e16687531d360ee47104d4f859a01f46a7896502612ff616687d517fa35e26d0c2cd1b4204c2807c0310c85372e6e584389c7338e405b4c0b981616f4279500d8e8213ca74fc75300fa3a6c74f4e038ea628d405d4c2d985a0d9c3a94dcf80fa373c5fa4bfb91e220745fd85aa9b6336c44784a6f94de380a805c7671412217261cc767092230e2804c7670821401e3b38840a00b173411e50038b9a2832800c5cd0c8d3ffe2e686da9ffb173403f4ffb8b9a0a0a758c157021a3ac25efc157108e2f7a5d8c1570abe2ec25bfc15709622dfa7fcc15714b53fde26581e117613fd6265812916fd321e26587b7190d3fce26586069fe3132c01e4fef8996110a7f6c4cb08913fae1c780d9190d3fa61c783589fcf0e3c4444fe5871e008a7f1c38f01892a96071885f15493a0e07183231d053f8607189e69fbf038c1194b1b936222ac58d4acd936224845664d5f936213bc6af4fdd9362098a7edc9b113f93f664d886b29faf26c41974caf8ab2095c6574fd58ab220445bf4b618ab215045b04fd38ab206e46434fd18ab2203a7e7c559034d3f362ac828e9f9715644b44fc98ab2282a7e3c3b10f7e2d827e2c3b1035d3f0e1d8843a9d7f1a241808ebe9df71a242ed8efa9d8f1a241bd8ec69f831a241348aa49f7f1a241a5885c9f7b1a241b84fbb8d1224327dcc68907f93ede34487c69f6b1a2427d4fb38d1215c27d8c5d7073a2c6a62ec5d7002e31727d7c5d70c022a92536c5d70d0a29b27d6c5d7048e357a7d5c5d712123a0a7d4c5d7118e30e27d3c5d70f9d3e962eb82b69f47175c3684fa18bae054a7cfc5d713253e763e0829106253e6e3e08445098d3e663e089cb1835398e4f286b107aa05e273dc9e50d6239ec7314f979026247c5ef4f959026003c5d84f939026265c6574f919026162c5bf4f8f90260aac5b04f8d90261a9c6434f8b9026214a7c4c81303753e1e40986c29f0b0a0475f4f8388663afa7c0ca5f1d7d3dfe4258d5e9efb05946af4f7b8e4e357a7bcc0f116353dde1228acc9eeb) (ReplayFast.packedGroup 6 0x2ebc5ce8b971b8637746c98ea50ade232c6cc915717f145765aa8d191bf2178c1068f451cde30148a0913b13e23a2c71a8b4f181a410c6368f9b2286403a73dcc0d1af2307c7cd9081186a0f9c6cd8cff1852042c4d180971cf6457c6cc820d15aa38ea73dd11d175630a46188baf173a2e5c73d8c291b5e30044f8915d1b5e30044f8815f186a0f9c6cd8c3117322e745cb8f451b323a946c988ed1b6a38dc26286cb1dfe34147538da31d2e43d271bcf451b5e30044518d9b17322e5c71b8f0709c611ac1f98d0522a6380a8aec20d1d2e38ea73dcdff180a449c8728de91cde364c7a288ed041a36d42f18e3b1bf231b48aa91591a0a3a9c6d188d10aee38e473d851113e2410a8afcc3507ce30a45d78b9d172e457c6ff8daf17f245748ac83251a5e364c7528f45041a2b5471d515fa10230a46028e6f1e8a083456a8e3aa2bb30c446883b722162fea8adcb9b172e2f0c415515997322e5c78384c51dfd455e5cc8b970d962344783515582be39cc8a4883b2085454e5fd8dfb161a1cec6bd515182663b0a8a7cae11b1a44ec3a58ed4a2973724818514d9b1a3a2c61a83e71b3644745d58c29175e2e6c5cb90392082317c6378c6318d61fdc2b9835f1b22426c5c0914d1cde301468e90a9185e36f48a58e02a29b3d1410685e31bf1452e5e181f3042e444c6e387a4a27744745d5907d227545165d7911d175637a45708aa7183e451409988d9229241041968e5f1d854526288857306be37028a3cdaf180227c43a58d1915c2303469291451b7236346fc85e3041a3d147378c05228241044ad8ec2a28b1d2c57081331d8545066ff8daf175e45028a1d13b13e22b545aa8baf11b237e482085e3041a3d147378c051bfe36bc8a0c57306be398470d513f947e3a2c71a513d96aa30d41f38d9b169e08347018e8b150638d46c3900ea2772d546008daf1bf237fc2f19139980a35ce6b9820ca26f36346bc5121969e30346928db91bf236326b5cd6b1dfd44d659b8d4120e7398c5328a6914d641ca898cd791bf23632894cb6316ce1a7c0689129226236bc600874b16aa30d45538cff175e2cdc5ce8b971a8228a404b8bf9226a364c6689121201a39bc7a2820d0bc637e46c68d79183e3d0454d91231cc544d66d7810b18021d2c5aa8c3507ce2a9c59b8d411d4a3d1410685e31bf236346bc8c1f1e822a6c8918e629a4f2e0c65e88e10cde3a746939104a2672e0c65e84b5224238146668e8f0cde4412892d1251b2544c66068f9b1d1638d45a7900f147e3e746a08b371536398c895cdaf18021d2c8958ac702663b0a897cdb51fde2e645cb8e37225b3bfc1888c8aa25736bc600874b1b0d44a65aa8c3507ce366c5a78c0d1bfe44a45d7911d175637a45aa8c3507ce366c5a78cff18522e745cb8d93225642a48508f451452025c737909d224a4032895ccff172e2e746c98aa716aa30346028e6f1e8a08342f18df91b1a35e460f8f411f3628a404b8e65224a350454d8b371cc62ebc88e8bab1bd238e4288874b224544a6893810b21423e6c6028d791cde36347a28c27984e37e2893cc3507ce30a46ba8ea5216742cc602512599a24482891cad702663b0a6c3cad716f704cc76451218796369c0968ff91bba12d46628b37197a448417b88e11d1e17ec8328b7b1b0d448665e8f0b1d3a2fac2fd8e8ea23f2b7c21b8ed6a23b30a47388a631cde42ca88dcb9d172e335478c51198a923d7a6c3ccaf189a41c25d5cbab1b0d445e5788d80a22b3cb47fd883aa22709ec8175111978e01e480c4f0b973a2e64785510f96b22d5c7c64aa1a12628fc5508a9f153241e48078b5916ae2d3c5338e131aa5443668c85f2a2172b7c57190f51b4544260318ded1fa52a3635085731ef533ee660902e95232a445468cfaa20f290477c51058a0e40d2881cb5316a2321a83ccf9b20f2306a880c953205d43fe2f98daf1802228c5df8bfb1c8f2b6472350fd975243ba87dca99153e36e460b50f998be32ec65a90f5185e2b5487bc3c1207543d65378df8a1e731345e8838f053a034a878cbd71e9535a677a8d691d5143be3568af11afe36046c485f2a1db0c5468d50eb970e18fc75a50e98c7e3cfa873c86f03e23982872cdcf1cde1ab460283e71bc2366c6cc50e39b72305a5face211c4a2d3c60b4c37986e2fd2870cde91b61437e7528dcea1bb19741de50db98da3bb286ccc6b2079435e0da903ca1ab2a6c7928f2d14fe06fc70050d386223222868cd791a99433e8078d4ca19735e486550cd9c4a38845498c16a197306c8628f98a1933d0451f900f15263a62863ca6514d2409a862ca931b71298e7388a631cde3d146f050c391de41a2860ca170d8a3b3285fc6371abd42f66429068a1772a1c6228f5ea1731ec45448412a16f0ecc7bd4e178a22385a85acd4b1b0542ce7a290a89b0f36c46c350b193e214447f08d171c72007c63d8f7e9b972bc46c04d8795e2361a7a3cda1181a424c51f8a991c262d3c850507da0fa2c6458b8f471bd22f545ec8dca9c8f285c72350ad9af22a7c54c90aca15f2ba457581f70e5615f2856cf9918362d3c6dc50ab953e389454c8b4f1c42305a854c20d1bc6178c853cd8f210142966de8e1b2133426468f50a39532305c8498a9f201e35346068da11b72178c6c750a1a1262a7c8078f991f3636e4606909f9b1a)) (q (ReplayFast.packedGroup 6 0x46565868d7aa3272b5472bc11b2081369e5a18f451cde30d41f38d9b19fe2cdc5ce8b35172e19846c988ed096a0f2c7f68b611b4e395c5b58b7109c630cc6cc835d201946466d78baf1c3638c468d8c0113e231b456a8da4a31f36bc60089f11b1230d41f38c0d21a2429c8c581431cfe31b456a8da49cff30ec6cd8cff18522e745cd8e3b041a3d1408589a322d63a946cc8e030cc239fa8c6cf431b5e30046c4912922a6463461a83e71b36300467f8c29181a2e6c5cb917d1b1a4344853918b1c3a2dac5b881431c7608347a28e031cde2d0c35b8bc311fa1a6c5148da71c6d46365fd88a315b2285c72c51679d1638d461a83e719fe30345d78b37166a37e487a85e302860a641068f4f22e23d147fc8e6f021628a404b8ea5201a2fe466888e1197a19bc74e4e37986640328bece8b1c6a30d41f38d9b19fe30345d78b37166a37e487a85e302860a641068f4b22e236d44d180971b3245f45fc515395aa36bc7458e35147e30044f88c0d22a634042b990432082316462b8c6d1ef62b2c7b48d4d1c26236410d900ea2a736bc60089f11b12454c7458e35147e30044f88c3507ce303459b8b350ae6410c62c8c5718d631b48c58d911c6e3d3410d91671c25454e10685e31bf236348c58c6d0ae6410a70ec637230d455e66081f31ad142365be8e02a31730346bc90a704363e6a7a1cdff0d5a0f9c6cd91291e862e7c8c58f431a022e7c8948c29181a2dac10d8b71028642346ff86ad07ce366c5d7911d175637a467f8c2922f230142f18a6f15d634748548f4720fa268c514809713063664806909d005630cc3fb809b1cf636f2846ce6f1e8a08342f18e3b211a3d1410685e3185242a45d7911d175637a46ff8cff186231b408589a31452025c89390e51cca30cc04d8673083636d46978ff922b234148ab8f45041a178c5d7911d175637a461889f1114638745fc91530d9645fc2b9835f2135454e88e8bab17322e5c8ac8f031a0a138c2358c2d1b7a2b543fb9152a2af144471c8df922ae38746d1832d15b6401c753518ba146429c6028d8d1cde3d1410685e31bf1462622a8c831ef5461e61d8a891ed146165898f7aa30731c40af8ad31add460661e82349f9f315c7b44e1da2b230c45ce8b9719a2455c1db8f15194a45fc88e8bab175e343c3fb835f1d3a36f44708e1ca2ff410c56d8df91b4539ee6da917d876e45627a1cdff0d5a0f9c6cd8cff173a2e5c7a1820d1e8a39bc8be8b5b16d6086c5b88c051e8e042c51491271cf640328becf43041a3d147378dff0d5a0f9c6cd8baf223a2eac6f49129214630145eb8bdb1c2e3d0c1068f451cde37fc89486ad07ce366c8518c051d1638d45ed8ba122f22ebc88e8bab1bd233fc6068b9d172e45f46a6900f22fe3d0c1068f451cde37fc89486ad07ce366c8518c051d1638d4606917d1a9a403c4f88baf17b62f5c8538d8d223a2eac6f48b151e160a6487a914f22c945fe68d917f14de0a648b8810b1452025c752900d1f9e38e28bfc9f117b62f5c8a791649e1739bc6ff86ad07ce366c8518c051d1638d45eb8ba1175e44745d58de919fe30345ce8b9722e2042c51480971d4a40346fb8fcf9b2612d41e58fcf1b4e3c2c61982f720b545f67a1820d1e8a39bc6ff91290d5a0f9c6cd90a3180a3a2c71a9179175e44745d58de919fe30345ce8b9b22d229bc14c91710216268c61d90e522d6380c73fc4e31b2945a64f88bdb17ae453c8b4516d97b62f5c8bd8e1a9e8737fc89485e322f239bc7a28f43180245b48538df91b193d0e2f18f431c6a37fc8948cff181a2cdc5ce8b35172e378473f8143053245c408591271b262d8425a4e7f8bc630a471d8dff181a39fc5b5821b16e2458c8464e7f9bc237fc61490a9180a39bc5d7911d175637a48948cff18622e6459b8b9d166a2e5c7a58fc71b6a07fc1e58f291b2604ec893856f119643948ac8f031a0a138c2358c2d1b7a2b543fb8b0d1dae228c2f885111fc238e46fc904311a239fa8bdd1731a3d429e60691771a4945b661491791cde3d148548de1043637e489b916ca2f345e45ad90a7180945e66068d251bf236348bbcdb9152643428bacdf71c7245ce58a8d1aa2e328fc7098f9b1526403a8b7cad31d4d45b66028e6f19fe30345ce8b9b172e3e6c6a6810b134630ec89390e51b2623b47f6916b185a138c5be516b951227547b45169a2d22b548205169a29e27c456a811b2086346c62c8c571a2e459e06a8f6915963dea8b2cad511b241028a7c57306be451668d8d16a28f1fdc6a28ac10055454e5868ed6a11b42347cd5163985242a46f08cff173a2e5c0858a29224e399473dcd9322c330cc6d383caa25344745d58baf16aa2a9c5a78b672252458418c8e7b1b1a43d489d898322c6363456a915ca2c737fc6f49163186a0f9c6cd8cff223a2eac5d78b99173a2e5c7a28e6f180a2bac5748d1d214200ac08589a3012e1fdc8938d99213a36f46c9846b076e454c4765163841a178c6fc5161a2522d545b28b67154e30a460691611d1638d45a78d791b1a43d48078a9f228545867a0913522c2458c5a78b55228d458e6ff91631506453c8a25163975e44745d58de915c22d548a28d8d22761d2c4f8914d12b63b0a8b0ce3b21ea423c1068d8d1e8a307c7378c051bfe36bc600874b15ae45428a9cdb51dfd38de7a28d9b19fe) (ReplayFast.packedGroup 6 0x36348cb8d4d1d2a3a2c7538dff0d5a0f9c6cd8f43226a25447018baf1e8a39bc5ad8c051a3a35d48bc85e3223a2eac6f48c0d21a236348cb89f115c2219c4dc86eb035636646fd8dbd20862f0c62f8c6b18da36447a38a0120e93a567a28e6f1bfe1ab41f38d9b13e2458c5d7911d175637a480790a3180a2f5c5ed914f22c92fde10685e31bf23632758ca011bd53a9e6ba91351d4e362460690d11b1a37e42f1820d1e8a30d41f38baf1b5e386c88e8bab1bd2465c4f88ae11e8633dc5cc8b9b16de2dc45b689b90dd606ac6fd8bfb2082410c798863f02360f04637894f1a3630bc5fc87f1024a3ac2896cfcd1b8644b47814ea79b1233ac59b8b351f8e07fc7774d75985235d47a28e6f16aa30d41f38d9b16ce3a2c89a8ae1175e44745d58de91e8633dc67f8b99173a2e5c7538f4516aa30d41f38d9b16ce44d45708c771e8633dc67f8baf173a2e6c5cb8dff1b5e30044f8886712a226e437581ab1b32380c6ca8dfb17f6410c5fb8b8716fa232c67a8c5f18d6307c14a8e9517f13a9e602908120fa363411f89f11bf2178c753911d17562d547a28e6f180a41f44f890811b1a2ebc68e8c3507ce366c5b38e8b15c23d0c67b8cff173a2e6c5cb886712a226e437581ab1b32380c6ca8dfb1b7a410c87c8b8716fa232c67a8c6b052a3a5484e4ea79e8e31b48218d0f1d4e366489788ed0136364c89382df187e21b484e8f2d201a337478482f71d9630ba6bac20d2152178c6ba8f431bfe36bc6fc8c011b1a27c48ab8c1e9aeb37e46c68b55180a39bc5b3913515c23d0c67b8cff181a2cdc5ce8b9b172e35e460f8df9153a35d489a89511e8535d6616813311b22df40648dc31bba364c6ba90d515c23d0c67b8cff18622e645cb8867035643948208f031dfe0cb45008d05200e468a86acf9b18da3a5c61f832d1076397c7fd90d4a2532e6c5cb8b7d1859468e6d18c6b207d455e0d59164a11b2e6c5cb908c9d4f44745d58f451cde301483e815f21022ebc68e8c3507ce366c67b8cff09360d5c13c87ef082e3a9c6de8e03224e42746c88b87178633448ab4e958ada36446b883b7205d3d0e7a18e952346469c74591a31526458c7a08d79201e36345ad8df9186a178c1f3820d1b363d14737912922c6468c5498f41201e2d6c54c8f451cde30146ff8daf186a0f9c5b88b6b147e33fc5d789a30ade0d743368f9d1d4a40345fc91611d1944a66cc91291e86458c8d18a931e82403c5ad8a99180a37fc61a8b7116d635e451f8e9519d633fc8a08ec51e463e744718a291b6638da8d3ca99175e44745d58de9226a2b84540918d0e961b7c3a18a1f1fb24524821904118ae3eac06a811b1c212c6e7ec8a99187631b47d590431b4a2c8c58d4ec59b5e2ebc88e8bab1bd236348cb89f11d8a308c8218bfb159e2b6c6c88cbf1402469a762cbaf18be31bc6358bf91b2223445c08a011d89439e8739042a34744a460690d11b1a468c8948e951e86458c5d7911d175637a460690d11b1a465c3a589f1147e3a6489a8f45184a39ba8d1c20d0bc637e2895cd191b123012612cae1147e3a646068d4d1d86454476a900f14fe2d6c4ad859b208230948a08c04a2c73a2c71a4e959d2a458c6c6919d841a178c6fc4e95975e44745d591291bd2458c6c69197130633fc6068f451cde3a548b18d8d21ea3d0c5d7911d175637a46c691971e8a467489a874b22562b5c8c6512b9e862ebc8948f45233a44d46ff8e8b1c6a28fc6c48daf181a35348d1912a9d2b1ab48bc8e9507ce29bc5758a9915d2424c6cd8a3f21462dbc5b58b710b52384c51480970056403484e8d0f186632f43b98e05170640d274acf451cde2ebc88e8bab22523d0c6f491631b1a465c3a58c0d180a2d6c74a8e8b1c6a28fc8cc8e8b1c6a2ebc88e8bab1e8637a46c691970e962a4c8078f41226a2b5c8c651999a9a3a6480791351536466411a8a7f1b0d469e2bb8ec4a34b061c79f51a38b5246847098cbd012e2fe2895ce8b1c6a44ac80751a19d1638d451f8c3507ce39bc67f8c0d175e2e745cb8b6f16d62dc42d48e13021628a404b8ea5201a2fe46198cd10ee619cc7028d2f1b2646845f28b83206946865d78d271f2d467e31f8f32a33b44a46ff8e8b1c6a28fc6c48c3507ce36bc7378cff175e2e745cb8f411d322a4c8078b6f16d62dc42d48f9d021628a404b8ea5201a2fe46198cbd19a22e0c69387730ce638146978f97206a2f946c9519b8a320ecc467909aa33336348cb874b041e3b0a762cb99172e452c7834ec39d862b1c7625197a23a2eac600907d1b5e37e46ff85e3041a3d147378c05231f2f5c5ed8e16a2c72ebc88e8bab22523d0c6f48cff185230348408d7921a2429c7a08b5b16de2dac5b891351502458c8948f431af23d0489a8c0d21a21d2c56b918ca2c714446008daf1bfe30147378f45041a38ec2d48f9b187628a404b91631cca38e46808c33197a3eac3b98a1f1c0a46345678ae5206a0d346de518d95023b527a1cf431b5e3a2c71a8d89186a0f9c6cd8c01114644a467f8c0d175e2cdc59a8e1b231a38c468f8d1b231e36346fc85e3041a3d148cb8f431a3236246d79129175e463468f8e1b1c62346c8c78d8d1bf2178c1068f451cde301460089f12282464a8cbd0f522fa050c14c8bfb1e9645c46da810b13463a946cc8da722b2380c68283e115b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3046d78c010e9639ec54b8a95166e35046bc8f411cc62a047b48c4115ae08d42cd8f249b2b365410685e31b6637e46c64db39b662b5473d8a9922a636546f08c051cde30b410685e31e8625148729191175e44745d58de9154e33fc61890a7231634b46368df91b4645546b74db39b2a39ec54c91531bc230147a181ab23222ebc88e8bab1bd22a9c67b85831b3e36cc6c6919713e245ac62b8ad5208536ce67f8b991736429c8c58b6b16e22db45148f311cca09dc6d98c329b2b39ec54c91531e86251487281ab0d5a0f9c6cd9191175e44745d58de9154e33dc67f9163181a2e645ce8b9b172e3d147378c0516b62e7c5eb8bdb1c2e27c46ca8c5715aa410a6cad16b211a3654064810b1b8645c409d8f02a2a7464473d8aa71e862ebc6ff8daf22a6300470d8e3113e2346c0d580c11aea315c6d54d759ed22b1c72b5191975e44745d58de91cf62a9c54a8a991e8633dc67f8b99166e2e6c5cb8d41232235d41068de10bc6301489b8e6322b243940d580c113721bac7e78d9f0a2230048cb8dbd1b1a18fc8538b6b16e23cd413b8dc31b663bfc61983b71cca1bd471c5159928a3d0a89bcf411bf244da850cd971e7d35d65d7911d175637a45498a951532458c59b8d411e8a39bc6028b5b17ae2f6c8078e171e82398c0d580c11f9d468e6188b99172e3c0c77f8a011a0a468a8c8ce7b1e8637fc6c48daf186a30041f38d9b128a06ac0608fcf226a3d046bc8d8d1bf2178c8c88e7b1bfe36bc6008f43035603047e791351e8235e47458ceb154e33dc67f8ec51e4644bc09351919b3208327e7c9f115c22a047e79042a25b2e645cb912c9e8f36bc600874b1b1230d41f38cf717322e6c1ab82f51e4a2fec6fd8cd9233d39ee7a19163147e303473d8e991e8e46446ba8dff0d5a0f9c6cd90a122b2423a850cf431cf6458c51f8e991e8e30348688d8d232242844a28d751bfe439435683e7175e44745d58c0d1bd233dc67f9163147e2e745cd8b9722f230145378b5b173e2f6c6f0916d05323d147098f0b0216025c58a8ea51b2a346c6c986131c7204b46de8cbd069a33447fc83b71de942867378f45041a178c6fc51598286428a6bacc0d21a236348b18a3f175e36246d78df9186a386c8b3917d21ea178c1f38d1b17f60a641068d9b162a384c7a28d1f0c26042c7018da79b4e3a928c8d163147e39ec74c8f47181a43446c68f43223a2eac5d78de9232e27c48c88dff0d5a0f9c6cd8d752146086c7098c6d03562b548214d759aea46446ff8c051cde3d1410685e31cf630348688df91b1935d66068e7b21a236345d7911d175637a48cb89f122c635347a18b5b201e06ac8b2513f8d3636d669b8f30a323458c51f8e7b1d323d1c60690d11b1a3d0c67b8cff17322cdc59a8b971b1237e48a98c350bc646441f3820d1c26366c09d821b1e9636d478189451b3139ee5aa8c29181a39ec6ff913f1cf637fc5d7911d175637a45b38b4f16aa3d0c6ba8319128a06ac8ac8c3507ce366c88e8bab20fa42844f88c6d15aa410a8accc0521ca39bc7a2820d0bc645646fc8d8ca27f44fc7a380d11c76423c89c515f98da3e6a8acc1ab1e8a08342f19159180227c46fc8d8d22bd456667b8cff223a2eac6068b9d172e35e48af8f9b13e2042c04b8511224e38e46c988ed1fda36d489491590c260edc6de4df19be2364a73dcb55186a0f9c6cd8b671e8633dc67f8c29181a2ebc5ce8b9b172e36bc73d8b4f1e8635d418c91a09cf744fc7a3831901a238ec87a820d1b1a3d146bc8f9b128a042c04b8d991b2a3a945fc86131b262fec73d88eca34306ac6d78c0113e2458c60691a1180227c46368ad5208546867cd9165201d467634d8d371e65457e6758cff181a35e47cd8c6d0216025c8af9042a27f3d046bc8d8d19fe2ebc5aa8b4f16ce2d8c89f8e8b21ea38d434f900f1f3a2a7c6fc85e3041a3d147378c051bfe36bc0858a29012e44945fc4f47981a3d0c6ba91351e8e43446c6919d234237fc35683e71b36458c51f8f4719ee33fc6068f451cde45e4537886712a226e43758d991bf6377460290a316d62dc42d48e13225e28a404d8e369bbb44745d58baf17322e6c5cf8ba122da42346de869b0c7e34dc79a51a1a2c628fc6068f4721a2363467b8cff175e2cdc59a8d891b5e37e461a90f50bc60f9c1068d9b1e8a219c4a889b90dd636646fd8bfb0c7e373c709912f012e3d2c5fc8cbd2341373e61a83e71b36380c5e18b83175e2cdc59a85a919763d2c7a78e291fda359c5ef908d17ca3cfa7a3cf4716c62d9c6148c0d1b9e36bc5aa8c3507ce366c5b38cf719fe2ebc5cc8b9d172e3d144a8908d0192370c6ee8d931d4a219c37588cb1b322fec5fb8bf89b9f08342f18e3b1bf21a7c6c68d791f3625446d78cf719fe2ebc5cc8b9710ce1bac0858a29012e2fec5fc91251b9e44a41db8d6a9e8f2d9c5aa8cf719fe30a45cc8b971bfe3d1c6ff8e8b1c6a2d5461a83e716ce2d3c67b8cff181a2e745cd8f451cde301454f908f201e1a7c7cd886712a23a527a3c20d215238ec602869f1cde219c4a890e5225244b614a912d01913a560858d949d4f370c77f512596aa30d41f38b9d172e39bc752912520192fde1db8efe9aeb458c51f8d751e823a646bc8b4f1b1a403c54f91429aeb30346ba90d117ee3a9c5d7911d175637a46068d7521a2) (ReplayFast.packedGroup 6 0x35e48078d8d1bf243d42f1869f041a3e748968dff226a3d046bc8d8d1bf2178c1068d89186a0f9c6cd842b1b3237fc89a8f411af236346fc85e3041a3d147378a9d153636bc600823f1b1230d48b18a3f175e2cdc73481bf112630548068c3d150e3bb47af8c75001a2fe436b9124a25b423414a869b1ae23f3469b912d170637fc89a8f411af236346fc85e3041a3d148b18a3f1f3a2a7454d8daf180208fc6c48c3507ce3a2c5cc8b37173633c458a8cf7095237ec2b69084962b2a3c6448c15211230f46c88c711dd944b66cc8b152259373e5b28b6316ce3d0c6ff8daf18021d2c73d9163147e373c7a08d79201e36346fc90f50bc61a7c1068f9d1e8a459c8ad913ca2cf37fc6c68daf180208fc8b38dff1b1a37e42f1820d1e8a362461a83e71b3636bc600917d1b3237ac54e8a9b1bfe36bc6008983047e458c51f8baf166e39a455f81bf112607dc60a84cf187a44945ce5167a2ce39a26e7cf431bfe36bc6008e7b22c6303489a8dcf15ae36bc600874b0d3e43d46c69151183d373e6e78dff226a2b5c6d78c010e9645426e7d00f14f63e6a8acd0a71f8e353474c8d8d03fe44d46fc90f51de6178c1068f4522b233dc6e751599bfe458c8078daf18021d2c56b915096d73cfc5f28f969c1b15dc8a5d14b1c1934b66fc90f50bc608348c3cb871b363d14701908d1bf62f0c3d2863f1b2e3cfc72181871d1d369e5c38ad71b3630040af8c2918622ebc71d90f5041a3d146cc8e03211a37ec5e187a50c7e365c75a8d05076e15dc5fc8da318e640fa58acdff226a3d046bc8d8d1bf2178c1068f451cde2a7454d8daf180208fc6c48c3522c628fc5d78b371cd206fc4498c15201a30f436b8b9ca2cf2e0c6ff8d89186a0f9c6cd8df90bc608347018daf1802260c5d78b9b172e2afc2a281f7147230bc6878b23196209c468f8e95a06a2f240058fed042d3c2e55f912b98b63baa5cecb9d1dd937ae7378dff1b5e30044c18baf1c36362461a8deaa2fb2a7454d823f22c628fc59b8a8f182a365661e8a8722312a3e0df8e6894f72b5c11f874b166e3b0c76a8e6914f6166c53f8a8f1c01448e8918c1e973b31d45fc4deb9bd619742428d1b201a38c436b86a117f228b437f4deb9bfe36bc60089831b1230d41f38baf1c3607dc51c86a1099e38c47528d1b0b6225745fc519d9d862aec734515b9b5e30043a58d89186a0f9c5cc8b9b22a22b947618bfb19b212ec6fd83530c7e46748ad4db383e6444a762ce691e4729fc612c1bf04693d0e6ff8d89186a0f9c6cd8daf1802260c4f88baf1c3639ec5cc8b9b19d63d0c5a78b7116da450461291930dfe0ef47e78cf70a5e44d47a091371af2178c1068f451bf63cc40cc87831fa234ec6978f8b1e463b148468ad5181241045fc8b311d1a36cc68d4c25a2823d0c5a78dff1b1230d41f38d9b1b5e30044f88e8b22c628fc60690d11d32363489a8df915c2178c821820d18be31ac6368f451b22384c612886712a226e43758d991c0637ec6f58bfa984b37fc60690d11b1a37e42f1820d1e8a39bc8b18daf180227c43a58c249b672f4c8254ec59e8a45046ff8d89186a0f9c6cd8e8b1b5e30048b5842b1886366475289051d89464e06a8e312326346a6f5ca01178637aa7a1cceb1bfe362459b8b351e862a9c7e381ff1ddd3d0e6758dff1b122cdc59a8f43228237fc6d78c0113e2458c6d98b9d19ee45046ff8daf180227c47458baf1c362b843758d95208641045fd8bf918be318c635916502362e1c60f8d1b1b1a36443f882a9185e07cc8be4b9da26a3d048b2900e9e873f1c0ff8eeea2fb3cec6a491129b6737fc68c91631b6644d47a08d79201e450c6c64e7f9a361a847184db3a28237fc6d78c0113e21d2c570904112b63b0a6cacc6f1b4a410c68d801f1c6139ee6148e7b153236546d98e7f1ae62ebc88e8bab1bd239ec55390a71b1a465c8be8e7f0d5a0f9c6d98d951cf62a9c54c8f4319ee33fc8b18c0d173a2e6c7a28e6f22f230148958a6f173e0a64785894522e2387474a517d841a178c6fc4d7396b6050c6b94e7f9b66365473d8aa71e86458c6068baf1bfe36246d78c351c360f9c6cd8e7f1b1a45f46fc916721ea2fec2f18d1b02860a64309820d162a45c47a28e031a3e042c6d34e7f9e8639ec5538d951b6637fc06081ab128a362461a83e71b3636bc600815f152e2a5467f8c2918622ebc853918b028630ec73f91871c7643d47b48d1f041a2b2c5638a851b32380c7bd82351a5a316486b8da29b6739ec54c8f431b662dac6c691591b1a2a4c54a8a9922c62cdc6a0900f1e82398c6ee820d0bc637e25b5cdb31b2a39ec5538a991e8633dc67f8c29181a35e48538b5b16d62dc46028e6f1e8a083471d85a91f36251451490e51cca44bc04d8c32a2b32d6c6bacc05232337e473791910bc5377635683e71b3633dc7a28e6f180a25444dc86eb1bba37ea6b9cc051ae638ea8c8cf45041936ce6ca8e7b154e2a4c54a8f4319ee33fc8b18a3f175e2cdc5ce8b971a8237fc6c48daf186a30041f38d9b128a03046d98d8d1bf243d42f1820d1e8a3664737915316d62dc42d4912f11da026c619900d0dea255c5148bf91d4a3e746688e631e2a2a046238f68a2a73d146c48c3507ce33dc8b18b37166a35048078f4b1e8244bc7318dcf92a226e43758dfb17f618fc6e74db39e86)) (q (ReplayFast.packedGroup 6 0x33dc7a1917922a6449489a86ad07ce366c73d8b671c822d9c8b38cf71e8645e48a99125226a1ab41f38d9b1cf644745d58baf1cd644ec4c189b90dd637e42f1820d1e8a3774701908d1bf62bac5748d1d0f4a0ef46de8d971cc939ae67b8ad7223a2eac5d78d8d2102307c8428e6f185a44a434d80c90f4a34dc7e28dc31b2e37a443389b90dd643946cf8e6b02be27c48d191650d4a0d7c24b8573213539ae60091491b7a45945c38bc30c7e0cb47358f3f200e2fac8c891a29c8339046c691592242178c106908d052a3f44778513da1463bbc6ee85871bc23e3a720cc0d1af2307c7cd8a9b153a04cc46c8e97107639047fd8ec49ccb343c73250e9978643a28c8ca111d59399631f8b8717863cfa8b3cf4322f244745d58baf22ce37a46068b4f21a236348cb898316b639ec8578c051cde3d1410685e31bf1459e7a19125226a2b5c8b1911d175630345d791671e8645e45aa8f431cf6399489d8983215e30148c85167a1a235346c6900f1bd2465c3a591509ccb449489a8ad7223a2eac5d78d8d183e39946f4914922ca0cb472f91509ccb44d4099874b1d85454e7a19153153239945ad8c051cde3d1410685e3226e44d44a8915315323d0c7328b5b180a39bc7a2820d0bc644dc89a8c0d1bf236346bc91670b523e6c61d8b6f151239ec88e8bab1862360c5d78de9227a144460089d51ee23eac7fd8a1f22b63bb48c68da318be31d46338ae51c7235845b58dbca27b1d2c56b918ca2cf39948a98a991e862d6c6028e6f1e8a08342f19137226a45e44a891a6a267310c3d88f689ccb454c5499163201e3d0489a8951152630346928db91b1a2ebc88e8bab1bd2465c3a58ad7231946762cd8e4ca2a73d0c73d911d175630345d79125226a454c5ad8b4f21a236346f49197130625447a38c051cde3d1410685e31bf135062678e06a2a73d0c892913512a2454a8accb5522b1454e8a98f45041a178c6fc8baf223a2eac7a19125226a35048a98f451bd2378461490a9150639ec6068d8d1af2434460f8b6716c61a7c54d8a9d1f3646742888d870dbe287c0308fdf1ff602ac7348abf037e224c0fb8a39046a399435084cf187a3ea468b8e11224e15244ae911b21ca38e42ff9132a2a73d0c8929135150639ec8b1911d175630345d78e6f210a36346f491970e96260c7a38c0516aa35346c3900e9d1b14648a24f4795d62ba40fb519d8e9608fc8ce4d419e86449489a8a83223a2eac5d7917915c237a46a08d8d232e1d2c76a4d41975e44745d58de91506307c6a091491b0e38bc8b24d4195061d2c6c35085981a42048688b55180945e66148c0d14de38ec847820d1e8a39bc6028b5522f144968b18a3f1e823a646bc8b55169e36348079159953e35d27a1ce7b1862360c6068baf1bfe36246d78c01047e3d0c8ac912519ee42146a091351e8e2dbc5b88b6d1d1a16a44dc86eb17f6454c61a83e71b362ebc5cc8b9b1e8a380c6fd8f3122ce33d43c1894f1886365c7528e430cc23e5a8a9c20d0bc637e46c68d791f3630ec8ad8eed1b46317c63a8c6717f22dac6b04e8d96da2dc467b8dff1b1230d41f38d9b1b5e30041c98e7b185230345d78b99173638ec87a820d1b1a3d147018d7913721bac6fd8bfb1e6218fc5c38bc322ce1e0c4a78c5b18ae310c61d8d2f1b2e3a947cd8eb51e7e3a346828d0f1e362fe27a3d0851e8645648928d41226a2b5c5408cf7154e2a4c54a8dff1b1230d41f38d9b1b5e30046068d25166e2cd46dc8f4b1f8e36347f68ea303fe37e487a85e3041a3d148468f471a0236647b48ef322a6310c4828ea49a8333dc5498dff1b1230d41f38d9b1b5e300411f8e8b1cf6458c51f8baf17322e6c7a091371af2403c2f18a6f1b1a2dbc5b88b6d041a16a45c18f451f3a30ec8ad8d911972350461d8c01047e2ebc65c8eed18ea319c89e8bf89a832fec340891b1bf63cc40cc87831d46381469d9035211a34045f28f691a3e3d645658f7b0cde31ec5fc4deb9bf645f62548d98a2b731c4776513d96d630ba8b3cbc317322e6c5cb8cf51e6234043c18f691a762a2c47e5085a24a45647a1908512a244d2842ca931bfe36bc6009163147e3d0489b900f14de16a47ce8b15987645aa892d1591bfe36bc600874b224a2a0456b8ed4a24b45645498f431bfe362461a83e71b3636bc600823f1cf6458c51f91351e8244dc6bc900f0bc629bc5b7820d0b523d147ce8c3b22d6380c8c38eec9e470aa479c51879b5e300461d8b831b1a362461a83e71d162ebc70d8c5918be31c463a8c671b222fe46178b6b17f6461c4c18acb15622cac85b8e60a30f3da4680831d01aa3a9468f8da799a22f242fd9063225b381481a4b6b97060d340f98dcfa06a34a488951599e8637fc6c48c3507ce366c73d9163147e30345d78b99173645645a78b7116da434474c8d8d226a37e487a85e30b5208347098f451b9e33dc4a889b90dd6380c6fd8bfb170633d431f8f3117861e0c4a78d971c862daa6e7cdff1b5e29ec60051599e8637fc6c48c3507ce458c51f8c0d166e2cd48ac8f431bfe362461a83e71b5e2d9c6e78cf7225a219c4a889b90dd62fec6968d8d183e2b5c5b38c01047e1d2c73d8c0d15362a746d3869f230e08342f18df91b1a35e47cd8e691e463942896ccf716c62d9c7a18dff1b1230d41f38d9b1cf6458c51f91351e82) (ReplayFast.packedGroup 6 0x36bc600898313e208fc73d8c29181a36346bc8c1f1f363d3c7a180d116ca30a474b8e3b041a36648c08d389e9f37ec7a2820d1c7645046368f4e9bbb34648a14ac1981a35e460f8f9b158231b48224f4f877a2b048224d3997262e645cd80af0c7e3acc69c8f32a3032a7454d8f431cf630c43658e691b4606fc8c0915aa24b454c6ff8d89186a0f9c6cd8daf180227c47a19163147e30348928f4f22a637fc7a180d11bba363487a8ad522b937767a180d1224a454c6ff8d89186a0f9c6cd8daf1802228c4c189f1175e386c73d8c29181a35e460f8f9b1d2e38ec1068f451c0637747a18b6516ce33145c28dff1b1230d41f38daf1cf62ebc5cc8b9b1a621adc5e182950d361e9469b8bdf1a060b5473f8dfa97bf365c600898303ee28e45918d0f1a3e36b479f8cab0de63f526eecbfb1bba3d0c5b38dff1b5e30044c18baf1c3639ec5cc8b9b172e02bc3738b7d0d3634dc7988f331a06223c51c85191a35377656c8ddd1bf53d3e8688d4d1c2636346fc85e3041a3d147018f4f028644dc87a4f4f9e862d0c6ff8daf1802228c4c18d89186a0f9c5d78e1b1cf6458c5cc8b37166a2e6c5cb8f4b1e9e403c7f68ea31cba2fec56c8ddd1bf602bc3738f3311fa223c5e48bdea26f450488dcad518da410a72ecb4317362e5c35b8e5c9bbb0b5439d8a391cb214647304e7f815e3cc2892d1531bfe36bc600898313e22ebc70d8f431cf6458c51f8c0d224a2d3c0a190d11c26363487a8c6d228228e437f90450d422cc47305125a2a637fc6d78c01130608fc5d78e1b1b123d0c73d9163147e303459b8b35224a03448688d4d1c263d3c6c6900f1cfe37e42f1820d1e8a37746878baf1bfe36bc70d8d010d42446c7188d1f195a346c6d6851917822fea6eec1f7157e39a2892d1531bfe36bc60089f122c628fc606912522a637fc6ee90f515aa45726eecb6316ce454c6ff8daf1802260c11f8baf1c3639ec6148c0d1b1a35e460f8f9b1cfe450471d820d1e8a446c0fb8abf1cd144968688d4d1c2636348078e9721e9446e6878dff1b1230d41f38baf1b5e386c35084cf1c62347c7528d1b19aa446c28c812d17f62f046d651539bfe36bc60089f11e86458c6068cdf06320a6410d918b1a9a363480790f52282459273fca390dfe197473f4f439cf644745d58c0d175e2e645cd8f4322a6449454c8ddd16b62dc45b68c051cde3d14616820d0bc644dc6fc91351b1a2a0456b8d79234e33dc58d91a722a6449454c8f431bba2d6c6028e6f1e8a08342f19137226a37e45b68b7116de16a47e4917896373e6c61d8b1b22f22e0c7218cf715ae2a047378b9917361d2c7b48f251a02259c894913f1b3d390e60089b90dd6367c6de8f31178618fc3c1894f1b2e390c79f81871f2d2c6e61d90db12be2c6c3c84fc999ee2b5c7378c2d153244745d58c31175e2e645cd8b971bd23f2467b8ad7150239bc54c8b991736057c43389b921ca367c798878304ee34ec6e191292346340461b8c431ed13f26600886713721bac8728d9f1b7a3cc45c38bc30c7e06643c1894f1f9234ec6cb88fd21d62dd468285770bee368c6718c6b22aa39b28d3d1251bba2a647a18b5b180a39bc7a2820d0bc637e46c68d7922a644dc89a8ad7150230b45b78e7b223a2eac6068baf234e46348bc874b143e01846f48b830b5214447fd8f9b18763bb47d5831d01aa317c63a8d01224e345c6d38e389bbb458c8928a93201e3d0489a8ad7181a34946dc8d8d175e44745d58de9232e1d2c8c68f431532377410685e31bf144968a98f430d5a0f9c6cd8e7b22c628fc88e8bab185230345d78b991736449489a91671706448c5a78b7116da16a48688e131b1a37a48cb898314f633dc4dc86eb1d8a2bac5748d1d21520ef46de8f451c06343c5e18dfb1e6218fc8504ec59bba08342f18df894f72ebc88e8bab1bd229ec8cb5123981a448c8688d8d1e86458c6a6900f0d5a0f9c6cd90a3224a44d47628ddd041a178c6fc50a1a142253a762cd8d175e44745d58de9232e1d2c56b9150a247454c8b38ceb1e86449489a86ad07ce39ec5b3869f224633dc7628d8d13721bac747911d17562ebc68e8d2d1b793a3e6ee820d0bc637e2891d1670d3e2d945b38f43224a44d48a98e7b22c630348918d8d227645648078a7b1f353b1667b8b8315ae44745d58c0d1af2307c8428f9b026639bc61691290f4a365c7628c0113721bac6cf8dbd1786390c31f91a51d1d3b1654e8a9b0e9608fc7628f24a2472e0c88e8bab1862360c6068baf17362e5c6bc8c1f210a448c7cd8e6f0e9601847ef8f45185a14447fd80ab1cd2083455f85450bc607dc51c8d611ac637a45918d0f19623a5468b51679e86449489a8ad70d5a0f9c73d9163147e44745d58c0d175e2e645cd917922ce33dc89e8b5b169e2dc45b68e8b21a236346f491970e9608fc0af89f10f963af45d7911d175637a48cb89831e862db45b88cf70d5a0f9c6cd8e7b18522e645cd8b9710ce26e43758fcd15d62ba468e90a9077a36f47a28d99092e37ec84e8f310d4a0edc75382769f9b377410685e31bf13af67098c6d20723b2c05a81a112b630bc6fc85e3041a3d147378c0515d62bbc7928e6921b229fc6c88d11170209ec6598a791d7a37ec79881991ae23f3488990d3206544f68b38f43224a44d435683e71b362cdc59a913d22ce))) (q (q (ReplayFast.packedGroup 6 0x309435683e71b36428c7458d9119722e3c451898317362e5c7a28e6f180a2e7c5eb8bdb22da36f48928ca3223a2eac5d78c0d158243446c691530d5a0f9c6cd8f43227645e40a190a31cde30148b68dbd17b62f5c73d8de9232e08fc8b18d4d201e28fc14c8e13184a3a2c6c88cb9171e228c4c18613215e4394365914b07e637ec56c8e8ca297452c468919b230544967018b43224a2b6467b86e71d1a37ea892cb7d052a34cc6b8916f224a43943659158a24308342f18df89c1b31ec78d51599d6615b481951258a1e28e455f8e68a2df14641d99144a30728e437f865d0d424512746c2d50e7628e472c8e8c994739ec6068ac121a236345d7911d175637a48cb823f22c635347a19153227645e40a1900f147e0a647098a9d15362a3c11a8c3d1dda31d472a8ac122a61ab41f38d9b1e8644ec8bc8143214630348688d8d1bf2178c1068f451cde30145cf8e8b171e2e545cd8b971946458c6068ac11a9a3d0c8a9913b22f2050c8078a3f0532384c35683e71b36428c5c790d11b1a2ebc88e8bab1bd2465c0af8e7b2306364465c90af21ca11ac8b791249947380c5a186b71786397414a87a51c0a365c79f87ed0de640d46518d469cab02640c3834d22e9309654e8a9b22b639a461e8c24a15f2a7454d823f151e365411a513ba2a6303456090d11b1a2ebc88e8bab1bd2465c4f88d4d1e86458c51f913b215e2d6c10d8e1318da42948218ae31b7a39546fc50af975e44745d58de9232e27c435683e71b36458c851900f215e2ebc88e8bab1bd22f5c5ed914f22c942be6028e6f1e8a08342f18df8a14b44745d58baf06be1fdc2b990a4a27730345609163147e3d0c6a6913b201e086c7098c6d1d162d6c5c9915321a236345d7911d175637a48cb898313e2057c35683e71b3639ec56a8ecb1b4a410c68784970ae637e4617909b0bc632dc1068f451cde30148578cf722b233dc5c98d8d175e44745d58de9232e460c2158d911c1a36628acce03178639743d28d971d5234140f9903f1b2138363658e0ca277303456090d11b1a2ebc88e8bab1bd2465c4f89163147e44ec56a8f4302762e4c6068ac121a22aa46c68baf223a2eac6f4919713e22cdc59a88d922ca40e41af84970ae6317c635909b1d1636440f990310e4a376c7c790f1210144ee74b8e12a1032f6c8a74d75a2da35d2560d1530d5a0f9c6cd8f431cf6458c88e8bab181a2ebc5aa8b4f16ce2d9418c80d122f22b0456a8b851bd242046c6913b22b227c44c1900f224245347cd85e3023631b410690431e8a380c68787f7092e15cc737909b180a34748578dbd19ee39745e1869b0f4a34dc6cb919f1d5237ec1db917ca1032ebc88e8bab22a63d0c18c80d122f22b046f48b8515aa2d945b38b551cf630348408d79183e42147cd91591cde31b474b915513e220ec7ec8c0122923fec33d8d391cde30b47a18e7b1cba1adc34d80c91a6e370c8cf8eb71b3e44ac8724d399b7a34e467b86810a1e44a485990e5052a02bc8c08d5e9a7319ec51c8abf1cd1357e6998eb2a2570b542548a389583454c7a180d122f20c645aa911d17562ebc5608613085633dc8958d8d1abe36f468e8d74a2572b0467b842b0b06184c88e8bab22a63d0c068917906322d9460690811af2307c84290e51f3645646cf912b1e863a5c41d8ffb230234e2895cdbd180227c474b50b38d5a0f9c6148d9f1bf642ca6afcb93181a458c5a78d8d22b2403c7cd8c6d227627c45d7911d175637a474586ad07ce366c56a8ecb2086369489084970ae6178c84d820d185e366465b83b723063644892c6cb22952b068a98b551cf62b046c6913b22b2260c7a38c051cde3d1410685e322412b065d7911d175637a48a98f4301a245e418c8e7b183e42147378f45041a178c560912522912b066068d791f3631b460f90811fda2b04821904514722b242518abd022e19ec4008e111ff61a848958d5e9fdb05547ec867b14721bfc32e86a11c2144967a18df9181a0c646c68d791f3627c40688e9722f1454e7a19163147e30346ff8d891b5e30d460083e713e2366c8a991251fda454c6ff8daf180227c468c8f4322c630345a780d11e9e43d48a08ad52286410c807915e9e9f3d0c7a78b8501a22d945b3912519ee454c6ff8d89186a0f9c6cd8daf180227c40af823f185230346c68d79183e3e6c74b8e3b041a3d1484682951a663a8c67b8d9b211a03246e18e031e8a3d0c75b8d99095237ec0578cf49d472fec340850f1bf6366405791811d653fb68688d4d1c2636346fc85e3041a3fb46ff8d8d1bf2178c1068f4519ee362461a83e71b5e30044f88f430c26160c5fd8dfb1d46050c87a914118da2b548214ea3966e2cd47a58ea3233d3fb67018fed028644dc87a4fed9e862d0c67b8daf1802260c11f8d891cf6458c5d78b37166a2e6c5cb8f4b201e3fb45be88fd1cba34045688bc917f6347c48d90b7077a3164785516f9a0a15dc8b78d90a33f2e645cd80af233d3ade6188b99172e460475b8d050aee45bc6d14f4f9e8603445b28b4f224a33dc8a98dff1b1230d41f38d9b1b5e30044c189f11d1639ec8b18c0d0c26160c42c842b17f63d3c6fc90f50bc6450410683bd1e8a36646fd8ac11bba403c7cd8c6d20862b6c6c886cb1a713d3e6ff91251e86184c5fd842b10b2160c0688cf722a6362461a83e71b36) (ReplayFast.packedGroup 6 0x467e05e875d02a23b6a8c9cfad1c2136d628c83b31c2138c633686fe9abf05742bb8ea89e6314641f08ed89cc319b44ae8a3896e32ba45778264a30f31546298f749caf395c7084c3598aa046c0958e77164e384275dc8210e763aea6d9cb871b06317c6378c6318d638e46b08db31b453dae5448ad52086410462c8c5702363a0c7b58e111eff2c4c7bf50e78e86287c7ec90e71f5530c67ec8f6ca1cf315c82150bf8c6e2a2462c8c57217e3db2840cc6d207145063d88c431f5534ae6959032a14b0b5439d80bd1d75370628881f110de3702560cc770e9627c4764895b102a2b02858cb132161426670d835f0ae642626b9cc7b214d462e70d8187013245ea66ece1b0cde17ec8bd4b358fc2346a5cbc7e1147137ae6cd8deb1e892e6e4188ea4a2b734040154c0d978235d6666906ca00336fc67c900109ad411602a8f9aa243208476451638d422c4c5169162a2f30b5476d516398f63dea8cbc11b1a353d0e7a18d60a2672a248994c29a23643d26ffd03912b63c92560d03918aa3dd27a1ce2b1b4539ee56b8baf82663c9288ed11d17562ebc73d8f4315822a9c6ff8c291b1a37a48cb823f22c645e48908c3b1dda2b046148d8d175e44745d58de9232e411454c8dff1aea36f47a1916322f2303462c90a7154e44846338c751d1639ec11f8c3b22b6364465c916b171e260c35683e71b362e6c5cb8df9185e178c138827b041a3d147018e6f180a2e7c5eb8bdb1a2e37dc68d8b3516fa0a546b88e051f96444c81a85cf1cd2337478f4b3599ee1b9c51c8b378fc237ea606cdf90bc608347a28e6f180a2f5c5ed916ea2c744745d58baf158230a46c68de9232e08fc73d91631876436a8b1cac1153237fc6148d8d154e458c6068df90bc608347a28e6f180a2d6c8b88f4302762b0454c8dff1d1630a46c68baf223a2eac6f4919713e241146ba8dbd184631ac6c88b8518c62a9c59b8b35185e09ec60c872522d23e3a853c0d516163dea614cdff208a2b045538a991e8639ec61490a7231635cc61d90a5223620ec7fd90da9bff2b0473d8dff1b5e300411f914118763bb46ff904517f62ebc6d78e1b180227c48408ad92282439c61890f51d1639ec11f8ac11876456c5498c0d1a4a3d0c0a18db91b2232e45538d89166a2cdc7a58ddb186a0f9c6cd8df90bc608347018f45170a31d46338bf9185e09c4889918711a2143c6cc4b9989c63aca618cac1154e37fc7a1904517f62ebc6d78e1b180227c48408ad92282439c73d823f1876456c5c28d89186a0f9c6cd8c2918622e645cd8d8d1b46429c5b88b6d028638ec1068f451c062d0c7308cf70d02143c6fd8d991e621b2c6af4e619e8637fc6c48c3507ce366c840904517f62ebc6d78e1b180227c456c914121ce30a40a18e3b041a380c5a18f4516da2dc45608e61130639ec5cc8b9b172e28e437f8d0101aa38c468f8d1b17921f8410b8dfb0d361b9c6da4d5f9abe0662730c51907663982873cc6d21cd45068228dff17f62b646d78c0113e22ebc70d8ac1154e3d0c8c591211b1a43d48a08c232326410462c8c5702363da468d8acb216e38c2840cdff1b5e30045609081187645aa840d0811b1a37fc6d78c0113e241145fd8ac1154e3d0c89090f522d6315c61150819bfe36bc6008ac1154e3d0c8c58c3b22d541165608a9315323d0c73d911d175630346928c29175e411474590811876467c6f49197047e456c5b08c27233e2ebc88e8bab1bd2465c11f8ac1210230ec73d8c6d1c7d309e8bc8d731b72364464b8cb9184e395463a8eec984f2e5435683e71b362e4c5cd8b97184e39bc6028b9f1bc2380c5a186b7178639746a387a51a6a144c81a4c279e8a309a5b0cac1210230ec8cf8baf223a2eac6f4916b232d467e5609081187641147a18aa7153239ec88e8bab18522ebc6c690a71ae6467c5608a99208a2a9c6c690a7210230a47a18d73187639ec11f90daa33f37a48a4911b10763fec86d508195822a648228e8b154e3d0c88e8bab175e462c8908d8d22f237a48cb89f12102467c5609045154e3d0c8c58d8d224245e45d7911d175637a4840919713e245ac62b8ad52085467e56a904318c631ac6c886ad07ce366c8b18c0d1bf230bc2f1827b041a3d147018e6f1cba301414a8b5b1ae2392c8b85081953237e42f1820d1e8a39bc6028bd7210141165608aa71e8639ec59b8b351bfe36246d78c3518020f9c11f8d9b208a30ec8b5919f1bf2178c1068e031cba0a545b0814321b643d28cfcdff1b5e30045609045187645ac73d823f22b6362461a83e71b3627c47a18b93154e30c46c18c29175e36346d190a70286467c7a18ac1154e363485381431cf637fc6d78c01047e411461d915b1862368c8b58d89186a0f9c6cd8b9318522ebc68791411c76083470186b7178639743d28d971d5207cc5ce519fa23638ec537820d1c06397414a8d711dda317c63a8c6717f236cc6b050459bfe362461a83e71b3636bc600898313e22ebc70d8ac1154e3d0c73d918b1b1a37e42f1820d1e8a448487a914123261bfc1de8cf70a5e37ec8228e03233e37cc72e504593e245ac62d8c57208641145648b31151a3982890d163181a050c14c91709583303456090d11b1a44846519153227645e473d8c0d158243446c68baf223a2eac6f49197047e458c6a68f430286403c51f82991c26)) (q (ReplayFast.packedGroup 6 0x2aec6dd8af10a5a36048288f611b622b147408e1903d942466dc8df91b1944a66388ad31add3d9671d917c9cff34946cd8e7f1b42178c7b2815f1c1217cc58d8a931bf236348688b5316a22d145b38feb019214f45788d81178e44a273fcd9b1cfe424486b8ded1536455c60a4cef9b42178c8988f9b1f3234548638cef1ec946c68d88d9b235a366c69291b31a4a366c7478da11b32178c6458f64a3673f248be8a93213e46cc48b815b1fae1d0c4af8da10bc637e46c690d116a62d445338de31b322a6c5698a6d22620c2c0da81bf1f7e3d04731856922a2147454751b395a63af28d8cf991b42178c8988fc91f3634548638a9320f146be89a8d80991730f46388c8b1fae257c4d18e44991731c45698d6ea35b345489d91ad19162f7c60b8da10bc63d92645cd15235a31c464591af1d45322e09985691a2a2b4c8138bdf21ae06d40df90b5122e3f5c6f18fbf0e86257c6cc91510a3a39a2781cc99178e3fd2677ca931bf236346bc9078a35f1d0c7eb8ad31add427e54b8a9d213e41fa780cd4b1b4238ea7e4cfc91ec93c1e78389251e013d966dc8df91b1944a63299128a12336e46c68da1212146ae8d58f4518e2339468a913b218e46b47b28d15227646b486391af22ad3d968138bdf21ae06d448b8fd71f82257c3a1859b0ad206fc7618f2d1cd23d9467b8c3f19fe33bc75282c919ea3f8c6e18c8b1e053be64028ef8a35f245c7eb87431d463f028d6ca612092409a8d5cd211aaa378c8be8c2514cd46a66488f92a2332a246209118a19f0b6412f90cea3132c4c8c451838a223adc71c8bd3230546666418f7ea12740d43f68f3a966b160c4c18d0f166a39528b0c42b134639a453c8ee296db138c5a18b6d1d65375e0578dd6966b458c51c8b351a2d387663689f115aa3a5c8078d4d133a38746d29144a1ab197470850f798c643da73cca831cf1455e56e8ebc9e131fc470b4ec78cba3b1a850cae1150e310420690a11ebd3ac665f8eb0a1f32f641548eb510ea1e547ca4ecb98c63b2a83acd4b183935466a88f989ad7061c6de4bf799a64052618cc31207138de37c8ef4a34302344ea8f709aa3354471051a5987a3d7a58dcb1b1cde3d146908d5514ce4694612513996262c8c2094ff9849a3b6a619cad51d1929ee8ba8c6f2086369453d512f9466258c7ca51919ac2360a5f5c5b119a23c42890cad702464482732cc2514cd447e5868785223d390e5d28ba11c8539ae66590149c8330945334f799ef21a847bf50d3961a184c76c4ea79a3234f467a4e7f9cfe28fa7e6c35f0ae6384275ecc711add2ebe2458baea27b2b5c46c8e95891640e28d2cde322f934b669e8ddb183e3d72747cde322f942863a58a891ed2223476a4ec5950609e46ab4a7b803e451279fc48b1b0d369e70b88a322de143c6d3512390ce448c76a91511502433a598cad71dae35745658b30a24f449c79f51238fca1d9486751679c2e228c375916f1b4f285c6ae518d98ca463275dccf702ba142c6de8ebb1bf5449e7139034a31b25bc7364b7584be0b648714c378916103487151a399da3d7a89fc7e50eca3eba721c63f1bad39fe7458e349d832b5c7604ca395ae33dc2858ca2a0bb14b42ca90549f8735846b18fc31c3e4172602c105011a433a892ceed131a3cb2765c3c1224a3b2a58dc6ad07ce366c58d8c0516ba2d7c5338c251cfe36842f14fc99b42178a612cc2514d6354a58dd07b1b1a37e46d085e29cff349473f8a99152637e46028d8d16b636e28d3cad3207d44d65e380790e5939fe6818c05153e37e46c6907e9a072d546c790d09a632f7c87d8b5916ae34c25efcb5316a234c66128a66a2bb187472f8c2c9bff1d2c4f88dfe9fb32b544af861d1fb2397c6ff4ddd90ce3b540fb8fdf015541fe83f8d249e1731c4569815f1add436e7fd90daa26f33847764cf591c63bca751cad714fe04cc2b48f24975f2b5c53f8bae9a572d0c27186cb1a563aca846cc6707063cb2824d0d71fae1d0c569919ca28732248444d19997234628afcd712021298656b8663150a312461d8ae718e22984715815b1fae3e7c7d58fa90e86257c7928c2d1dda205444e915f1ced29866388ad70cc62a145308c3b1526450c792878f207a245c7eb8fb912be41228afcaf920a1450e61d8a930dbe01847dc8ffb2091435e5698c7121ad441e6338383220d346668c90889e9f40cc68cc311205d46066a4902ea0bb3a4c60880b920b941267768f2d131a4122859cfd712be3bb2894c72d042e142c679512b98ce1514796511598da445481c4eb79a2e007c71c4ffd978e194c75c501b95f22c9c18e86eb20a23ff480d4c2d95022b5c4338ed4a29b2a4c6f1914c9a7314b401f9054a10b219c8a8506b989a41aa60fcbcb17a23d4a6afcbc31abd42d685a90e4a2fb349485a8e20a29b3544712515987123d7a760c8211d81460e0d18dee9d1b318c765514b8346346a872ce21182d42be81c91258e5640ea612d0c71aa5399e6f18e67227634946a58d831c4144ee8638b32a1573544855515399c24472760c2f51d8142ee00690ba994737ec4108ec0951b376c8184b318a2e3b026f9cb1120d12e7618e8f689b2f144472c8d5d1a2e14645e98dee9a6b401478d4d4790aa40c272ecb1121793b1e4da8ec6984f2b4c2ca8e6c96c331d41c9823f1386105c78d8c5b1dd9) (q (ReplayFast.packedGroup 6 0x36f45ed8bd716be2d74753914f20a243d46c68e7f14d6354c5334ea79ce22f746c48b1b22da37a470785f31d7636f45c28d8119ae3f8c0af8bdb17ae3a9c79b8beb20e238247b28e5b1952435c8ba91090a3e463a753cd89163617cc6c08cd717462e7c5af8b5d1d4e38d47f189f116be2d745ad8b551922299c6128e7f22e236346028c289d4f3c4464388eca0a32c6c6c485f31b023cdc8288fe302be2b4c6388d6ea0a33d9465c8e08a31f001c77a4e09977e2e141b28b9516be2d747c68d590e4a3ea681a83af205d3d967458b5f16ba364473f8a6b1aa6299a5f5cfe307261ae40af8d2317b62f5c62f8cb9197a32c48ba8e5b012e368c6898c2f18a231ec019844b1d22451279bce3516be2d6c5aa829922e229ac5ae8d5314cd450e81a87ed1e7141c65ca8cd719322e8c5cf8b5d1e2212d41e58e05195e40d4626827120e1425628f916999863bd28d1ce351fc627c45ad8b552196363487a91a322d2459484a51a39c6a2d6c5aa825f234543860bd911aa3470b6484a4ca99ce22f746f48fe302be2f6c5eb8e5b22ea147c6238ca9194a2efc64c8ef50e46153c6b38f390de63e4454591a320313aee5ed8bd722de2b6450b8fe3114637846ae8ed913f22c3474f4af79fc627c45ed8bd715aa29ea7b9cba5173e2d0c4154e0f9ce22f7458d8de922da3f8c4518de117b62f5c7078cf709c60fcc2358dbd22de2b647b98b091dae3cc476c8af71a361cec68b8bff1ef61a847014f739ce22f5c5ed8bdd1b1237a48b78fe3114617cc5d18b9f1b02285c66b898f1ee635746c98ad11a0a3aea707ce8b1c6a2c6c6c485f31c1e3f8c11f8bdd17b62f5c5d18b9f16be2d745ad8b551f1a299c6438f490e4a169c2a784d1184a23b46c98ced131e36045d88b8521c2450c73f8d8d1bf23cdc2f191751b4233445f58d9b194a311c64891011e2e45c46c884ab180a31c48928c0a9d7740644764f379ce23a2c5ee916d1fc62f6c5eb8d0d18fa430c6de845f1e763ad479b8ad120d20c146c88cb9220139fe6928b5b16aa45da7f1ce7117ba2f6c5eb8e171bd1430e5848c7d2185450e7388bdd22da2f6c5eb8d050c461e548ba8dbd18fa2c2483450858d021b646ae50c795b21bdc86051059706441289dcd15227545766928f011b0638827b9ce7115b22ea45ed8a171bd2385c8b788a31db1402e6e68daf0be52cce7128e211a4a29ac0a18b32a1532a4c54d8e2121ca34940688b329ceb2a7454d88052256313c61e91071ce942ae5a18b411c0636c68a68de321692eae6908d5514ce30946f1917c9ce339c45d58b1b1b62383a531cb5b1c6a2d548644e6f947e38d67458e349ce339c47378f4514c642a48554a6b94d2299453590269fb746c46cd8d1522763f6c8058f7320163f6c8d88d9b1c4a360c7808d9b1a2a44ec8ae8d15218e38946c18aa7210a366c6a58de31b32338453f8ad710ce3b528aed15d1b3636842f18e251b0637e48a18da29ee7409c5ef8f731c4a36846c185e31e0238946c18df92286368a67acd211aaa39928aecc671b42178c7128d83187a352c6fc8de31b1a36646dc8c170cc645744d18eeca10b3f0436f500b9fb6345489d8ad72362366c54985690266402c5498fdb1a2a46c46cd8da1210a345489d8c3d0ad23a8c0308ffb2256366c6d085e31bf22a4c5c18cf51a2a2f7a67ad0e51b06368c6b0827b19ea3f8c69e8c892111421671d8bdf2169402e8138bdf037e42d48728da11c76378c6c185e31b3237e46d19143100a2904805861d1cbe4212805d12b1cd2313c88386c91cbe402c28e9150a2872e0c6b0827b19ea3f8c69e91429fb7345489d91b11b363f6c73f8fdb2362366c7128d831e02366c6d085e31c4a345489d8a7f187a2b5c58d8ebb1a2a2f7a75dcebb18ce3d948a686631bf23d146d18fa91b8633d27d4cfa90cc6319c53f8c3d15ae38243a5823f1ed23b540608eec9c1333b4737866315ce319c53f8c3d189233c456b8e0f1c1217cc8c78c67187a33c450f80611f3e3eac7fd8eed01de2bc4828518f99463c9476a8821102a37ec5788d81175200946d88de9231e3734753895f0f222b3480d8faa9f533ea461c8a1f0f223dbc76a80c11dd93d967e48c169cff409c5ef8e251b42360c2f18f731d763c027b9c59b15ae3f2460b8663187639348468ffb00c136ee80b90649d4f4494776900d19df33fc77fc5931dfd3aee7128d831bf23aec6d14fbfa02a153a7edcd1522762b5c8d88d9b152615a40998fdb1a2a2a4c8d88d9b1b423efc68a913b187a15a475180611ff644ac6cd8da10bc637e45498b1b170633bc7a28ea71a2a36ea753d0e51b063a9c6d14fbf9c762f7c85a4fdba04e2f7c0df90b521ca368471d8d830bc637e46d18ebb18ce20145208fdb086a3ed47df8b05180d3f6e734912b189e3be43648fdb1cbe3dcc25f91509d772e0c753cd6104f63a9a6ddcb4514fe30f47518a1f1f5233b43a58e090be601847fd8f9f0dbe3eec2888cf11c1e2d9c57890511b0238546dd8ba9178e31d46d88de91d7638e439686f9199e46ae80b80c89d771b7c7de874b1802142c75d82d51bf533be6908d55184a299a8d8cd9b2362366c6778d9b2356427c8d58e7f2356366c6d08f651b3636842f18d252252057c48b815b1fae30047048fb31f3e42446388ce1187a257c79685f319e22b4c58d8e0f157a) (ReplayFast.packedGroup 6 0x42e40a6893d19a245c46058c051c3a22ec1268a3921ea07dc6878cbd13aa3bdc6a68d0b201e224c67e4d23a2ea41448b18d171a3605443f0857d1cc2133c4ea8c051b6e3fe66a68e13201e062c05e8ff9181542e658d8d9b07ce3a9c19b8b931b1217cc6db8ccb217236045df8ccf202541c68d58f729d4f2aac28f90ee9c1f383c5af8b5d1d4e3a6c2f18df91b1a39fc5358d5314cd3a9e7538b1b1b1217cc5788d81177e383c5d28b9f16be2d745a186b70b4a3f4c14a4e0f9d4e2e4c7078d89163617cc5af8b5d20e233dc23586b71a46468c5d38d81152242e46db8da10bc637e46c68e7f14d6354c53351a39d4e41c423591a31ce23a9c5c9907108d6172c35b8e0f163636242f98d2317b62f5c5ee8de91d7645d45788d81199e2efc73587970e4a28c433988690a9e2e8c78885951ec93c467388e0f1d4e41c42358b1b1b1217cc35b8d2315e236045df8bdb17ae2f746f48ebb22ea333c78885cb19ee3f8c0758de11e8a29f42b78dd90bba3b3a53ecfe3057a11bc0758de11e8a2aac768816b0bba376426790871d5629f480051a39a9e178c6fc8d8d234542e67388e351d1607145888bdd1bd23f8c15e8bdb17ae2d7c5ae8b5b16aa3214267856f217a381c40d868d187e45d45338f8d184a1c9473f91711b22330c6a34a9196223f8c15e846f1bc22d7c5ae8d991a9e36dc2f18c85099e294c54890b91a0641da5d1cbdb17462e845ad8cc12226351c78b905b1bfa40dc7864e6b9f0e39aa788cb5f16ba33b475c8f489d7739c45ee8de91fc62f6c5eb905122c6345c68d83151d75348e7388bdd1b122c6c6f48fe30726057c2f98d2317b62f5c6828af11b020d9428f917520a2458c72d8d171b46346c6fc83150bc6394c3368d4ea3472d7c73f8a6b16ba354c53350719ce238d458d8d890be62bc46c090711d4e2efc5c98e0f17ba37a47f189f116be2d745ad8b552346343428f8f8d14ce169c6128ea91cfe39546c68df921ea178c8678da11b6e44cc6a69165201d468e7388b1b1b1217cc5788d8120e22f746f48fe317b62f5c8ba91631a2e346c18a8eba995332fc8184d93988a00346a04ebb9d163a9c5c98e0f1fc60e4c5af8b5d1f1a299c3928c251cfe36346fc85e31b4236dc4658c7f1a26394c62f8c731a0a0f346c88af71a9d41c67388ea7177e2e4c5ee8de917b62f5c5af8b5d1a1e3e342d38ea90a3e45d4828cfe317b62f5c4ae916322892e3e6ca8d989a8331fc4658d409d4f39c47078bdd1b122c6c8b685f31b7a3a9c5a18af11b022e3c8288db720e239c45e38bdd1bd23f8c4518bdb17ae2e945cf8b5f16ba299c7f58c2501923aec73f882b231236343298d171bf2346c2f183511a9e27e43c28d5ca0e339c45ee8d89163645b46de8ea715e217cc6c08b8f178e2d0c5d28b9f16be2d742d28fd3052941465af8b5d1b42178c6fc8d8d1cfe29ac6a98a66971f39c45ee8de91bc22f6c5eb84e30dce2e3c6cc89f91b4d2e3e7388bd717b62f746f4916f1fc6228c5af8b5d17fe42144fc8d4f0bc637e46c68e7f14d6354c5334af78d9640c275dce7117ba37a45ed8bd722dd37c67388bd717b62f746f4916f15b23f8c4518da11d3636dc30991891e624512753ce7117ba45b46de8ad91bd23f8c4518bdb17ae285c8b790d31d36178c6fc8b5f1b1a39fc5358b5d1aa6299a6f9c61b07c23b32861ce7116863f8c5d28b9f18fa430c40d8dbd1be61adc5e185a49c1f2bc47074d85838a37ca707ce711c1e2f746c48b1b1bd245b47f189f10be636145ed8bd716b62d546c08ea71be23aec6de8bbf15ee39c458d8d890be636045ee916d1bd2383c7538df11d7636f45df8cd71fc6057c6f08ba3173e2e3c82890711caa23b472d8d93176e32a48d18e711c1e2c6c6c485f31b023a9c6f88fe302be2f746f4916d1d7636f48288e551cb62e8c66b8b9f20e223b47888bbf1b262edc6548c9d194a0a2c6878b8f233e160c7f1815f1cb60e4c6918d831bc23a6c74f85e3128a0f348418df91ca635846b18da31a1638228cfd19f1b5237e42f18ce11669468e5ff8da11c0636642f1842b1bf2467c6d44af795ee45d428f91a3195230a42f18e3b1bf2453c8708d8d1e6e432a614cda11a9e12a45ff4af79ce22f746f48fe307262f6c5eb8d0d15ee353c74d83cd0cda458c68b8d1b231f0c544ae8e5295ef36145ad8b550bc638ec57b8df91b1a2dd259ace7117ba37a472a8fe317b62f5c6a78e9b0cda2cd2654d0eb015e086469b8e429c1309ec7494ebb9bc23aec309850f1d3d41c65ae8b5f190d37c65d18b9f00f22f1c6f88f729d4f2c6c6c485f31b022e8c5cf8b5f16ba3a9c03c8d93190e23b2753ce7119ee2c6c6c485f31b02335c7078bdd1bd245b47f1839302be2f6c5eb8b851d7636f42e58ea71a1e216c8d18e551cb6467c6d48df90bc6353c74d866d079a458c7298beba1da345a6d4cd2317462e7c5ad8b551b1a368c8658cb91922351c6d48f10a33f39c45ee8de922da3aec6de8e551a1e3f8c1c987cb1bc22f6c5eb8b5b16aa31d404b8d1318f6345c68d83151ca60f3457f8d4f1b323a7c2f18bff1bf22cd48cf8d8d011a438a8d1ce711d4e343c5ee8de91fc627c45af8b5d1e6e468c87090f514ce363473f8c249e6f2c6c6c485f31b02335c5d18b9f16be2d746488f11190e23b2753ce7117ba45b46f48e0f1d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e605e917897bb39c45ee8de917b62f5c56b916d22de1bac71b8beb1fc6228c5658afb1db12fae6708fe30e963b528b6cce11ce22f748b68dbd17d636348918b5b019236846cd83e71bd23a3487a8e5515562b5c7f1874b1506254476a4aab9d362aac7388beb1b1a2f746c48b1b22da36f46918ad72246343c5aa8dcb171a2d7c5ae91131f1a1c92555cc2f18d22aac8388d4e95572aac5d28b9f02ba2df432990ee9d1b39c45ee8d89163645b46de8d2317d6363456b91231a1e2d546e58fe313e23a3485c8c2e96ab3f8c4f88c5f197243d427f9042a24739c47f189f1163636245f58d8d224643d427f8ad717ae2f746f48bdb229e410c62f8c63185e348c6e590b8a247362458d8d231b962e3456b8da11fc61d2c65c8b5b14a209dc47f903519c2448c541895116aa44847648d4f17fe33640348e42a2473a6c3f68bc31e7145c653f83571da92d5613c8fe30e962a0c76a4b5b96be2d747f550b99a462d7c5ae8b8122263e343924beb96be39fc5358b5d1aa6299a691ce8b16be348c6c88e7f14d62d746a98a66a0e30f34838866d17d5348e7388bdd1bd22f6c5eb8d231c6a42e47078fe302be2d7c5ae8b5b16aa299c5318c2522e238d45ae8b5f14ce309473f8d8d1bf2178c7078a6315ba3f8c3a58b5b16aa448c5ae8b5f14ce309473f8d8d1986383c5318c65219e30146178fe302be38aa891d1231a9d45c68ab91709a4745d45698d229ee709c481a518d95a646327dfcfbf1de935a66678bbf1ad1433e7388e351cfe363456e8bdd22da3f8c4f88b5b16aa343c867803f1c6d433e6de834d21ea433c8214e379ce22f746f48bdb17ae459a632ce7116ba2d7c5338c251cfe36347078a6317ba37a48b68bdb17ae31946358c2f21ea38dc7388b5f16ba3e342a78f4917ba45b4682803f1ee636f271bce3716ba2d7c5338c251cfe36346fc85e31b42366c1f38f8d0a9e3d245ee8ea71ee538de8b38dbc980b2d7c5ae8f8d0a9e3d245ee8c051762333c71b4c05901a188c7244f73869a3bd47248ccf101a2ec285cce711c6a2f746f48bdb17ae2d7c5ae8b5b16aa42e48ba8f73180a31c48d1859514ce309473f91711be236328d1ce3516b62d5463891a31b1a37e42f18ff922e21a945488d4e9ff3383c7f1815f22762b742969054a347383c7f1815f1cfe44ec56e852d20a930167458d9116be39fc5358b5d1aa6299a548cfe302be2b4c82e4f739c1e298c7b98e8b1fc6057c6c88add1add298e5318b5f16ba41468398a669be337e43528d4f0bc53dce5af8e7f14d62d746a98a66a1733a2c7078a6316be2d745338c2520e639fc6c88add1a4541c65ed8bd712ba28b48a24d2398e63f8c0af8d6e973b1d945ce4beb9fc60e4c5ed8bd717d5383e5af8e0f1b1a39fc5358b5d1aa6299a5f5cd131ca631ec5f551a999ae46a26e5c5f306ca372a707ce711c1e2f746f4916d17b62f5c6fc85e31a4636f48388e9b161a42e44fc8d4f1ee645d42d88df0a17339c45ee916d1a4636f46fc85e320e237a45ed8bd722de42e27b9ce7117ba45b43628dbca17339c45ee916d1b7a3a6c5868ad91fc6228c50b8ecca0e339c45ee916d1a4636f47f188a320e242e47388d891bf2178c7b98d4f163617cc5788d81178e41445a18bdd22da348c6de8ba5173e2d7c5ae87850b4a3f4c14a50b9a17239c45ee8de917b62f5c8b750b9942e35726a0c61b21870c547294cfd91462c2c8634f73963636242f98af11b022f1c8288b5f16ba194c7b98fd3052941c67388b1b1b1217cc5788d81178e41445ee916d1a4636f46fc85e31bd22f6c5eb8d050d8a27e48ba8d4f199e194c83850519ce22f748b68d231b7a37e42f18da11bd23f8c4518bdb17ae1b9c2718bff1a9e45bc4fc90849a4739c45ae8b5f1fd6032469186b717863dcc6768b43174a2e7c2d28a67184a3e342d38f49172637e42f18da11c1e33fc5ee8de91fc60e4c15e8bdb17ae41447388e35178637e42f18da11b360f9c67f8bdd1bd22d6c5aa8d0d1d4e3aa475a8d0f1caa43d48678cfd1b6e01e422f8bb0a0a345d482890c31b6e31fc6a08c571a25430e6768e0f17ba362458d916d0be601e40b38d812186353a67ece351fc6260c5ed8bd716b62d5426791892266345c6a68d1b21ba403a691ce711c6a2d745af8a67184a3e343c18df90bc636846cd8e0f19fe2f746f48fe313062f6c5eb8b5b16aa3a6c6918cfd17fe42e42c18a9122ea16c435286d71b6e45c460584cf180a22ec0fb50b99ce238d46fc85e31a9e36845af8b5d1f1a1e0c6918cfd17fe3a6c5338c250b4e1c4c7058b931b360f9c7078bdd1bd23f8c5ed8bd716b62d5485c842b1b3633fc7f1898317b62f5c82891631a2e346c3f091a31cde38d42158cff1fc6260c3e58b5b16aa05443f0857d1cc227546028ff8a347468c2be50b9a2ea3a9c85c814d22e2301470e90f5166a32f48494a919c6a160c67f8fe313062f6c5eb8b5b16aa41448b18d171a361f8451c857d180a133c8b889051b6d468e2678db699fb02bc7214d239ce239bc71a8df90bc63a6c5ae8b5f14ce30946d08d9b1c1e33fc5ee8de91fc6260c3e58bdb17ae2d6c5aa8cf708d6172c6a78bff1a4639c471a8df90bc636842e58bff08d6353c67b8e9b16ba2d7c5338c251f1a153c7058d9b07ce383c67f8bdd1bd23f8c4c1864b17b62f5c5ad8b551d4e) (ReplayFast.packedGroup 6 0x3fac7c68ba517563494064872511b238847888dbd1b66388c6828cd91c72460c81d815510763f8480280ab164a44742888c0116a62d447c687251b122f7c6928e211cca0f9c6cd8da10bc63c446de8db315aa37e46c68aa7174a23647118cd9230640ec1968e5f10ce38ba592d073164a2c6c73283e71b36380c6008dbd0d6e2d147a28daf128a3c6c63f8c7d16ce46bc7524b25a0fa0b6433686ff14723c6c59290d49e2327e46008d891b823c4419690090a1e2e8a788d11d1cca0f9c6cd8da10bc637e46c68aa7174a236456a8ce120812e8e50b8d5c9c5f447473283e71b3636842f18df91b1a2a9c5d2813309163b0a711d11d1cca0f9c6cd8c011756380c5a28bdf1a4a38845a98b511f1a1c946d085e31bf236345538ba51fd6299c6628ad51af23d046c485111b66388c67b86b720e61f9489e8e2f22a1388e5c38bc311fe300475a86f3155632647a84d7d963644746008e6507ce366c6d085e31bf214446c48e3922aa396c8b68c6f2306352c6f18daf15e236046b891131ac200cc1e0844b21ee055441d8fb5200a3a246288e1d1dfa0f343628d991b7a424c75d911d1cca0f9c6cd8e030ca6057467f8b81178e3d146d085e31bf236346be82a91d6a169c47f90151b86335c59a8e229afb44746008e6507ce366c6d085e31bf2363467f8d891c2e334c6be8a01012e432a75dcb5316a23f4a849d11d16b22d5c7e94b359d4a280416f90ca9c3b44742888c011b1238e473283e71b3636842f18df922aa460c6378e5b1a2645b427291131fc243dc6b04a91980236242888cd906ca38e472d90749e131dbc7844ff99a1230046c480991ad5431640a901b1ee9445e58d8ba9222d3996600907d201545b66d18e211a4a45b45ef90e49c2735e47cd8f991c2639948624df19836468e7cd8bde9d4f2a5454d8ba49aff2c5c5788d7ea28b44746d04d1da2ee44ea58bc709162e2c6468e8bd517b24512602cdbd17f634745af50cf96ae2d446c7cd8f22ed319688e8de322fa33d2555caab1635390e58f8f719802385c6c4516d9b4645b47108b5916ae34947204f7da23a1c941c88f911c3e2cf46088f8c974b41fc5ef8c171b723f365ac8b571c81438e83f8e6517be438a88bcbfb222d45560af907d22aa3f3448b5155a2aa39cc41d811b15aa3384820515582be41f4739883b122e38448aa8b2301aa2e946709164a2ab33840af8e73107641f448b9155174a3f348b2515595aa057c600907d122e38446c48e73200e33848a4915518b2315c7be8acb1ee1336658d8c011b5e147c5788d80a323464471050b9970e3ce25cfcc59164240ea5d2d11d02be300483e900b07ce366c6d085e31bf23634691891714d63f02838ce6517be43326e5ccc319822d567cc8da31c4129ae54d8a6a9a474474600907d20160f9c6cd909f1a2939965ac8b571cc929ae83f8a6a9b132c6c73f8ba9155736bc88b4e8d97a62f546f78e7e96b72c5c8b18c012015448e58b8b1922893f8e5e0818717223aa2806d11d168e3e3282fcaeb15d215f284ecbf9213a402a621c7b11886381a698cb1b175a2e9c6c08d7f1a3a36ba864ca99153e43226f6cb83175a117c7cb8bc1030e3ce2715ce2b1ac13fb654f8fec9c5b33ac6848e2ca037219c446901a9d0f2b646848e86a1d32e1c1a990e896d709c46608b6a973b2a045ce4ecb95aa3b2a8d0ca89187646826a3ccbf1716351a700cded1c012a8e5518d30989b313482f506b969641aa879cb4b21e540ae59f902a99e72cfc6794cf995da33e25fdcbfb0be536be6d785f29b3f40346cf4dd3934639a26d9cdf91b6537fe56a8dfe99cb33946e94d5b9a1a356a6b4c51f1ad1449e5c8912695832b84560514785b2451a8d4cc992351425666790949a572e2c69550a58d024292798cad91e61420e1e69082a1832b648604e5195ae39425cecc43173935063628d40a2e32b948b8505d95a64172890ca83224134e656c8d389abf2e346af50bf962642fa613c52d184d35ce4678d72a14f0ecc8534fcf881a3f3a880cb81220141e66388d6ea16f2c2c85b50f795aa43da8ccc455233134665c48d18a34b29fc8d2514195124502606c76f1819384e7099078a1b32b6c86c509799d6425a844cb892111384e7098a6aa04f34548134bdf9a2a2f7a5f5cbef1c91304e3528d98a2ef45dc6924c1196922d2c60850fd96be17cc87e8c129c6f45b48728df91b4545b65498df91b463892863cb0b218d3ac66848eb096372c6c88ecce122392f5e2bb8d9097b731bc0d18daa9c273e6c54a8a9b1c262d3c8075113970232cc8894bdd9ace376c5e18b811e7223248174d5385d615f25aecc6f207536465008ca89cdf133c2be50ff98fa3602864d00f1a9945ee70d87f10ede45ea559cab515663d8a8a9cad30a5a4152805d153201534b68a98d2c9c6b38d48644dcda2a6373487f90ee9aff454c6bf4dbd9b7a39c283ed07d1ce13e767378f9c9e97454c7a54fc7a2a63f1a807ce35201d3a2e7458d909e9b454c7a64f59a2a63d627aed1531eb93d6e8a98f5a9f2f454c7cb4e999cde3a627c7d1531f1d2d7e8a98dcc9c2739bc7094e7f9bd239c26b5ce71180235ac70b4e0f9ce237a472a8dbd19ba2fe28a9d1531c1d39765298e5c9c1f383c2f18df91b1a39fc5af8a6b16ba354c5334a638ca64052707ce0f17ba298a888ccd72221)) (q (ReplayFast.packedGroup 6 0x40140484c859cca0f9c6008d890a2231f46428e39029a3a92788d11d1cca0f9c6cd8da10bc637e4788916d1c462f7c8ae8b4f1c82380c83e869f01a246c2788d11d1cca0f9c6cd8e2317be45745c18b5316a2382c34b83911e9239047018b45198a3c4464b8c010c2e34cc5bf4f119a321a7c84480d1191134ce5e38aaa9c47447473283e71b3636842f18df91c4645b469987251e222d4c5a88f8c9e23447473283e71b3639046d085e31bf2388c8b68d331bb6049c392910f1e22366467591930d9628047905193a23a39941f38d9b1b42178c6fc8e2322da34cc6ed81270e4a443c6758eef223a39941f38d9b1c82380c6d085e31bf2388c8b68d3323261c946108d831a7a00446ed812710c20e4470f910f17023c446cc8ceb1e8a138c5a18eb3167615b42498fc71e5244745a48b471cca0f9c6cd8da10bc630046c48511197e30447878d6119fe1a94508890518c643dc71c8dd51d4a20ec63f87a7200a3b92616cbc719ae40425b6d11d221e29545c28b6ca2b7447473283e71b3636842f18df91b1a35e48658f9b1f99388e8aa8d6c9a6744747208e6507ce366c7888d991c0636842f18df91b1a35e47a08db3222634cc5a98b51154e2d3c5ef8e2314ce3e347a48ba51a86055441d8a551b063ed47fd8c351ac241cc8ad8c2d140239d47cd4e23a23a30046c48e231b7a37045ef8d251c42360c73283e71b3636842f18df91b1a2a9c5d288d916a62d447c6872515aa43dc81d8d6118d6444c8b64d33a23a39941f38d9b1c82380c8c98f111b3236cc8898da10bc637e46c68d3316b22d5c5548fcd221e3d245d28d2514aa388461a8d831cae358463183c121ee0cb426f911d1636397c540915b1c8239941f38d9b1e22366456a8c771c0630046d085e31bf236347538d791e8236bc6c48d230a223c9440a859b1c0231246208c391cee30c457c8b271b023f4c68b4d33a23a350c6c18d331c8239941f38d9b1e2236646d98b811c063d146008da10bc637e46c68d890a222aac5e38653202231846538ccf19ae38748188b351c7130b66d98b81180240c46538ffd15553f4e6698ffc9a6739941f38d9b1c82380c7888d991b6634cc61a8fd322b6447473283e71b3639047018f111b32300455586531b6634cc61a8fd32126444c5c08ad51e8a36842f18c2d15022a4c7128fc91b0635846be8c63186633046678fd9065a40c47fe8e5f140203746518f251f32208461d91251dda37ec6778dd4985b447473283e71b3639047018f111b3236cc6998c351fa630048499113170236842f18df91b1a3a9c6bc8ba5185a447456a88d9180236246e09041065a397c0aa8fb3142e39941f38d9b1b42178c6fc8d8d1af23d046918133175e39ec7008ac5078a07b2616cdbd1c4643346c18c2d1ac235f40aa883b19823ed47fd90311cea28046f84ebba23a3aea6a1ce21219a34945ef515ba23a39941f38d9b1b42178c6fc8d8d091610345d24c359702138c3658b431d6615b46b24fd3a23a424c73283e71b3636842f18df91b1a44ec68e90cf16a63f4a6d9cc011c1b00945554f11a23a2b5473283e71b3636842f18df91b1a3c447068e571b662e942458c2d065a397c4339150a1cf0d945554c2d8916464c8b24db39e22383472b840d1b6610345408c011b1230b48a48a1f0dbe2b5463b907d2086410461a90e69b670cb472f8c2ca32730048a48d889caf447473283e71b3636842f18df91b1a35e47a0913b1a3a433c8a3cb5920e6299a706cc011c1a36f488e89f9180236246e08ad51cca0f9c6cd8da10bc637e46c6907d0a1e2e8c333899f0be240247f082eb228e3f445d2825f01aa395a8a3d11d1fc230046c48dc115aa39941f38d9b1b42178c6fc8d8d20fa451c5d28c2304be316462b90411d06046c56591929fa30b648b24e0da23a39941f38d9b1c82380c5a18f1119e233ac6d085e3180236242888bc30d6e383418b85a71ae234cc7e890931f1234ec7c58c211b66456c6a18cf311fa1694278904aa2b73a3488e8e6507ce366c70186b717862d0c6758f45180236842f18df91b1a36248a48b751b563f840558d431bf637ac67987e122b616926a1c0af1e5204ec6a14e0da23a39941f38d9b1c82380c35b8bc316862e147888cf115aa3d146008da10bc637e46c68d892292383488e8c011b12452473283e71b3636842f18df91b1a35e42888d2521a245dc710825f221e1c946d9821b20863e6c41d89a31876436a706cfcd16ea38347468e2f023634045f28661208243a47528fe11bd615bc05586fe9c5f44746008e6507ce366c6d085e31bf236345ba90cd1b12452456a85111d1a046c820883b1fc240140558e2f18de36cc71c8c0d0e4938be88e8c011d1a39941f38d9b1c062f0c6788f451b42178c6fc8d8d1b1214447178b1b178630046d78d890a223e2469d8c0d0e5a169471c8cf30cda43ac6828bb721fe3c6a717c54f1c5e33fc4d1866d0ade432c71c8ea519b233443b791689c5f3d1473283e71c5e43ac6fd8deb172d38366008d892292144470b82a91d6a336471c8c6f20863834802883a9c1b30046c485111c2e345c1548eb51a0a336471c866d1c1938be6008d890a22341466c8e39164b0c547294e41a23a34846aa8e8f1c813c4688e8ad5180239941f38d9b1b42178c6fc8d8d1af23d046c4851116a62d445538bdf14ce) (ReplayFast.packedGroup 6 0x41225eecb1b180236bc6c485111b0216dc5ee8e6507ce366c6008d8919b21be46cb8dbc97bb38e44ae90c2a09314647664a61812e257463e8f1aa187025c86151b198e22b4c81f50b398e242cc81f50f39ce602447664d35961230046c485111a1e17ec7668e39012231f404b8d34984b447473283e71b3639047019047180236842f18df91e9645b472b8b4315a62f247468bd31f8e3c448ad8b83172a36346c48c9919a616dc75e8e73200e024430e814322ee356489b8c2514ce2cf48798f5104e2405c81a86531ad6365e6cc850f1b2d44de64c8c71172a366c7018f45168e2d2c6578f53202244443298ea51b3230fc3f791369ab332646ac4e57a23a3c448ad8e231cca0f9c6cd8e411c0636842f18df91b1a3a9c6bc8f411a4641f472b91b115522e9453090491c013d2e88e8e6507ce366c7208e0317923c44823915b17062e547118c011b42178c6fc8d8d20fa325c65c8f4b1556334c5ee8c011c823c44823915b1f8e2aac73283e71b363a346c4851106ca32146d98dbd1c72366418a861b082e394c48c90090a1e2e8a5eed02f222640c430b90f316722d0c5ee911d16ae443c7a489c91ffa3222879cf031ea2405c879807920423d4a7a5d11d1972325c73283e71b3639047018bc91e22411c8ad8b83172a388c6d085e31bf2363483e87251bb6443c00591771fb62d0c7c88b3d0a263d2c81a8b4716962f847a94b4f969e3b327e3ce6507ce366c7208e03180236247e3911d1a0a39046008e6507ce366c6d085e31bf236242888ddd22da32e47908dbd13f21b146cc8e391bd244143898a6315553f1e70b8fc719a62aaa7e3cc011556447473283e71b3639047018bc91a0a3c44823915b1c4630046d085e31bf236346c4907d0a223f1c8b691931b7a27e43628d991c723ff43298a6303c640443929093186a2f72790cbc31ff2389a6eecd0518023624288803f1b7a2f0c7fc8e27197a082c71c4bdda2ee3f6a8c9ccb917922f4c5c18ff91a66460481a4fc79cca0f9c6cd8c01007e16547e38dbca08f447458d8b831cca0f9c6cd8e411c0630046d085e31bf236bc6c48cbb208e34148c98d0519762e0c73283e71b36380c6008bdd1a0a2e0c73283e71b3630046c4851113f21b146cc8e39140232a43928a6315552f766de8bc31ff2460481a8bdd0015464e8b6803f1b7a2f0c7fc8e271c2e34cc81a87ed1e7223fc6ce91931bba341473283e71b3630046c485110d1a0c146cc8f211c7137766c085951f8d411e88e8f110532395c6008ce119762e0c5ca8e6507ce366c6d085e31bf2362428890471c7237746de86eb1b8244746008f110532395c6ee8dbd0dd614446c490471c7233842d48d431b0632ec66f8b831cca0f9c6cd8da10bc637e4746851907c22e8c3338e5f1bb6312c8b68c85222640bc6b08ce305de18bc7dc4e5fa23a3c4414c8e57180237746de86eb1d1a14645d1900905d6024473985111b12411c71c8ccd0bf639941f38d9b1c82380c5e48ce10b52350c6c18cbb17063d146d085e31bf2002c3919061206a3404330827116563a947158cff0ade45b477a88d11b31370670b8d170cde44141d9800b0e262e8c6ed8c4b22da325c6429113195241ac55588d3199e3e4a7e3cb771b313c863528ef4a3272c6c6008daf1b1214446698ccd1b020c1471c4d339802362470b800b1a66334c55551818fda0ebc8c08f389bd330046c4866f0bf6385a531cbc7199e298a625c5f11fbe02447398ad720aa1e3c7614c85980228cc5554ddd963614446008d89208e38e478882991cae2b5c6d78ce119762e0c73283e71b3639047018f4517863fe466c8e271c2e37bc6668d3300161bb43919061206a3bdc77a8d010cc209c43fa8cff0d4a3a946ea8dfd1b3203fc5d388671bba07dc6c08acb0cf6321444b8c4a9a673fe45e18b83172a30046b38f391d521bcc5558f03011e4062713cb83055244147138f38a08f30048238af31555411e88e8b1b1cca0f9c6cd8da10bc630042d48d431b06411c6b18cbb17062e547208e031b5e36246c08c99178e34cc58f8e4319a637a488e8b1b180236bc6c08d331c86334c2db895d1cca0f9c6cd8e411c062f1c6d085e30b52350c6c190471ac23c4414c8e571bf21bac6ae80911ce6401472d8d4122da19b413d8d991b66194c8af8d189bd335ac81a8d598e263564738cb4716963e4a699d11d163639941f38d9b1c82380c6008daf1b022f1c6d085e30b52350c6c190471ac6343478882991cae2b5c6708cbb1bf236346c485111d1a37bc68b8c7b145a38a46de86eb1a6639c45d48b0b142e37a48cd8d171aba228c2884d33a18e267c2f88fad1fbe03548a88ba49c5332645c18b951ff20aa481a800b0e2635646b38b4716963ce45da8f92a08f2c6c6008daf19be39941f38d9b1c82380c6c48511208e36f47148c0115e62aaa714cd811c52112c0198e6507ce366c72182ef12ba16dc5bb8fb91b320fd48414e299d1a38a463d8d169c5339941f38d9b1c82380c60090471b7a2f0c6348f110532395c6708cbb1e8a36242888e8d1bde345c7148a2d19ee05741a98d991bf619b44108f1b1d863f7c27250479a1a3c4414c8e57180236248cd86eb1746199c04890051c233ed4634907d0066112c77e8c5118f63a447084fb99f6a3ee475f8efb180e03fc32e8a79208d33ce6798b7c969f))) (q (q (ReplayFast.packedGroup 6 0x33347468c8519823ddc77a8d531e8a3192642ce6507ce366c6d085e31bf245b2737ce6f190a385477a8ef719fe1fd47ff8c651d4e3d146cc8e011baa1e1427a8e8715863b8a5face230dfe28e44ea865d17e93eee691907d020a3eea7ffcccd190a385477a8cff1d1a388c5868e6507ce366c7208d990f0a152474380911ffe3b7a70ace8d1c4639941f38d9b1c2a456c72085491b31456e3918e23161a3a3473283e71b362a1c72091031b32456c3c28c3d1ec138560038e23161a39941f38d9b1b42178c6fc8d8d18ca384c8848d990f0a3a1c0488ce11ff63ffc8b04e6f9cca0f9c6cd8da10bc637e48b64f619d0e3f747b04b1b9cca0f9c6cd8cbd19823c0460e4fbb811a3f027bbccc11cca0f9c6cd8723000e376c7028c211b063c045c48d19075e40d26a9ce23161a39941f38cff0b621b5c7528dd50a32184c79884cf01fe40246a950479802411a714ce8d1c462c347168fb71cca0f9c6cd8e29190a30747bb8f009c533edc7148e8d1c462c347168fbb18022c6c5e28aaa9637330c66686a51dea1c8c2a78e8d1c462c347168e6507ce366c8368b1b20322fdc4c78e6f0a9e3e2c34f8eae9cdf3c046c18c20963730045554fbb9f76388c5868e8d1cca0f9c6cd8d4b1e02378c7a28d990f0a3a1c80482eb163633fc02a814d1baa3a9428c80ff1cdd3eee6c18e211a4a41c27bbce6507ce366c6d085e31bf2368c727ccdf0b52393a58dccc3199a3bd40038e050e46376c73283e71b3636842f18b830b5240d434f83af205e38da716c11b1c5942ae88e90aa9fb744747ed509fa23a427a73ad11d1ce936c688e8db0975744745d5515da23a4572780d11d1e0144be88e912e9d1f4474747514da23a4532733d11d1ccd443e88e910ea21344748845103a23a440a7f5d11d1fd5382e88e8e0a9d37447474d4da1a23a36827abd11d1ead3e5688e8f949fef44747fb4bb1a23a2ec27a4d11d1e9136066c08b1a990f44746434d4fa23a353a7c6d11d1f19378e88e8de297fb44745fe4e29a23a3a341f08e23161a39941f38d9b1a1e37a476685f11fc236ac780915d1b0641c2789cc91222201e44768f129f6f388c5868e8d07c23edc3098d7a9a87360c7e68d429f6f0244739903ea347468c8ad51ab979241b28d8d06b1f25411e37c8aaa9f8f300443a8aaa9dcb232c7724f4b9a4a3e6418c913a95873f7402c4b9b931e40528c8d1911f312fde5e4865317ed3c460ae8bc305523ad2784cc011e123622711d11d1cca0f9c6cd8e231e222e6c88e8ac3180214446c48f4b1a2e3f1c788904722b639941f38d9b1b42178c6fc91b1158630046c48f4b1c2e141c2888d171f8e3c44823915b1cca0f9c6cd8e411c0632e464291ab1c7231d451680971e3640147db8dbd178638a455551b1a2da31c48d88e73200e3edc48c8dbd19b238e463d8f7697373c048ae8b0f9b063c867e690cc9587447460085111b123d2c68b8e171cca0f9c6cd8e411c063d146d085e31bf22b0c8b68cb91e4236f458583b323562c3c333899f1736447458d8511180236247a58d171b5e39941f38d9b1c82380c70b8da10bc637e4561916d19723c846de8d231f7638547de83b316163c44823915b1c463d146c6907d1f5a340406a8ba521a22aa48528fdb1bf62d0c37391351b0230045798aaa97372e6c7d64b0fa23a14446008d891e96345c73283e71b3639047018e171b42178c6fc8ac322da32e47908dbd07662c2c56c8fc7142e3b328d5cb1b17062e546008daf1b1214446308c7b190238e46c08de9178e35648825135978e01e466b91ab22693ede1d98b0b15b2024450b8ecc9587447458d8c011b5e14446c48f4b1a2e385c7e38f11208e456c73283e71b3639047018f451b42178c6fc8d8d1d4e2b0c5698c712362245c0ad8e73200e3edc48c8b0f190618747d38c71158631e461f883102163ba462e8cf920ce293c78e4b0f9d4a2c3c88e8e6507ce366c7208e03178e32646008da10bc63c44823915b1f8e46c480389190c3a245c72b8b430a2236247a58d1717062e5403c8cd7185a404c8498fd51a862cf46c18e0b226e32f46588e391ac228b47084b0f9b0232045878dbd1e4232f471c8f77945a025c78d4b0f99022c3c83780911f3e31e41d98ed71d9a3eb428782ff10623ddc538904c9e9744747e38f11208e456c73283e71b3639046d085e31bf23a347a5916d15a631c48d88e73200e024448c8bdd223a300473283e71b3636842f18df91e22411c8ad8fc71e9645b48d8900712323a346c48511197a38e404b895d16492f765ee911d1636300473283e71b3636842f18df91e22411c8ad8fc71e9645b48d88e730122245c5698e411c063a345e98daf20fa30946c08d6b1a6636f41f08b091b6a3b326b5cb1b223a30046d78c251b0239941f38d9b1c82380c8238da10bc637e47a5916d1cae2d0c5698bc917a63f1c788915b17063d146c68d890286350c6c18d6b223a31c45698e8d170639941f38d9b1b42178c1f08b091a6a40d46b1918d0a3243ca6b5cdbd1ad640d46708d63231a1adc7f18917200e3ed46008e8d17062e5473283e71b1214446558be119aa333481a8ea51c72144c8598ad907c2186c5848b4f1bcd42ce7ea8dbd062e3f8a7dac5a71f6a18748368e750cc22e947528c3b021642ca5eecc011b1214445ee8a611c7233646de83e11612) (ReplayFast.packedGroup 6 0x345c3098a171cb13ec66698d589fbb41f47ee851907663ec27eecad91c46184c7ee907d18021a847d88d2314d627547d783e1161a3cc432e9009136a3e0c17585111b12345c7ef8105147238b46918a6b20fa388c4ea8faf020a2b6430986a11f620f845868f310cce3ecc62a8c530d8239dc40a8ec69c5b2bf47164fdf95b2388c3098d2314d641f47ee89d51f5e2c343508fb11e6217c47ef83e10cce3ecc85a8a6b1a4641f489f8b7aa16b2aa48a48e6507ce366c6d085e31bf236346bc90b51a3a44ec7cd869f22b942d673283e71b36368485a8e6507ce366c6d085e31bf236346bc80d10532306a85acf011c76360c85a8e211e953ece7d989b514d639941f38d9b1b42178c6fc8d8d1af23d047118d23158a2a1c700830b03da29dc6708ec69fbb388c3098b0d20fa30047ee8fb11e62402417585f10a22362468b8fa31f423e7c56c8a6b1a462bc47de8faf151233848a08e830056315c62087e11c5a36fc4fc904f0a013ef67118613161a41f47ee8fb11e62402417586671f7a3ecc1f08fa31f422b6469189b50cba00ac7c18ab5160e2c1476d81ed1b7e371456282649fbb388c3098ad9161a285c76c900905d63f7455c8cff1c46184c5868ad91f5a285c76c900905d614446008d8918f638e46308b1d1c2e45247328ab919020d746328d431e8a349c6ea4c819c46184c5868ad91f5a320450b8ed920120bac04890030cce320c63d8fa11a463fb455c8fbd14d645e416a833b00563eec7934fed9b7e37147f64fdd95b2388c5868fad20fa184c50b8ed91fba316c5358d231f5e2a246708f6c9cdb14b47364ab98dfe2ae42be4fed9f463e7c1329087150e413a7b5cef517ce3c5a8a4cc011b12388c56a91491ed60cb47f68dad23063c2466c8c011b12452485f915514d639941f38d9b1b42178c6fc8d8d1c46348c83e85111fc202ac7d58fe1015620ec8018ffb1b5a460c7848cd91a1a30046c49149217e3e8c7d08ad522aa36bc7118d2320fa236416c8def05b223640558dad23063c2466c8c011b12452472190dd0cba2f0467f802b19ee16dc7c28d0b1c921c8c6b38b871d5137be6f78fb1162646647bf8c5918b631846408d81177e2fac24282d5157e36fc59b8d23217e3e846df8bbf230639941f38d9b1b42178c6fc8d8d1c4633dc21584bf12a23bac5c990df18ca304c7094b939e12336473283e71b3636842f18df91b1a35e42d3854f1d523cec5c98bef0f7a44ec72490451b3d2cde37f8cff166e33b47df8b790a9244547934b379b8a421a5f5cdad23063c2466c8c011b12452485f8fa11c46348c01583bd19ee10ac2c18cff1b7e437c2d3854f17d63cea7d5cfaf1512097c7d5914118b630ec6208f7f1c2631945bc8d171f623d145e08ccd1d4a053477a87231ace2e1c7548f3919ee18fc59b802a9fdb40246de8a1721a53dae6008d89229242fc5358d2320fa3f447b58faea1bf2efc6d691831e12336485f8fa322aa39941f38e23202a33b486f8769170e2a1c5bc8d68a1bf298c03c90de9b5b460c7848cd9180236248a490bf19d629ac7118d2320fa144468086a110b2275468b8fb11f5e2f046668dad181a046c32e8aa91fa20b647f684ad0b4e153c0aa8cff1dea39246618d0b1d7e341c79c8b931de1460e6008d89229242fc5358e231a4641f42888e3923063f845528faf11b242c43508fb10cba3352858cc011b1245242888e3914d6460c46c8fe1217e42c432e8cd58b6e0c547c250b198023624711907d1d1a42c47d84aa5980236248a48a6b23063f842888e39217e39941f38d9b1b42178c6fc8d8d1c4641f45538a8913aa097c8a08fab18b6311c61d8f7f1c26319468b8fb11e8a331c5e08aad154a3a946cc916d19aa24147e38a01192e2e3465f90310e4a376c8878f9310c22d2c6268f0f1f1e213c0b98b391ef92de66918a6b1cca0f9c6cd8da10bc637e46c68d791e8238046618cc11c26435c8b64a6b9cca0f9c6cd8da10bc637e46c68a9514d53cee79d8b791e792a968aa8e5aa30714446008d891c7231bc85f8ad51c46348c83e918317b6410c46c8fb11f5e2c4c63d8aaf1f59468e73283e71b3636842f18df91b1a35e48d150bf99c2300473283e71b3636842f18df91b1a42fc53584df15aa36247118d2320fa45247e8904320822a9462c811b1ef1460e6008d890a2238e48c18b5ca17f30046c4914909be338456a8c011b12388c2889043208242fc08d8e8d1a2d3dae711907d13aa097c7b54f6799824402730ccbd22092cae1b28b8d1d512ab63368aad1c8537ce56c8df2955b3a3473283e71b3636842f18df91b1a3a9c7118d2320fa33845569005100210ac5958e6113aa19747b34aad9d1a0f3418a895d1ca53f063f68f389a8739941f38d9b1e0245746a151919cca0f9c6cd8da10bc632ec658919098fb31f41d1906e9c5b388c5868c011d1a0f842888d891c5a38e430d8ecd0cce39941f38d9b1b42178c6fc8d8d1a4641f47e08e230c26300474685111b1238b471c861b161a0f847668091200a4024175899f151227545568ce11f553f065358fc1136a197418a8ebe955b3a145568b2d005538b67468e23161a38b473283e71b363edc6f48f0122ba360c8384fb79f6e3a347118b0d1c5a2c6c7148ccd1cca0f9c6cd8da10bc637e46c68d791e82348c7378fb71d1a388c5868e2d208e)) (q (ReplayFast.packedGroup 6 0x23458a4bf58bf62e0c81a4ed399623dca772cc7f1dc93ae66378ae12085437632e90dd10b228e28d0c637230b31ec8c24b33992e2e247a84d898e123622854d0a916652a4634f8d1c98cb2a0c4a88ed49e3301e478c4b1180f2405255bcab720854016661814d1de9409e700909f204d2ade55b903a9843398c5334e3189e23c525b7cb6f20692fce20491aa97df38846928f2197be3c827b9cb831ee5373e1388dcea3472e2481886cb1de52d9e5d98d589b772a0c13c8e3c9fc73f8c04782611b753f8e7a88f03202e19948304bc1a29227c474b503da292057c569903c9e87360c8a4815f1bf23d0a70bd14902be2b4c639903c964745244f88ad518da26747b48b23208539ce65b81251ded41e68a4815f15a641e2711d0950d4a05346654e7f862a0e4c35c803318d23a446288efc990f2d645ab8c86967b2cf459c8f90a13b3a3484e8e7e9f8f2e447e34aa19a1a2a6454f8aa1201e0b7c60d4e65a19a39940af8e5b0d7232c465c8da31d1638dc61790cb0bc600cc2258e411d3636e48998c1699b332e468c83af20693f1e43a8ea89e1331bc00f8d129d1b2ea46bf4aa1985630fc5504cfd9cca402c87e8cfd17f140267108d2520e141465ac8b5720a1300628785191ab945ce6bf8ba91cfe448c80590fd22e6386a6bfcd7f15553a5637c8d7f155530ce8a489f11865318e63181fb1d29350e2078ea8a29345246a18c01201236f47468f091b122e4465e8fc71d1a32f460090091b7a3364711800b0e2629446b38f8b1b3a39cc70b8bc1199a30347f185ef1556405c5b391a29c2f3a3465e8a511b3a002c6b38c01201236f45c88f0919b2362470b8bef1dee333c5554fc7a06a3f1c7308e169f8f30045558e8d199a30048048dbd178233647118fc70b4e359c7c58c0d202a2fcc5b3834523453f1e7468c01201236f45e08b911e1233643f68f38a34701d47574bef980240246de8e8d1e1233645f78aab200f2efc79c4e73980240246de8e8d1e12336477a8ccf15552fce7468cbd180240246de8b911e1233646c4800b0e4640d477a8e49199a2fcc70b4ff99bb6002c81a4c2d80f230b2720c8050a8a301a746c5111802362471c8e8d201236f48a48e6507ce366c6d085e31bf2350c7208ff91802362470b8cb91ce62efc1b28e269ce730045554e41a2da2aac1058c73180240246de8e410a2236247468d171cca0f9c6cd8e231cb639cc80388011232468c7e38d9919c21a84516842b1c61468e60090091b7a2efc8a48d431ff22e447208f450a2236247468d1718f6385c73283e71b3636842f182a91c4e3ce46538cbb1962169c8d18c21202a360c6b0844b1dce0b7c20b8ea5131e3662694ccb9220a34a48804aad99722efc7134e8d980240246de91491cca0f9c6cd8da10bc637e46638e8d17822ab48028d05041639046cc8b1119a6350c8b68b911ff232e46ac90350fda0ebc79c8d491a312c466008aaaa00b45246a18c011b5e388c8028b111b023a3455690091b7a39941f38d9b18ca3f1c6cc8de3152246840ad4c65980240246de8ff9172236bc7119005162236045e08c651e721bcc7fa8c011b5e40246de8ff917222f046328f390de618fc7548e231b8a40145888d8119a632647468aad198e39941f38d9b20520e6c02490631d5e3ae46cc8ed3028636c27faccd31932331c5b3906116ca3fd2814cfd508ce40a2632cc01201236f47fc8daf1c4640145888d8119a63a345568bc11cca0f9c6cd85a720da319475c80891b3236c46f185a91aa22fd43a48f8298cb30046d78e23200a2c446c08cd3201236f47fc8bc10b4e41b47c583171b8a3aec757500598023a345568e6507ce366c8028c651e8a36647ee8ea51d722aaa7eecfdd180236bc7118c7f20de30048048dbd1d1a2ab473283e71b3631f46328d991f8e348c5358da10bc637e46c68d791e8238048028ff91fba3e947d38bc11c46334c2db8315078a257446584cf1ca60fd448c8efb200e010472d8cf922da3aac65c8ced228541be6c08a5320dd31f66008daf1c463f7463e8d81200a3e9c7468aad1cca0f9c6cd8d931f7632ec5fa8de31e8a3a9475c8d989f773f747d38e23180236bc6c98c7d1b02334c8048dbd200a3fe45e08e8d1cca0f9c8d08fbb2286263c7528f451bc6352c83e8d4b1aa2360c7274fbb9d1a40147ee8aad1cca0f9c6cd8d991bc6352c7dd4eb999a6326460090091b7a3fe45c88bc1198e3f1c5bb898f2032405480b8eb920c2169c0448ea91e7211ac379901f1ea12fd66a58d5120fb360c83e51439722406480a800b0b4e450a8d0cc01201236f45568e6507ce366c7e38d991bc6352c7ddcd831c4241f47278f98a00b45246a1507d92ba29ac7118d2320fa3e0c04b83f5200a3eec40091a117ea3ebc42c90dc9fbb3a348a48e6507ce366c6d0815b0e923e0c7ee91911e0238ec6a88cb5197e35dc8c68c1c9fbb3a343a48f8302b62ab472d8fdca32339941f38d9b1b42178c6fc9191197232ec8c68b549fbb30048048dbd1cca0f9c6cd8e411b323f747fc8fde9fbb3f747e091a29fbf45246a14fc1980240246de8fc7178239941f38d9b1b42178c6fc8fc11b46393a7e0cb911b22376c6b8800b062e3f0481a4f8392ba430a7eed1491a8540268048e8d0a32402474683e11fba267c56c90d31c4540267ee899f15b2388c6008d890a22) (q (ReplayFast.packedGroup 6 0x2f545ec8f7102be2f345e590551c2e34148ba86a51e2d30765ea8bd91ee2057c60e8cb51bbe3a341f38d9b1a96378c6cc8da10bc637e46c68bd517b22f345e586a51d3a32d45e88bcd000e3f2c74982711d1a0f9c6cd8ce915a62f545ec8f7113e23c046358ce120713a7674e8f170146341488b8e4f1e02459c14c85a91521307672d91749c9f2b4c5ea8bd91ee2057c6358e6c9bbf377c7278c1d1bbe45b45ea8bd91ee2057c6358c269c9f377c74683e71b3636842f18df91c9e43b46d14ddf9bbe3ebc74683e71b3636842f18df91b1a2f545ec8f7111462f445e58c97197e2e04718901f172a16a45d58e03183e40cc7c98b471f1a2cf414c8ad11786347488b8ad713f20d5c76b50339d1a0f9c6cd8da10bc638c480f8c19206616a464b8cbf172a307c8668d831ac229ec7f88bab1e8a3a941d78b811bbe2f545ec8f7107261c94389916f195240d488b8d051caa15bc63f8dd4983f323c8818c1e94f7215474683e71c62407c2d48d9b1b42178c6fc8d8d1a3a2b5c74683e71fe22eac7a28ea51b3636842f18df91b1a2f545ec8f710e9633845ce886714f540ce718901f1fe23a341f38d9b1b42178c6fc8d8d17aa2f647b8874b206621542d48bab19c21a7c7a28d1d1d4a2e744338ad714f540ce718901f172a3ebc5c08cbf192e3a341f38d9b17a22f2c81985a90e4a34f47c98b47191e3d346d88b3d1c062f0c8b7911694f745445d24dd598d23c6a874c8a30e960d5c5984c19972a2e0465f8c9717a22f345e5827b04e23a4c145843f1bb63e4c4698c189c632f545ec8f7113e2377c87b8ad5170232fc4518fd11c6209ec8748dd510ce13fc1458a7b2082376c67d81f3034234146ae9116a1d32f545ec8f7113e2377c7e88ad5197e3a341f38d9b1b42178c6fc8d8d04f643a46ea4e319d1a0f9c6cd8da10bc635846c18e30a1d30a2c21f8ddb1c96443c8818d1c9bab3a341f38d9b1b42178c6fc8d8d17aa2f647b889f117a22f347498ba519d2097c8204e319c423494838516f97aa2f644fc8da69bbf2f645ea8ddf22de445a75bcbd917aa21bc75b4ddf9a1e2f545ec8ddf1c62375466190e91f4a453c60e4dd597b22f547d39174a1d3330c74683e71e8a3ebc6cd8e0319e22f545ec8f7101d62f345e5800b14a2359c6ce90e91d3a3bdc6fd8cff00aa34146ea8deb049a3b8a7d2ce8d07ce366c7b98fa51c9d307674683e71b363c048768c1c9c633ebc74683e71b36377c7018bc31a1e2f545ec8cbf1c622e1c5e68bcb03e63bdc3918ddb1ace3c52718cfa722e93c5667d88c91e71377e6f18b0ea1db2f545ec8f7102be41727f8cbd917aa3fc48ba83cd1f4e2f545ec8ff122ea19b48764bfd97b22f5430d86f714d543b65ea8bd91fe245d46488faf1d1a0f9c6cd8f710726394c8768f1b17fa3d147018ddf1f5e3a341f38d9b17aa2f647f891751ee20e4c72990ed1e362ff47018da7222e2f0c78a8cf11ace38c45ea8bd91fe245d48768d5b1ee1377e47680cb179e062c6ea4e3199ee43ac6f54bcf97962f3c7188ddea1db2f645ea90ec9e2b2f545ec8ff122ea3dc41c98e8d1a0a3c545ea8bd91fe245d46488cf11d1a0f9c6cd8da11ee227c45e88bcb175a2ea447684b51fe6300c64b8cbf195e2c3c5ca8e3b229631bc56a8ce120853c5678a8cff03163e9c72980cb1baa3d145fe90ed1e353c566488faf19e23a341f38d9b17962f3c5d48ddf1e2a13c46648e03066e34846aa8e0aa1db31ec8768d1697fb378c6a58d8318de393c5fe4fa797b22f547d34e099d1a0f9c6cd8da10bc62f445e68d611ac638227f8cbcb198605345e68cf119223fc474e8bd517b23c5c68280a31b4e445a7f8cbcb179e2ea4391854f1fe234bc6ef8f1509e233227d7ccf11d1a0f9c5ec8bd51f5e463c8ba8b0f1bc6364c7a28d0516a9364e5ea8bd9231e45d46618faf085633c474683e71b3636842f18df91b1a3dc44518bd1179a2f2c6f18f451d4a32440a68d9317aa2f648c79175198633c47b888a3179a2f2c648814d1aee40b474e8d0f0146447a6c9cd77205a3a748b681f31a1e325c88b8b0d1b263b5c71d8ae5172a3d4c8818c8705323472587d17d1a962f7c587502d97aa2f2c5e787230a9e440c6978f8b1bbe3c541a2902ca2db3a341f38d9b1b42178c6fc916c96ab3a946488d7799862f345e58bcf1752053478b87230a9e3fc46978ddf1e2a0d14664518f97aa2f647b8839322c619b468b8d1b079a463a7d7c97b0ade2f545ec8f71085603ac7d78bd517b242ec7b84faf9f5e213476e519192ba346a7d7ce8d07ce366c813cda10bc637e46c68d791e823a9c813501f9d1a0f9c6cd8f0122ba360c838507da27641448678d1d20e62d4c5334fbb9d76424c68e8c371d71447e88f91169b272f545ec8f7111462c3457191951dae2ca475bc1f114d5452e5ea8bd922ea452c75b4cf99ac23c042068c329df72f545e28ff69f4f25745168a6a9f4b36842f18f4294d7346c68b4d2387ce366c7804c7d868a46aa837d14913e2386c5fc8bdb1a353f766d085e29f072f4c5ec8d1e9b132f0c35b8ea895432a846c45123a246362275bceb71b1129ee53d8d889b4f369c6c45167a2ce36228bad1751b11466e8cd8d88a29f453c6c4516fa2de362272ace551b1137de6fb8d889a2f345c6c4509ba136362271cce391b1130ae6158d88962b) (ReplayFast.packedGroup 6 0x36842f18df91b1a377c8658c3b152638946c18bd517b23dc411f808d02163c2c7764bcb973a3a341f38d9b1b42178c6fc8d8d1af23d040a1907c9ccf3c845ce8e67173a2f2c5e88b471e422a9c54a8b9d1d1a0f9c6cd8da10bc637e46c68d791e8232bc7908aa71bbe3a341f38d9b1b42178c6fc8d8d1f262f446238e8d07ce366c5b58cb91d1a0f9c6cd8bd917aa33fc4d18d9909c61b2c164809722ea234469f856d19c92dae5b58bd517b23dc411f8ce11dd93e4e0a190ca995f34747318b5914cd2f2e6c190a89ccf45340a18e669e173a341f38d9b16d7319c5b58f0b1b312f4665c8b95192e3c845538ddf1d1a0f9c6cd8da10bc637e46c68bd517b23dc411f8bd1179632bc7c984b5087e2f3c67f8e091d1e050c8658c3b18ce02347764e8f973a3a341f38d9b1b42178c6fc8d8d1af23d0483e4f219e423a3c74683e71b36360c780914f20193c867108d251e41453e5ea8bd91ee227c48a790e0a01b3a341f38d9b1bbe36842f18df91b1a35e46f84e8f9d1e40347208e8d07ce366c701900919b636842f18df917aa2f647b8815f17a22f348d390091b063c2c74683e71b36336c6d085e31bf236345ea8bd91ee21ae411f90e3020a39d28d3cda31e8631c48d3903d04e232c401f820b19c63a4c88b8ea11786057472a8e32a0132e546ef8e8d07ce366c6d085e31bf236345ea8bd91ee21ae40af8bd1179640245ce8ddf1d1a0f9c6cd8da10bc637e46c68d7921ae3a341f38d9b1b42178c6fc8d8d187a3a3c6cc90ed21ca2e9286bcf9b1836034489d50099c26409c8718b0f2012435c6f18d831b46366464b8cb921ca311c6278f551c3e38244029106a1cb3a341f38d9b1b42178c6fc8bd517b23dc411f90e51b06368c5b589a31c8943965ce8e2121ca3494068913a96d73a341f38d9b1b42178c5ea8bd918ea319c8ba8d6116d6445c4fc8da69d1f2e746f18e8f1a9644ec6c180d121c9390674683e71b3636842f18df91b1a438c7208ddf1d1a0f9c6cd8da10bc637e46c68bd517b23dc45d58e41173a377c74683e71b3636842f18df91b1a35e47b18bd517b23dc45548b9d1d1a0f9c6cd8d951b3236c474780d122753d8e7cd8c1b01a244ea5d5ce13204e2eac0df8d99078a21341858f629c833a341f38d9b1b42178c6fc8d8d21c6336c7208e8d07ce366c6d085e31bf241e48068d832102368a720cddf1d1a0f9c6cd8da10bc637e46c68bd517b23dc435c815f047e384c813900921ae360c6d18f0b148239d47208b051565336e5ce8ddf1d1a0f9c6cd8da10bc637e46c68d791f36306c068913aa01b2e7471090e51a4a034489d4c6588963902840cb9d1bbe3a341f38d9b1b42178c6fc8d8d1af22f545ec8f71047e3c2c8408f9b1836034489d5081987a04148954f0b99723a341f38d9b1b42178c6b08e0904f60a2c7bacddb1a312e7674683e71b3636842f18df91b1a377c5ce8e12a0372b9c56b874b1daa3c947b4881520363dd25ced00919c22b5c5ce8a7f1b06352c6f18f451d1a0f9c6cd8da10bc637e45ea8bd91ee227c43a58bd117963b547858f2519ee368c410895b192e2e046fd90811e022e5465c8c651c06219c3758d99222e2f0c2bb90eb062e169c6578b3d201931965ea8bd91ee22b5c3a58c64973b2e7474683e71b3636842f18df91b1a2f545ec8f710e96409c8718ad723392e765ce8cdb1bbe3a341f38d9b1b42178c6fc8d8d17aa2f647b889f10d72057c11f874b22462f445e58aa90ad240246c18d4b1bc63a5c5ea8bd91ee21d2c7514e97a04e435c74b8e7b1cea368c80f8a831ac2325c65c8b951c0609ec7e18fdb1eaa324c8bb4b9d973a3d146f1917d19e92e766ef8e8d07ce366c6d085e31bf236345ea8bd91ee208fc3a58ea5173a384c61f90271c9a2f545ec8f7102be39a462f8cb9197a45b48ba8add041640fa734cb9d1d1a0f9c7528ceb204e40246c18ddf1d1a0f9c6cd8da10bc637e46c68e13161e378c61f8cdb17aa2f647b8815f047e1d2c8918ad721ae166c8ce916d21c6325c5548569037e44ac7928e691ac22a0c3f78e031fb6366413d917722b23462726d01f15c231b42f68f2d037e29cc7268ba4a04f3a341f38d9b204d2e7674683e71d4a2f545ec8f711d1a0f9c6cd8a7f1b42178c6fc8d8d0e962e747288ba498c72b846315159998a2f645ea8b631a5931166228a7f22b1377e6ef8e211a4a41c26efcddf1d1a0f9c6cd8d831a96378c6cc8f451b42178c5ec8bd5179632d464b8cbf140230646b08eb71bca45d48a58f01172a16a45fe91170aee40c439291b1168e323c6488f8f1d4a2cf45e18e031f4e31a45ea8bd91ee20e4c8c48d171a36273c7724cb59d1a0f9c6cd8d831b42178c6fc8da31e862b4c6ef8e8d07ce366c6a58de31b322f545ec8f7102be32d460e8ce31f96415470b8e9d000e38147b98e55007e445a7e5cc1d1d1a0f9c6cd8f0117aa2f646718f7102be43625fecbd517b23dc45fe8fcb1616345c68d86c51cfd3f2e5fe8bd517b23dc445190c0a2972f545ec8f7113e2452c87b4eb79d1a0f9c6cd8bd517b23dc44f88b89171a3c0488b8eb721ed30666ef8e8d07ce366c6a58de31b3230645c08de498333a341f38d9b1b42178c6fc8d8d17aa2f647b889f122ea3e9c60c8f0115aa31bc55b8c09174937965008cbf179a2f2c35288d11e2e37948184e9d95a6))))) (q (q (q (ReplayFast.packedGroup 6 0x45266229148a1d343a48a44fbba2da3eea837cb9d20dd46567109194a0f341e486e4ab7a2da2ada772cd251dc93cfe5ea8f3e96bb45b45ae4dbb97aa36ea58acb15229146765ea919c980338846004e7f9cfe45226f9ce211be533f65ce8cfca1ef45b487b4e2b9ee238aa602cb9d180929de53b8c42973f45b45cf4ebd9ee23af2861cd252185454e7b8915297b745b45ed505fa0f2417a7e8d16d1fa145ee5ce917aa31346248a44e5d9cba4522869ce2121a5446688c9148a1c345b48704ef9961e3be26a0cd251a8139e66d28e78a25745242a28c67047e1ae48958c4f1df1383e5ce8e0ea1f3447487c50859c424212863ce21218d36166c29148a2af3dc48ab516197b243648b0517197aa45c28c5cb9d231546367b8918ca25f2e748974b3197aa38845984ecba2da3b2a82ecf7120b942365ec908ca27b45b489e4ea397aa3a8a762cbd51d893b065ea8ec0a34b46948a4512197aa44826ffcdff229134e67b88d38a20f2c3c8834e3d97aa38f284ccb9d2131461e8c39148984f3dc46134b6196c245225b8cda516e12b0656091489b2b36548a44f319c423cc266ecb9d19b935ce6b99148a2a32f548a8517fa2da45fa8b2d16d22c9429e85391489b0f2f546c35163a2c645228b5d16b22913f3e7e79148a26744cc8a44f47a0f23d1a547cbd9151d446e8b6911a9a3f2e7468f50839a4a420a7afcf5f229142ee85d9148a17b42f48a45069a0d2452285bd0b722913da67b491489e8b3a947a2508b94ee2ba45768cff029a422a6d5d16d1b55380e7018cf49d3f3a7c67a4f59973a3d627aecb9d1eb93d6e5ce8f5a9f2f2e747cb4f57973a3d5a7cacb9d1f293fde5ce8ff697632e745d84f819f02452272dcf711cb53a465878e909bf737ec7a24d999b3233d270dcb9d1c35430671090c09c8b2f647224f7b9ef645225fccb9d17f138fe5ec8e3e9ca32f547284d5797aa355a6b7cf711add344e6928d129d0b34947424c09a2da302272cce211cb13a1e7108e869cfb369473e4df59c4237d26b6cf711ad9301e5878c069e5b2f6479650579ee2415a829cf7120a5308e8b68c229a8b45b46a25043a2da410a820d16d20813c965ea8f24a07f3dc481f4f1d97b23c7278dcd251e3540ee8b6903aa10f36948434e89961e3a22729cd251ca53bf66928efc9ddb2f647764eeb97b23baa704d0790af93ba653b8ee89d5729dc7554ee79a4a3b9a771d0d91dc53b8686c8ee09dbb436476e4ed99c423b6276bce211dad2f3e83c802a9dab2f5476a4aaf9b4a104a767d0d91d9d35767108d5c9d9b38847664d7b9c4235ea764cbd51d913b0e5ea8ec29cdb3dc456c803f1cd92ac68b6914915622abc82090430256461a672d16d1bc643825b5cbc51afd3e4e83f8aa29df7388456c83e110de3b327d8c00b1df63ec2657d16d18de2b546709042a34345248d090e2962f2e745df8f94a18b2e741548f5c9e33160c5ff4c65961e00cc6324b4d969a3c62594ce211dae2ca46bd4e0794ee316462b8e0695cf1be453150759c7641d2542cd2518fe12541e68ee6a14342848a44f459e8a33d26f1cb9d21321fdc6de517d807e36f2712cb9d1c4a36ba857d16d215d406e4fc8da6a30b2e748a48d0f1b7a383c8c28d1ea07345b481c904118de0d7c2b9909a9893198c8a48c3d14fe312480d4cf599ea378c8be4c4197aa45246208a851ebe312457387651ed22b5c76a90c51e493b6e5788d80963f2e745fc8dae9da343642a48ed0a0ff2a6454f907e963321d458c8b1f22e62f145f0900b1db62e748bd909d1c362c5c6878bbf062e2d6c87e8f8317c2346c808831515fe353c813806921d53b6e80886531d352bfe692866d079a394a813d1491a4a16dc18a8da117fe160c3f08f8112b6409c57f85dd1ca6353c465898f1b6d3c266928c7b1e113ae68b684ff1d713c6666b8f18971f45245c78e02a04f409c5ff890b1db52f4688c91489e1738845ce89f918020ecc5558e2597ea386a723ce211c8d45365df914918822a145198ccf1e72169c80a8ced1ebd2fd67c18d1a9ccf2e740058e67032a2fd47ac50fb96be37e46c690fa97972d4c5a88f8ca1532034749514f968e40945a98f8c9aa3333477b4d2587264522710c8a3229141e64c1914894ef0af48a450278f9645226d2c46f229143660759148a2db27c48a44b0f8d7245227b8c15f22912f6611f914897ab1d2c8a44f0f968e2d247874e8d998a2d8c6ef4e678cde44126efcddb00161c946668bf504e246c2790cb8b1982234469f903116763e343924b9d973a3c846ef8c3b1cce3a341f38d9b1b422f545ec8f7102be08fc587916d1c7631c44ce90d91b4a3cb453b90269b4b3c846ef8a851b492e767338f21154e2e7474683e71b3636842f18df920f2368c71b8e211a4a050c89d5079a0f2377e74683e71b3636846ef8d5117aa2f647b8815f1cce178c6fc8f991c42368c6c68f2114d638ec5ce8d791f3644ec5538143219529ae6358adb1add399e74683e71b3636847338a6b229e38ec5874da598762f545ec8f7113e23692535cddf1d1a0f9c6cd8da10bc637e46c68e129b4b26746368ad5164636945354e679e422a9c5ce8ddf1d1a0f9c6cd8da10bc637e46c68d7917aa2f647b88e672152360c6a58de31c062c547cd90cb028644ea733ce8d07ce399c7908bcb229a3d147528aa71b36) (ReplayFast.packedGroup 6 0x3c6c6b08d8d062a31ec2f18a6f1c4a36847f490e116be36dc78990aca1af360c613909d0cda344484783cd21ca35fc73a8365177e2e046788d4b21ae309c5e98f711d9641bc617900b1b1a3e4a7b8cd831afe334c6888c27213a423c8728e7506ca2efc6788d4b1e0229bc7b88d61202e112c8328a850cc236da86bd17305523ce42d38fe914de3dc46b09015089631847734fe59d36178c71d8df91ac2363487b8b9d1f26402a7f4cecb1e1230bc87e8d8d1f252a8e2258a84a11f360c6378c6914de3582613cc271ce93e7663f84951a2539d66888e751f3a43d48478d8d154543965f78d1120ba368c87a8f9d17de41746d18d1121ea2b54613909d18de125c6709042984f360c5f78d7f177e34446a5900d1fa2309c6bf8ccf1fa240345df8d311a222e1c6788cc121ca3fa480690f51bf23b2c2f18c2f1d36444c6a48fe29fd336347f48fe51afe43946cd8fd1201a2efc6888b871fd2435c6c18cc11afe333c7e8900d177e2e1c889902f19c6232479c914d0b4e23fc5d28c0d1b3a2a7c8b98ef714de23846858d61181620140ed8c069fcb3aac817856d11923ce418b85a711fe08648849015181a3f946ce8d37109a33b48b98ef51dee2fc44708cff20b23b7467b84a91e5e2ffa613cc2717de333c67885a711fe40547f38d9d19da41746d190f51bf22b5476585e3185e368474d8cb71ce601e477a8ef71f2e36dc67f87f5163a35d47958d012116381c5ac8b5e984f3f8c74d85e31c7637e46d18c6b184d2d668578b5782363892755cb8721af1c946b88d3d181a0c5c86b4fe9a1ca28cc6678ba7170233047f48d831a02333c7488cf11a961c946ed87231d563a6c71d8f9d1fa22efc77a8e6b00ea40527f4d113205e3e4c4648e751fa22efc79c83170b4e23fc75d8f8b202a3fa46ce8ef51dee01d43fa904b17a637f2755cd71062e1c946678bc71fc6405473a8ced00f22bb46db856f1d5543966c18a331d2236847808e030bc63b2c6b091131ae20c5c7f18f9d980a378c4fc8a170a1e35725dac44b1ca52d9e5da8b669c6b36842f18df91b1a35e26efca991bbe38d41f3900b16be097c84c8ad51b9138d67a08d791b1a37e42f18d9b1b413726821904118b2315c08d8e2501aa3da45658f7a9bbf3d046ef8dc9154e38d47a08d791b1a37e42f18e9b162a16a47ce4ddfa1ea36346bc4dc99e82372487a8df90bc6377c6fc85e315e636846cd8d7f07cd377e6ef8aa71c6a3d046988d7f1af22f1c6888d4f0ca643945ab8b591532396c7458cb9004a2ce46028d7321fa334c5d88f48a1cb427465e8ccf1d2a40647334ddf87ce366c6d04dc99b1a35e259ccbc72016462c5bb8e2722e53f767ee8d8c97632c8c7fe8bb09733363c89d4b3b96762ce45cc4f0f9e1e3d22783ca011b2237247834d2d972a377c6964d839b062fba7eecfdd1bf141e60829078969b293c78e50d995ca1bac86c4aaf99ee34042f78aae979b14645e64f318c262b6450b8e59161a184c7984f139922334c33091111e260b14476818b169943b67578c0c9cb33964712507996b6025c712895d20f1465656c8a172329435e8628f3899972b5c7624c7d803e389273acb5f1cea30125bfcc99178e2dfa7c3cdbd17f2458c68f507598e631bc83a4e919afe2bcc6884e559ece34a43928ded9ae20c5c6f64d59803a3ce25c8d1731f62460481a4d119a2235fc5df8d31222e32e486e8d2517222e548c08e27206a3ec48b951179a2234945f791171d16368c83d8b5f15e235fc6988cb1185e35646888d2515e235fc6988cb117de445c6d18df90bc632f472a4d59a13a19b41e68b2099632efc5c88b9519623dcc3898d591f623e5c5da8e26964331a422580331ca63b9c5908c511d22389272acd111afe2efc64c8d311a4a33c45ca900d199e395471391731c663e1c8d8901520da31f44918cca9cab35fc667900d177e32646928b91172a3a6c7138fe322e6169c6b38bf3167a46c47338b4721e138ce434854f1dea3bdc3fa8dfc98fb31f480a4d7b84e218fc8934d43977e0c5c6a19010a22f16548a94c21a18e43f271ece3d16b22d5c6104d119a22445c6024e3d9a3a2d4c5a88c209e8f2bcc6bf4cfd99b63ec467e5053a0f6414c74550978b363b0a688cc050a1e3444287909719c245c2688cd11212f338484b89a31e8d344656c850f13f2344471e8acb142e35ea750d103190e432288bcb5f1ceb27e428791a7161638942db8c00a34f2b647988ed7179b0ecc7124da58a1e466c76b51398cde17ec8914e87961a2b647438ed71c4a369489c4cdb999e3562804c95d1ca5391661e8c75082e39128a1cbbf228541a656590689c83178c6fc8d8ca01b147c6bf4fe39fa2147c5e18b871e72147c6678c9917862e1c37982a922e6331c3b78fe31d513f463b787f122e52a7e54f900b21323f42711c0070412333c28f8bbf1c464042747c14d212a35fa752ca172329436653f89351da9447650b86c51ab92c3e3798eb49737335c5cd4c43879a19b457f8b051dc52f5643a8d7e9a4b462c0c380992246402a86ec3651afd38860c380991f2d361e3f28d86964700946bf4a899782438c5448c3b16452e7684e906f003e3e0a622c287205d318e0f8886f1c493dc671d8a6f1e023a6c6a78d6100f2112c5428db6971f43d487b8c2e99eb2e3c67a4a6b9ee229aa8b6d16d18c5)) (q (ReplayFast.packedGroup 6 0x2bb46db8e5b218235fc5688cd7131e457c7458f92976b30bc5da918d19fe1bd46058f931d162c8c6928e9b059244747e88c051a1e4302744cd8d1f253bf62258efd18a23a2288ecfd1180a1b146878ad11afe421488e8b9b17fe33dc1928efe9a4b2c343098ed6a2bf32cc0128b8104f6457c7a74ee98dd64472576cae915da31fc4658ee918ae3c6a7e8cfd1213a34948bd90f518de343c56a8ce1208545ee8bd8d8d1f2545ee6c18d251a1e414c6a5900b22f62d6c7728e3b1a9e2f946c190531a4a352c687900b22f62d6c5c38d371dca38ec6a78e9b17862f5478885a7173635fa5f2d17317c22f946bf8875178a3a6c3298bf702ba3ff42d390eb0f4a0df46794ee5a13a31bc56a8ce1208534de5f78d0f1a4a402c8bd8b5b1a6e2f0c5c3909d1c36414c83a8da11a9e36dc5ea815d1dca42744658c7f18de344a772d0f51dca31cc8478da322261c946b8831721f235fc58c8d1a9dcb232c63f8d12a0eb360c6a58e3b18de2b5467090429a6f360c84e8d4b1c063a6c6db8e3b18fe232c6378d1296b7360c805917b213a2d7c6928d0f20a6352c5ad90fd1c4a2dac5f08d3720ea2f6c87a8f011c7636346a78ee520a6353c86e8c97170e42745ad90fd16d6331c5af90791f32364465f8c910e4a376c7a98b3d16963e32772cdb7099e232c7728e0918ea1f847cc8eb117fd41e683c8b1517493b9626788cb1dca2cb47045075a01645ec84e8b5b16be38946929074a2ff1d943f28ba4a0eb2fbc5ed8e5b21ea368a7e2cb1521c534de5b5917b213a34946878cf70b0634dc84e8b5b1f0637147e24d379a6e43ac6c18bef20a6352c68290dd17aa353c2f18e3b20ea37e48bf8da30a4a2b6c7298b2f215d34de6c1909d17fe32bc7804fc59b0608647e28d370b4e3e2418b895119ee414c6a5902b17b643d47808e3b1b1a3c646a7863f1e6a164c8498ebb1d5a375c68e4f35843234dc18b8f351e6602bc5b98ebb1a392c4666b8b10a0a7414c63e8b5f1c4a42e48048d11222e43d456a811b19c2410263ed05318fa40246fc85e31b4242e487291891b6e334458e9173221630148068aff1a22445c6e688ff1b3a39cc5c750b9a0a6402c8048d11222e426487a4dcd98fa442c602900d15fe43946e682a9217131f65af90091a22445c87a909d18fa439484e90091a22445c87a8c6f1b56396c56a8e8b156e46826d5cb5f213a4024688911721ea31bc6d58e2498fb068c63e4aff96be402c8858c0521ca343c8bd909d16b6389418a8afea0a74024688911721ea41ec5358e8aa2172fbc8048d11222e43d487289f9161a1e148858b291dae07c47128b5f20a641ec6358e8a9a2335fc5798d111d22427480490e521ea0f3433684971dc22c147294e91a012439474890f5150e2e345198cc119e243947e88d4319f62efc6678ba7201237e42f18da11b36444c791901519da232479c88ff1b3a3bdc77a87f519fe302c0b5842b1db92a1e60289f9161a1e1457187f71dad3c8e2d38f231c65350e6678ba71ae2350c58b5009a01233fc54391191b1a35e47a08ea7152e3804872884d1dc140265f78a87201241746d18cc11b1a35e47a091191d4e439454b8e011b7638f45c2907b1b9a402c6bf884d1c8e30148bd8d6919ee372a543cbef201241746d18cc1150e36346bc8f4122323a9c8728a971c0236ec71e8b8520f637348058cf11a0a27e4602917b1afe2e9c6678b1719f6232479c85a711fe39ac6ce8e7d1de92a1e6e290e49b9728cc6608ccf1f7e33b47674a8f9af23d047538a97151e380273eccff223236346bc8f411d4e2a5c700900921ca05347098a8f962a438c0828a8ea2332fbc8729119180a39f45af90091b2a41746e58da31afe28cc5e68d83199e439473e900b1c362d7c4fc8a870a921e147438b0d1d22357476b835116062b8c7128d1b1da23c048c48cff1b6e3dac8888722a23340247e88bef201241746d190e51b2a372c88c8e511afe2e3486e8a651b1a35e47a08cf1162e33ec8188f99119221548a68e3d19962e9258bc7251bb61c8c7ca8b17199e40547358eab00ea3bd2728cba71afd44666bf8bef201241746d18b8d21ba43946ca8dcb150e29946c68d791e82333c7e88d431ae240c47cc8855223238f47288ba49f3335e46f88f9b1f322a4c7e68db8a013427487283cd1b1a41ec5af866d16b6389418a9008952f2a5c54e90e29e8f2134770cee308f63b82872cf4721c940ee56c8c6f022240ec0d08ecc9ceb3b2c61750a98dde39cc65b86e1193e42a2872cd831a9634446bf8c9921ca2e0473a8bbf06ca309c84e8fe5196609ec8898725072234f470f8f1f1b0643946bf8e7506ca3f948898d71062e0e4470f8d3d0e4a09ec6598c27213a2efc5c08c991a2230b45428d7f21ca39d41b28fe5222635c461683911c3e34f4392827b1966309c84e8bbf1702326456a8c6f092e3e745ae8f4519d2342c57f4a859e02366c6db8495150a0c5468586e123021fb48b98d1b1a1e3ad458e8cf720be3742542d09d092a0f345428e5318ae343c6158f3920160aa48c88e1a9e3f380c74d8d9b1c763c7c56a8b8119d23a4c8c04f1f9a16125c57f4e939a1e2d72685cc111a16032c7498f1f1816326c2cb8b3d17963d327f2cd831a22309c6a58fe51b063444613909d211e0f348728d7f1cea0d9433690d71a1e420c7ce8b8f1ca6) (ReplayFast.packedGroup 6 0x3014362903a94d337e46c69143180a3e4c7988b5e9aaf38f40cd8a831daa355c5344df3a28630143628df3212a3892564c3f31d6538168a18d39180934966928e051ae22e045648cb91f512b266c19143180a352c5648e3a99b338146b88cd89d4b450c60286c515b2184c7525095a286431c602514397de414c5c39143213a396c84a8e9f1d362f542f18df91b1a368c5c8906f062e35c48898cc3194141be5f78d83212a3a6c6a59143213a35fc72d85e31bf2368c5c88e3b1b1a414c74f8bd5177e2e1c7e88f391d520aa4235906f2016125c75c907ea12b2fbc8299143213a35fc72d90951722368c6fc85e31a9e2f546d08e8b177e3f447c9900b1c363f1c18b85a71c0a3aec8498b9b1b6e32ec7c58cd31d5e41b265dd173220a32ec6708e649f8f2fbc8299143213a35fc72d90951722368c6fc85e31a9e2f545ca8bbf19322e1c7e88f391f8e0aa431f86f322e6346c7fa8cd320522574813901097232e546bf8bbf174e2e1c7e883651972389c5c850959b062fbc8a1909d1afe396c5c38fd11a96414c84a8d692286427424b8cae9ad338ec87a8d4f1b1a368c5ea8b8d194336447cc509597de450c84e8e5b212a360c6bf8bbf22862e1c7e88d4b20a60d9465087251bb635c469e83171e723aa46b490c519ee334c54690151a022da46769023210e11ac5778d4f201638ec5ce90e09943360c6bf83652286427463a8cdf177e2e1c7e89053222632844648cc31e7236846a783170b4e3aec8498b9b1b6e31fc16f8aa11a26402c5ce90f514de36346b08c65174a33848994ca19afe0d948898bbf170e3f44829902f1aca328465390171b062e1c6bf83651aca444c8319143213a352c8298b8f1b1a35e45ed8f411c7629bc6a78d610d96319483e919d21c5405e80b8cc31b42353c4c786031b6e3aa485d9108a02f2efc64c8b872022405c80c88ff1e723aa437990c51faa2a345b480e5203942566d190f5092e4382884d109062d330e6c18d4b0bc638ec6fc8d61178236346198a89933a2e925c7d0f518de444c6178b8f14820e0c1e09107180e313c4058f1c97b741ec5af8bdb15123892764c59b1d91450e6bf8d832286330c8068b871fa2352c8298ba7199e2efc7118e05212a3f445df8d1d201a2e1c391854f1ace3aa479c8d6908ce323284ad0951d1e1a946cc8d4f1d3e39ac6db85e31e4637e47b98e3b153e44e46c690e2a2872fbc68e900d170e3f448a18c0d1afe2efc56390611afe0aa48b98cc70de62efc64c8d1d201a2e1c7e88f5117de30346bf8bbf199e450c68e900d170e3f4469e8d9d202e3efc4c790ed0b4e3aa43bb8ef518be32dc81e8e751b453d4647f90251ea1418679c831720c235c473a8fbf1b463d0c6b68a6e958f360c5f791431afe2bcc8068fd11a96414c6a785e31c7637e45638d6d1b4540962358ea8a1db3e2c8764f51a03a3d42830cccf0b4e23fc6b38f8b173636747578e7320c245ca606cba71afd3f167e28e12a28735fc65e8b951a3a40345c38fd1174e32646678bbf2286389c8b98c0d174e3f446584c0d9e4646c46068923204934766bf900d1fa22efc5c38d1d1e720aa48b986f31fe9347675d831697af0c5c70285a7199e32646628cbd1ee62d8c8d8503d8a5a40f289cc25f226539d673a90f4951b334c8304d699afe2efc64c82a90de645cc6638f90971b2e345df83650e4a376c6b88d3d1f162f2c5cd83171e7243146698eaf20c13efe7df8cc1199e2e345df911320623c8c0c690149f7f33046678b8d177e3bd47df8d690e46180c5464ac79b06330469890531a9e2c5c2f191131d963582564d06316572c3430987f721a62bec76b507fa0fe44ea831cd831afe2b646028bbf1a4a418c59585a7062e2b245638acf22720d946a5905322262b5456b8f011c7629bc87a8d4f1ac236345eb8b9b1f3236dc75d90931a3a1b2c8188ca71982405484e8ced18ca0b7c63f8a77174929a63318ba4a0c7360c5648ac7159e2b646028d4b20a6418c5348ad515ae38ec87a8d4f1b1a11ac6bc8f411c79418e6bf8bbf06ca349418b8f39055245cc6699011155e418a89ccbbf06ca376c6b88d3d062e3ce459590c519a641848088aaf99da2aba692cfd1180a2b647e88c051a1e349266ecaed19ba44e48054ddf9a96360a532ca951b42178a54aca9b1bf2363254dca9b152a438a534ca6914ca442274ccddf1d312a5e54b8df91b19427e84f8d149a4b349457d90d295db2bb46d085e31bf236347c98d8317de2bb46d085e31bf2414c6cc8fd1180a42743628d0f16be463466b909ca31b380c8c68c5095db2bb45af8fd1180a42743628d0f18a22b2c5858e251a820d4418a8df50182149425f8e851ed23e0477f8bef1b363f446028b5f18a22c2c7128d410dea302c4658db719fe396c6bf8cd720a6353c74d911d16be335c74d90531a9e3f4460286c51a1e2b2c5688b0b21fa38946bf8be11a820d4473f83151bea396c32980c10a4a12fc6178e851ed23e048af89b51d162e9288ec6531b462c8c88e4eff936a178c6fc8d8d174931467e88c051a1e43028c6cad1161643f47128d7f17c239fc72d86531ac2457c6d14cd79fa230146878b0d21812ed6837903b16163e0a744cc731cd92bb684e8d0f1fa230143628aed1b6e366c8298ad91d1237e42f18d4f176a414c6fc85e31a9e343c7e88c050d8a))) (q (q (ReplayFast.packedGroup 6 0x35fc8a1865317aa05745e18a9f15da42741058ee718c240542d38ea9159e40fa773ca9f213a082c67f8ee7160e415a83dcda31d1641ec8a18d7f0ca62f540ae8bc3153e2bb463090150b4e2e1c754507b9a2628b483d8b5f153e42748a190fd1c4a2ddc0d190f4953f2fbc6c19053153e352c6e48e3b1a9e450c74a8d7f14c6169c7a690f51b463f8c69c8c049b93450c6e48c051786337465e900d1c4e2e0c5ca8d7f174e32646678fe317ae45cc7198d671ce22cf473390f09b932fbc7a690531b92353c2f18df91a72368a6e4cdc91d2a33745788d311afe35966678e329b933a548a18a631afd38ce3898cbd1da639847194a9f953e3d347458c6b15b635ba54fcf93201642645af8ad5153e2e9412f8dc894df2f04544911aa337122c2068ba4a0eb15a45d24b238c3639fa5dad09d0d8a2ed27a6cf4d2286414c5c08b2320ea36846a7919b21ea36347c98b5f14de2d0c6b286cb09c61c946b88d3d062e00447e88eb3180a02bc56c8ed917fe1a045e64a6f9b063d348cd90f51b1a35e47a08a6f152a2a5c82990751a9e2c8c5c08e3d18822b5c7a6919b21ea36347c98b5f20a641d46a78b232286444c3928d71062e3f4460286eb234e2f32620cd611882328456b8f4d233643d46c68f9316be414c83a8d4f16461c946b883171fa230143758ed9179931066bc8f41126a44ac7008ea318822e92895cad7233a29048958ba4a1b324d437590d9212e380276cd143234f2c2c87e8bf71afd2f365e691a715f63b628cdd05320ea353c591914315aa2a7c765919b1b1a30bc8898725072235c469e8e1f062e00446f18fd121c230145e5910f201e308c8878bcb21c232cc13d8b81153243246f88a011a562ba457586eb09fe2f3a695cd2b2275308e5af8c231be2353450090a722761bac27f90410342046c72c50a7996609ec5c08d2b9a562cec2498c111f19466e54f905320ea353c8a1919b1ae20c5c6f18fd1180a3e4c5af8c231749466e82990751a9e2c8c5c08ca121c23e4c84c900a9fa3450c7e88d5e9bc7343c6af8de2a0eb360c5918f4d2286352c2f18e3b1bf22a7c7658d8d1ac2444c6b8831720ea42748cd900b16be42645d28c23180a3f8c6bf4c2395aa308c12f8c592082429c5ab519b8bc637e46c68f92a0eb360c7a68d4b1c76125c83a4b239b063d346a590531646466c6a7909d0bc638ec6048df9153e36345d24d659a8e450c5c08f4d0d9640c46b28b6d194e254c5d88d7f095a2f1c32990111d763ca254dcd791e822a6c71e8a8312a2361c7e24b6fa21e1c4c5b74d57953635e47a08d569f1f2f2c7c74f4d9e9a32e45c48c9719fa33745ca87251bb6002c7338e611f2e2dac6668e8d1f1d33f67a6919b19722e2466e8b95228640bc6bf83af178e336c81a4f8f967a39c47c7519b946635fa7a6cf4d15e635fa7a6cd7f213a32e45c48b9520a63d346828365164630146a785e316ce466a8d5ccd32355466e6c1909d19ba3b4c81a8d6119d231a4019919b1df93d368a18d7f178e32e45c48cdd172a325c8298f4d1afe32e466e9143167230148638cfd00161c4c8818c8717ee43f489190a299fb35fc65c8b8919ba450c81a9105075e45cc8178bf70e493d366a785e31bf236347a691431afe2f1c6988cb9171233745ca800b1bb6359c8178f93119233f479c8c049e9b40d488283af032a45cc8178cd30e4a34f47388b3d17e63d32891cbc719722e248918ddb2222440c6438d91154236da891c127001640d4882819522462fdc5468725081236448d14b39a2862f1c66e8e2716ee448c59c5143a0a6450c6028e9b1a9e3a7c2f18b0d1bf236346f98bef1b062e7c70290531d36353c2f18df91b4632e464b8d8d1b32366c74f8cdd17062e546928af31afd34966988d7f199e28cc6e78d251ac201b40038ef51dee33fc3fa8dfd1816398400587131bb646c48188bcb221e311c24e90cb18ce2d326f9d09d1be63e4c5af4e9b9d362bcc6bf4e9b973e33745c18e9b19b2001c0368a69213a32f474a8dcf192e2e546988d7f199e3bd477b86a50dae16c46fe8e6100161c4c5289103192a46c274dcbef1c0a450c6028da31bf2178c74d91011e622d7a880ce051d1641ea534cbef1c0a450c60286c514d22e7c66e8b83172a450c6028cb9164644046c68df90bc63a6c5868df316be2ba45778e791d42376c69e800b206a44142898f5916d62ccc545861316e13a8665c8b831e9e40c41d786cb206a44ec750800aa2032c8c5cf8cb919ba2e0c5ca9143180a44046c18b9f1972450c60286c519ba2e0c5ca8ddb1a7a002c7529035220a3a6c0ca85131eb2178c58e8b6b1ac62ccc5b290fb1c4a186c73f5101a2023d3c6bf83af1f2640d47d88c2094d3368c6fc85e31d36184c8ca4b9f9b06450c6028b9f161a3a6c6a58e3b16162b645349143180a2e7c5868e9b0bc637e46c68f9294d32d7c6318e25023633848204b9f9b06352c8298b9f2286301456c8a69165629ba5cfce9f1c063a6c2f18e3b1bf236345cf8bef1b0640ec84e8e051bf2368c6c69143180a318c87b8d6121c23bec3528e129df7450c602903b213a2c8c66091131df6376c3918daf1c36318c88690ef1b352e7e7c98b5e9df7318c56c8efb1d9a469c71281a1173e42dc3139040a1df450c60290ef142e2bf46678f171ed60bdc68d8c0b023603fc7c0503ba286) (ReplayFast.packedGroup 6 0x363c7cd913b210a37ec05790ab004a36642878a171ab942ae6cd8e0f1b42178c6c78f9b227642ac3099194a157414c6cd8d0f210a37ec70190ab15b2285c7668d5d1616143c6fb8d9917c21b2c7fe81e315913b8e5f78d9b1b42178c7718d9b14ca427c5c18e991b42178c65e8b6f1c6e458453a88d112c63664796903519c233fc77a82991f32268c6e98c3d0e2e3bb47af8c5920d129d68298d9b14ca427c6c1916115e6325c74c8da10bc62e0c65e8b951b9e29d46cd8b83197a373c8b08b952292414c8b08af3170632f45b78ceb1b8e33447a28e5d1a9e32f45c18d3f0d96124c7fc9030a29336648a48b4319b6398467d9034a293366c8298a65213e325c74c8da10bc632f45b791311b1e2e5489d91491cba36140e2827918363d1462c8c5b1c02324453c8f98a293366c8298a65213e3a646d085e3197a2dbc6c7913b192e33ac5ca8d4f15ae32447a28897229242f47008acb0b3633847924a759c0639747a28c9119a23e646cc8cf51b0a380462d8a75206a33848464ee397f237e46d18ee315e62aaa771cd9b17f23b8c8738dbd170632e471c8b1f172a36040128b671b32441468d835118013e6e7078d0f142e1bac6ae4da79b36380c6d38f211b3135e684f8a651af23f342d481431f36436471e4ee395e2366c74c8da10bc62e0c65c8b6f1b1e325c58f8b951b023c2c7718d9b1b322c7c6c08b831972373c5fc8b9500161c4c6ed8d671fde41ac81790311d9e401c5a186171e05401e70188c91c8e401c6de4ecfa0a6299484f8d9b1b322e5489d8c8923523d148a48e01109a219c7674ee3a20a40d48ba8cd3178a3e3c39283af205d3b3e76787d71dc53c2e58f8d81170632e45b78c97172a3c2c6cd8af5163e36046d085e3170632e45b78d8f1bf236345fc8ceb172a002c7d88ddb22ea36448188ca1155a1b2c6de913b15ca355c6a78e029e17441481a917519a62f147c78725075e40ba6e9ce0117b30e0c5ec8dd299ff366c6c18da10bc6358a77acd9b14ca427c74c8da10bc6363c89d8ad710ce3b5484b8e009dab29fc76a4f2d95e62f5253aca75001542368468d6294f33b3c53c8ce11e59334666885b11dea1c8c53acddb1ece3fda8b0cd9b22c2366c53a8cff11a228cc0f98d991b022fec2878a171e16357267fcb43170632f45ca8cdb1cc233ec81a4a759b362e0c65e8b6f1aca366453a8a3303e636045fd8d9b1b42178c6c7913b06ae285c7858d5c94eb366c532909f20a635946cc8e991b42178c5c18cbd16de363c89d8c9722622e546e78a8b04f2306c7008a751b36414c6cc8279192e376c7f79031191232447a2897b109a3b3a53ac72319c23b0c53a8ee31d9e33fc4bd8f5ca2c3380c8b088d1146607cc60b8d98a2c3366c532909f1c063a645a38cd91b320a646708f9919ea45847004c179b02391c5fd4cd99b36360c532909f168e2e0c65e8dcf1c063a646d085e316de1b2c66c9031000e376c0059035053233846748f99162a37e46b08c171b1a319c6dc85451a5a3bac6278c3d220e3802696d05319fe042c7ae4b479b36299484f8b83197a373c7018c971d3236842f18b6f2262363c5ca913b168e2e0c65e8dcf192e2dbc5ca8cd9000e34b464b800b0e26376c7b38d911fee392466785b1229e46c2696ce61206a0ebc7a78ddb024e34b46568ef50d4a3bca5a3cd99183636ec7004bd59fee002a7cccd9b1b42178c5ea8f989e43325c65e8b830d9640c47908b471a5933ee64b83af0a2634f467d4cdb8016336c6ed8f671fed3d7677a8cd11e89306e82991491b2a2f447a28c9118352a2e6cd905314ca427c5c18cbd1b9e35946cc8e991b42178c5b78d8f2276325c6758b951a9e2b5c6488f45229238042cd8a8b197a2e0c5ca8ddb19f63d9c1d7903519b63fda545c00b1cc240d467083af0a263c9467d8a8b1a7b1c9469e8f9117923d7266dcbc719b532466688c91200a46c42a74d65970632f45b78dc71aca23446ed8f6715ce3fda6b2c1271de52b9e5738d649b8f234464b8cbd172a36443528a010e4a376c6e38f0710c23c3c59e8b3f0f4a2b445e38bc91a3e2f245e38a0103c62cec5a984ad1f2a3e5c0d28bbb177a36441c88d8b181e141c7774d1f8e4a3644468849905ca2aac68f8bf918f6458c5168b7d1a023dea6a7cd9b1b42178c8658bd59bf236327edc03f1c1d333666890049c933bd47248ccd199e3e5c2c28ff6a02b366c8298b1f1a0a2bc44fc8d811b322f1c588865317ee3d1480a8df718c22c2c4188f7aa197366c8298da10bc6363c7ed90ca94cb366c532509fa13e366e6cd905387ce2fbc8298bd51a9e178c6fc8a9f213a3d3472d8da2980b1bdc30d8e2497ab2f546028f4d1d123a2c5ea8c051f2639b2744ca9f1d124272736ce6d153e402c5da90f516be37e42f18da1213a1b1457691431afe431c87e8e250c3639fc6a08c2f1da61c4c8d58661119636da736cbef153e42747a68da318e639b25eacd7f153e427472d914317aa05745e18a9f15da2e1c5f78f4d1b4637e42f18da11d16450c329907b17aa05745e18a9f213a0c5c2d388ff16222fdc6e18db71e0a3e4c87e8f0917aa450c3298bc30b4e40546538b389e1343d400f8f091f760b7c1a08f98970f2e1c754507b97de2f5454f909d1e9a35fc83d8c5f18de31cc6d18b3921e941ee5f78d7f19fe2a7c84e8f4d20f6)) (q (ReplayFast.packedGroup 6 0x377c5f78e3b18c631645fc8da11dc6377c71d911b162a34144688a3303e6366476d8e1b15c62c343c28ed716522fd258acda10bc6446c6fc8d8d1dc6377c71d8b151f32351c6ed8723199a414c6708da10bc637e46c68ee31bbe38ec8998ba5213245925fccbf91c7234148738e0d14fd38e66d085e31bf2363471c8bf917de2e2c5958dbd199e1c941c88e1f1b162b5458a8f99197e338476590391ac233a408d827b1822346c7c682a9181d333e5f78d47162a3e6262ccc631b423b8c6ef8e3b17de31645fc8ccf146607cc897872519c2451c76d4ccf9b42178c6678d6119c230ca62ccc631b423b8c6ef8e3b17de178c62c8da11bbe38ec2f18b0b1bf23632585cbef161628cc5554b0b97de2c2c5448f991a8e1c948878b7496172fbc6d085e31866333c6b04c599bf2363462c90e71b7a33845854c599b42178c6fc8d8d1c062e2c7718ddf1c7631646198b0b1ac236f48898d491b112cae5718b2a97eb07c45fa511ba23628cc555511b9b423b8c6ef8e3b223636347118b8d0e4a2bd47ca511b9b423b8c6ef8e3b22362a247cc8d470e4a443c5ba511ba23636842f18c331ac234248898ddb0e4633947cc8ccd20a644cc5d288d91a89446e88d8dbc971b371456a8b8d1c8d388e6608b8b20622aac3658e46a23736842f18ee31bbe38ec6198d611b8a446c8898ddb0e460e4470f8d710e4a388c6668f9521da42a47cb511b9f322c565e08b1517493b6e5fd8edaa28f386c56a8da10bc630cc8a38d611a3609ec7c18e4b03e2446c7cc4c5995123e646a38725221e2dd2585cad5228e426c0f88b0b2086459462c8ba515623dea544cbc11511318e6d08ee31bbe38ec5f785e3219e318c5fc8df91b1a39cc8738dbd23362c72739cda10bc6318c6fc8bf91dc62fbc7398e991b42178c6fc8d8d1c722fe47718ddf1c76433c5708e031702360c88987251ae2443c18b8c37163a36f45e18f390552465c81c4b1d95c2451c84d8b1d03e237dc8b28a81174937de6fb909d1616410c820812b230d451e08d886f2081318e6318beea19f3a646d085e32276363c867914698c73b8c6318e991b42377c71d85e31bf2363453289511e7d318e5788e991b423b8c6ef8e3b0bc637e46c68a651b06333c68288d1146607cc6cc8d8117f6285c63183571ab92a0e74c8da10bc62a0c8288b989ce73a646d08ddf1c7636345328d831ce6366488987251ae2443c18b8c37224237ec8508a83161a066c56050a19b7a18fc0348f3a9e7f2a0c56a8f3f174a42842068ec9213d391e6cc8e471b7a2e9c6608dc5162e444c73a4e7394ca09e46dd8a831e7e427c8508ba4971b2e345958dbc9aa30d5c84b4ccf9702380c6608c9722261c941c88ddb1c3e1c8c6678f95101a42a46a84ccfa21e333c5e38e731f1e331c7cb4d839b42377c71d85e314ca35846c1916d174935466a88f9694ff36f46cc8b0d0f0a2b8c5948ed703e2426a760ca7f1d813b8e77190a315323f747e64ee39dc638d47ed91529c6b38d45fc8b1f15e62aaa58fcda10bc638d45fc8b1f1dc6360457a8e0f22fa32c47154e0fa2a63b8a71acee31d3236842f18e351c1e37e47ed866f0bf6363456f8ebd22ce3e6414c8a649c6b38d477182991f3231c45698d6e997b02345d24e359dc6454c71a8ee31b42178c65e8b8316de363c89d91531a0a455c7cc86a51c563b4c005871314a236747244e358b2a3662547cd9513462a3a6cdcd9b1c693f766cd8fdd21a129965328e3c9b07360c6cd8cf8a13b360c6fb909d03e2348a8a2cd9b228938ae7158d82a2bb366c8ae4f019b363c046c14fc39f86360a829d0531e89380e6cd8e029cc729947314da19b363682851cd9b214537ee8298dfa9b33366c6cc509fa13e29947004d619ac2360a6b1cd631b052f465e88ec517492fbe6cd8bef1b42178c6fc8da29dc72fbc6cd8e991b42178c5c18ee31e162fbc6cd8ee31d3236842f18e371a1e383c6fc866f1b1a368c6bc8d8f1b3634145c18afb13f23664790909f14ca366c57290d921a63e646e38e029e4344ec7908b469c6f366c65e8b831b42178c5b78e3715e23d9a785cdf91b1a368c65c8f0b1a1e383c6bc8d8f1b36341457d89f91b322efc84f8a651b3627e46cc8afb1b42178c6fc8d8d1a0a2b9486990d91c06328480a8724977f44ec36590310e4a40545a34f0b97f23c2c5798aaa9e17366c65c8b8316de325c5fc8b1f1a0a2e547858d8115ea36644fc8dbd177e389c8ba8cd31f623e3c81a87250b4e35648174b479c062b648694f679b3636842f18d051ece2d1c66c8d9919ea32f45c18b951c66336c6c0903517f62f0c8c04cf59c0637e46c682991f32268c67a4b479b36299484f8d831ece34145c18cbd1b9e325c74c8da10bc62dbc8988d8f172a44ec5a38a8b1aca366413c8c1b1c0238cc6c08bfb1ac239547fb800b16022bf481a8ce119d23b0c5398c069c67325c65e8b8316de2e546678bc71f1e38ca7b3cd9b1a0a3d9c66c89f91b313d9e6cd8d05168e35944fc8d9899eb33d45474e338e4a3d9c7194cd9997a2e0c5ca8cd91e42336c7304ee397de366c6d085e31dc6383c6fc8d8d1b463e6c6cd866f0bf63a646d085e31af2363c8b3913b1b4e234480d8d989b4f19bc2fd8da70c2646527cdcbf91f362bcc5554f9ba0a6366c58f8e991b42178c6fc8d8d1c1e343c5c18d811af2) (q (ReplayFast.packedGroup 6 0x440c6d085e322623d0457a9089168a380c64b8d19205e36646fc8f571b1a2ecc6dd8b331682299264bcb5115e2331465c8c9704f631345b18b651ea62ccc5dc8f56a1132bc45e587251392185c68c908901a21a7c6444b4595e233145a28b8916fe3d5a553caa715e12d465a88af0998b33145784b5396a62bc65788e5b1dc52bc656a8af0a27b44f45d2919b150237fa56acee3092e2b547718c6f19c2410a578caf11b42377c5f78e3b1abe34346c08ad91b2a2fec8c58dae9abf36846ef8e3b1abe2f1c6c08e99178e36046af8da11bbe38ec8748bc71b02357c6878e031b42377c71d90cf16862e5465c8b89192e3b8c6d085e3218e43046b08d6315a209ec7be8d18a19f357c77490cea1d32fec8c58dae9d33366474c8d0f21d2433c5b082991f313a665fd918b1b5d34366d085e31bf2363456c8cb91712325c68687251d322bdc6cc8a8f05323e6274cce991b42178c6fc8d8d219e443c6d085e31bf2363456c8a83219e00946878b9519722e2464b8a9b161a3b8a54dca9b12a2361c2d48d91174a1c944ea8e21178a4612887cdbb1b312bde0128af69a1b343c5ca8ee31a1a443c7108bc5161a3e1a6cacd0f161a3b8a56cce991b42178c6fc8d8d15b236646dd90cf05323e6477183cd1d32365420b8f47213d36ee6dd8ad717a2427a56cccb917123b8c6868ad91a521b2c6ed86cb171232e45b78b95192e00948188725178a3e1c5568f969bb736045fd857708d640c46ed8d7100160c5c81a87ed1e7534a656c90cf1a52009456b8e991b42178c6fc8d8d1b8a3dd47d48d6120d63a8c895909e9a5336045fd85771f5234a47ca512ba256467483a4ad99b42178c6fc8d8d15b236047718f75218e358256cc02515b22e2465c8b6f172a325c6e28fa920d6355c36590311bb6002c8828f97178b2f146698f8ea0d73dd48358f8b004a2e5465c8b891f3232848d48ddb001644147cb8eaf178a334c8364b619dc633845b04ee99a1e3ba47714bc79abe343c74c8da10bc637e46c68e031bbe38ec5ca8b891dc62f1c84b8d5f1d3236842f18df91b1a3e4c7018ddf1c7634ec8678ad717ee337c75190cb1552427a5fbc0251c062f1c6878da10bc637e46c68b9519722e2464b8ee31f3232842d48725072235c45fb8b3d1f1e2c4470f8f5b1f1a318464f905311962f9c5f68b491a26339c63450979b32425c6878ee3138643a486782991f3231d420b8f1b18b6338471f5097a12e3b8c7228d0f18863b8a722d0cf05323e647228cbd18c5425e84f9097219e2d0c14c8f991b7a0d947108f590d6e169c5878f029b7b31d43368dbd1c360f348618d131a3631ec7c1509790ce45fc84b50e9a1d23b8a554caa9233a2e92634cc691ac13a8e75191a518922e9269dce030ca600945e38cb91712138c5a186cb20621c9469d8f8b17ee2c44825872c9abf3a646d08ddf1c76357c6cc8dcf1b02363c5fd8c3d213e34a47698bd517b13b4e74c8da11bbe38ec6af8d991b9e36046c78bfb1a5230f484f90cf0b36360465c8b891dc636842f183cd078a2f54769903519c235846748ec318d22c82694ccb917120a1c6948c451bda3ea2622c953188930f66d08ddf1c76357c6cc8c3d1c0636846ef8e3b1abe36646e78d811b1e2fec5e18b891972178c77190cf15ae3b046fd83530c7e35ec8938d6119d246046348d0519c23b540198b21964206ac77e4d8f9b32373c6c08e03172a32e45c48c971dc6363c3928ddb0016441481a85131f2e2f247c88b43180a433a6c7cdcf1b023b8c4e18ad91d3236842f18b8919722dbc6c78d0d1c963b8c6e78d811b42178c5c48cb916de363c89d89c306ae2cc289dcc3d2275392e84f8c0522762f647258ad11b492f666d085e31da60a646708d6117b23e62725cda10bc637e46c68b9519722e2464b8ee30e260e145ea8f8f12a6327c7258fc31f3231a4520841707063c746278c3b1df22e92602c9c306ae2cc261ecee3053233847cc8c63987a318a598cc051661373e5c48cb9172a3b8c6d085e31b9e35846348aa31dc631a474c8da10bc62e2465c8b6f1b1e33846a88ce11dc645c489d82991f3230f47764d51a13e354489d829917b23e62551caa31a0a0d945b38dbd220a40d470d803319d2346c4ae8efc954731a47018bc71f522c4455190529f5332e45c487250e263ea26e7cb9519722e247698b671b9d357e6d08ddf1c762e2465c8b6f0bc637e46c68f931c06357c7018cb9171200948968e030e4a376c6b88bf7001644147ad512da062364436590ca9abf36047ba8d611abe36048638ee29abf2fec5e18d5f0aee0c5c8c0912c9eeb3b4c13d8f750015431e36290c716463892586cb0d21813d660c380991eb1310e4338c42a1d3270c8744c6398ea3bb620b8eec9dc73b8c5358c629dc73b8c7804c639dc6318c87b8da11bbe38ec6878da10bc637e46c68ad519c2410c8b28c5722d62e9287bcda11dc6377c71d8bef18c6343c2f18ad521ee32cc6d08ddf1c7633045378d0f15aa36842f18df91b1a466c8b29041174a256c5408f2494df29bc8674cb39bf236346b08cb314de433c8cd9165208641045d2812b02362a047e7909b164e461a537ce031686343c87b8ad51702325c6d085e31bf235846c6827b14de3e6472587250722387c6c58ce1208233a46088f8d181e2fa47cb8cc717c63df2631cee31b42) (ReplayFast.packedGroup 3 0x6358bef1ade2fbc56d8bde98d72fbc6358bde97df2fbc5ef8af11f322f045538e4095e30c645784bef97de2d4c5538bdf1b42178c5a88a671b3645146fc8df11b1a31b489e4b5196a62d445538bdf15e236842f18cbf17022f2c3928a671b3637e47a08d8d20e62e94570919b22da358413d8f4f1b32219c8a84e419b4239045d2514596a2451473185e322623d025efcaf117be1a7c5788bdf01a22d4c5538b5114ce377c6d085e322623d046f8915720e52f7e578915d17bd377e6d08ddf17de38ec5a88b53198a2bc465c8b8917961c947f58f491d76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40100000000040080060000004000040482000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40100000000040080060000004000040482000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,97,103,106,114,134,161,162,175,186,224,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b67,b80,b81,b87,b93,b112,b117]) rfl
