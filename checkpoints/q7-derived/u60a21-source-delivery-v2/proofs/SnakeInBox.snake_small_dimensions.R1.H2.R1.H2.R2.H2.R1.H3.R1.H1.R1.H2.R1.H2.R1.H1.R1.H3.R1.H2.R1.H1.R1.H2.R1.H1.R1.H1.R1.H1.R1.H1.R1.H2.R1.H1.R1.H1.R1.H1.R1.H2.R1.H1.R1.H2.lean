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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53188935)) (leaf 101716973494325)) (.fork (.fork (leaf 4292987) (leaf 4292891)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 58384713) (leaf 121509793800333)) (leaf 53332690001951)) (.fork (.fork (leaf 140204578660475) (leaf 132507057823917)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 69825498701903)) (leaf 4309361)) (.fork (.fork (leaf 47834058006599) (leaf 86322064891931)) (leaf 4243821))) (.fork (.fork (.fork (leaf 58384681) (leaf 70926621089889)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 95117218521101) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4538829)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 53332690051161) (leaf 4407755)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4506029) (leaf 88521223397525)) (leaf 4530727)) (.fork (.fork (leaf 4211071) (leaf 4489665)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 118210990497927)) (leaf 4506061)) (.fork (.fork (leaf 457201197817) (leaf 51132458688581)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 476933612333) (leaf 119311307448473)) (leaf 4456953)) (.fork (leaf 131405532717255) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4456911)) (leaf 101716973658265)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 135804116164807)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 4276485) (leaf 132506789388489)) (leaf 53331750412361)) (.fork (.fork (leaf 66526426865689) (leaf 106115288703129)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 460154348287)) (leaf 99517413531813)) (.fork (.fork (leaf 461496689413) (leaf 693292363247137775041065943048)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4407727) (leaf 4522453)) (leaf 101717107974313)) (.fork (leaf 931005867408065628105368862776) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 47782756376)) (leaf 72019286728707)) (.fork (.fork (leaf 120407060602907) (leaf 125908377215173)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 65427989127267)) (leaf 4522491)) (.fork (leaf 4432411) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4489709)) (leaf 54876693)) (.fork (.fork (leaf 34636696870935) (leaf 135805726941411)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 121510330671253)) (leaf 599)) (.fork (leaf 46734143692805) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 120406925860891)) (leaf 105015105871919)) (.fork (.fork (leaf 134702591025205) (leaf 140200686117047)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 57728186064937)) (leaf 66526426865737)) (.fork (.fork (leaf 99516339658901) (leaf 4555255)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 48933972287513)) (leaf 139100905971885)) (.fork (.fork (leaf 121510062301325) (leaf 53331750412305)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4588005) (leaf 443375084243)) (leaf 105015105904687)) (.fork (leaf 76425118900227) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 99513654517813)) (leaf 86322065793051)) (.fork (.fork (leaf 132503030849709) (leaf 1049843277800703140339202981928)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 58384753)) (leaf 45631544647683)) (.fork (.fork (leaf 69827109511271) (leaf 4473257)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1138976170883411369896697168012)) (leaf 4497955)) (.fork (.fork (leaf 136905641205941) (leaf 137997098901595)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4227369)) (leaf 4596271)) (.fork (leaf 83022322917507) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 54628696190)) (leaf 66527500755017)) (.fork (.fork (leaf 4489613) (leaf 30239724216359)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4227425) (leaf 39058595863)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 443643552467) (leaf 585)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4571553)) (leaf 54494462076)) (.fork (.fork (leaf 100617059377319) (leaf 138005287166179)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 56367819) (leaf 438945358537)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 4456913))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4243797)) (leaf 24740152582149)) (.fork (.fork (leaf 130303739125805) (leaf 121510330736797)) (leaf 57269049))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 109411541508227)) (leaf 4210999)) (.fork (leaf 4358441) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4555259)) (leaf 4440531)) (.fork (.fork (leaf 48051224604) (leaf 4571567)) (leaf 4227441))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 625)) (leaf 70926889394241)) (.fork (leaf 4555177) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57252663)) (leaf 4342047)) (.fork (.fork (leaf 49796268086) (leaf 4555241)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4391291) (leaf 4374811)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 1105924)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 112706183602245)) (leaf 35737416605737)) (.fork (.fork (leaf 4571573) (leaf 4366867)) (leaf 5218911))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 56154801)) (leaf 62128917192777)) (.fork (leaf 68727597867061) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 472235418401)) (leaf 51129237069845)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 55040553)) (leaf 4407803))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 451026428647)) (leaf 4325661)) (.fork (.fork (leaf 53823291506) (leaf 4456849)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1084492905179650891422031331382)) (leaf 57645927)) (.fork (.fork (leaf 55528894341157) (leaf 47380054034)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4374809) (leaf 1218209169838954549289179250796)) (leaf 841863303177095435342177665044)) (.fork (leaf 99517816021045) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 476665144109)) (leaf 473846227747)) (.fork (.fork (leaf 136901614280873) (leaf 457335431929)) (leaf 4358451))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 95118293082253)) (leaf 4555181)) (.fork (.fork (leaf 56187573) (leaf 53975463)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 96216999387271)) (leaf 4325759)) (.fork (.fork (leaf 113811198697607) (leaf 66524279119897)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4325659) (leaf 118209782145159)) (leaf 53942691)) (.fork (leaf 58399683) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4211027)) (leaf 56631493189671)) (.fork (.fork (leaf 54663675) (leaf 117110136348821)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 134702859460661)) (leaf 51944013910)) (.fork (leaf 120406926319643) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 127008962797667)) (leaf 58384717)) (.fork (.fork (leaf 464852542219) (leaf 437468783299)) (leaf 4473223))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4555237)) (leaf 4227333)) (.fork (leaf 4497955) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 56335047)) (leaf 70926889525345)) (.fork (.fork (leaf 4407791) (leaf 58219437)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 127004935774343)) (leaf 45501833335)) (.fork (.fork (leaf 53330676293663) (leaf 70926889590881)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 70926084087873)) (leaf 54303183)) (.fork (.fork (leaf 4210971) (leaf 4211031)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 57990033)) (leaf 70927023743073)) (.fork (leaf 4538777) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140203907735759)) (leaf 54532587)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 138005018534011)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4276597) (leaf 119311441764563)) (leaf 114912724066449)) (.fork (leaf 132503030833297) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4489729)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 68725718556701) (leaf 1158785629363652716749034913876)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 53926305) (leaf 58384671)) (leaf 4571537)) (.fork (leaf 88521223397517) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 43354087511)) (leaf 635)) (.fork (.fork (leaf 4587973) (leaf 861672762837914890463374573596)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 708149458509379421723259224078)) (leaf 639)) (.fork (.fork (leaf 4235779) (leaf 62129722695761)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4465183)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4391295) (leaf 99509896421429)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4587983) (leaf 97318390276241)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136901614297269) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 128108474425541)) (leaf 139103053652125)) (.fork (.fork (leaf 4243837) (leaf 88521357615247)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4260137) (leaf 4243717)) (leaf 4342043)) (.fork (leaf 70927023825015) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 135805324288227)) (leaf 44535388905541)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 51129505521691)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53328528744465)) (leaf 136901614280857)) (.fork (leaf 4243835) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4334095)) (leaf 4276533)) (.fork (.fork (leaf 4571585) (leaf 4292973)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 141303419314385)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4522451) (leaf 56515293)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53328528793617)) (leaf 122606352326811)) (.fork (.fork (leaf 453979579121) (leaf 812149115899509319876720754696)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57730333745221)) (leaf 114912858317001)) (.fork (leaf 437334549187) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 827006209981051255601953849358)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 31339772813353) (leaf 56875785)) (leaf 4301323))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 881482221023039860632889884708)) (leaf 53332555767885)) (.fork (.fork (leaf 127007083520135) (leaf 55531042086981)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 455858856691)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 70925010313297) (leaf 464584073995)) (leaf 1148880900271092483463989821520))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 61029808201775)) (leaf 58384743)) (.fork (leaf 1030033819615609698666218127392) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1242968575345848894931856703606)) (leaf 665)) (.fork (.fork (leaf 57729796874309) (leaf 4342041)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 101717107974297)) (leaf 4538785)) (.fork (.fork (leaf 4407767) (leaf 33538661785629)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 679)) (leaf 4301323)) (.fork (.fork (leaf 106115691372719) (leaf 66528037642313)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53286355050)) (leaf 653)) (.fork (leaf 4473335) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 114909770817673)) (leaf 4210967)) (.fork (.fork (leaf 4374801) (leaf 4243781)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4424193) (leaf 4588003)) (leaf 4358525)) (.fork (leaf 4456905) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 29139004497941)) (leaf 48934106603603)) (.fork (.fork (leaf 140203907735727) (leaf 633)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4342039)) (leaf 18144022437905)) (.fork (leaf 935920755438411884356153589818) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 901291679798411096616602468428)) (leaf 4432411)) (.fork (.fork (leaf 138003407790235) (leaf 53331750395921)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53331750363153)) (leaf 56171187)) (.fork (.fork (leaf 53332689936415) (leaf 7129)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 26941189365801)) (leaf 5014110)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 58039191)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 62127843434573)) (leaf 140204578889919)) (.fork (leaf 69826572574823) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 17044242358287)) (leaf 4309265)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 72018481422339)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 841863304062557166928214507588)) (leaf 4260161)) (.fork (leaf 88521223381137) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 132504104607917)) (leaf 4587977)) (.fork (.fork (leaf 57662313) (leaf 58384705)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4407775) (leaf 70926084087889)) (leaf 802244386511814691661852196868)) (.fork (leaf 4538827) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 55810695)) (leaf 100615985488007)) (.fork (.fork (leaf 4440533) (leaf 139104664461493)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4473305)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 136905775308983) (leaf 109410601984131)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4571565)) (leaf 4456887)) (.fork (.fork (leaf 141304358985951) (leaf 53332555702301)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4243829)) (leaf 56892171)) (.fork (leaf 132506789388457) (leaf 64327672045637))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 124808731320451)) (leaf 615)) (.fork (.fork (leaf 4292909) (leaf 130306155323589)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4563499) (leaf 911196409186092210183895384112)) (leaf 53330676293649)) (.fork (leaf 4588027) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1158785629216065251710269030484)) (leaf 124808194449539)) (.fork (.fork (leaf 4243795) (leaf 99517815234611)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 122) (leaf 1178586625400023222798062420060)) (leaf 132506789159081)) (.fork (leaf 140204713140347) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 26941055115281)) (leaf 121506572230797)) (.fork (.fork (leaf 4506083) (leaf 461630923525)) (leaf 4473301))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 673482904471784551806394269704)) (leaf 4309253)) (.fork (.fork (leaf 61029808365639) (leaf 732911281978543932467369508872)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4342021)) (leaf 68726792233005)) (.fork (.fork (leaf 92918464454791) (leaf 69823216607263)) (leaf 54335955))) (.fork (.fork (.fork (leaf 51809779796) (leaf 35738356146207)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 51132995575837)) (leaf 69826572574767)) (.fork (.fork (leaf 4424177) (leaf 4325715)) (leaf 4268551))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4473337)) (leaf 4292939)) (.fork (.fork (leaf 31339638497305) (leaf 841863304062557166928214392852)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 66524816023605)) (leaf 68725718556749)) (.fork (.fork (leaf 69826975162455) (leaf 125909316690019)) (leaf 172))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 14844950634499)) (leaf 1153833264669796396540917596242)) (.fork (leaf 101716972740661) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 96210421866511)) (leaf 4424149)) (.fork (.fork (leaf 44964896879) (leaf 4571575)) (leaf 4227357))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 1030033819615609698665949691936)) (leaf 4587989)) (.fork (.fork (leaf 45636067449) (leaf 473711993635)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 62127843434569)) (leaf 127008023044231)) (.fork (.fork (leaf 4489679) (leaf 4440525)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4309357) (leaf 1084509830141125496230477217846)) (leaf 134705544077493)) (.fork (leaf 53332287348809) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 58384719)) (leaf 4424165)) (.fork (.fork (leaf 4276601) (leaf 69825364418639)) (leaf 4391281))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 40266702889)) (leaf 454248047345)) (.fork (leaf 29138736029701) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4309289)) (leaf 4227413)) (.fork (.fork (leaf 141300197695649) (leaf 4292941)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 450892194535) (leaf 454113813233)) (leaf 53332287332425)) (.fork (leaf 58384761) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 113810124955783)) (leaf 136905372803273)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 140204578889967)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 48934106603545)) (leaf 443509318355)) (.fork (.fork (leaf 57105189) (leaf 136904835899561)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 62129722662957)) (leaf 53331750395977)) (.fork (.fork (leaf 4227437) (leaf 135804250415303)) (leaf 4325657))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 846815668756377456688769843222)) (leaf 136905372803301)) (.fork (leaf 105015642808479) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 141300197744801)) (leaf 114912858284177)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 68727732084829)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 688339999733990172990103502854)) (leaf 58384685)) (.fork (leaf 4522497) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4424137)) (leaf 46732801122309)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473285)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4440571)) (leaf 103915996749877)) (.fork (leaf 4424129) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 440556167885)) (leaf 68727329169461)) (.fork (.fork (leaf 135805190037703) (leaf 4563499)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 51132727140421)) (leaf 439079592649)) (.fork (.fork (leaf 4489725) (leaf 56924943)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 945862961526514563876414799934)) (leaf 53778831)) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 18144022454287)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1267728283084220674327277469824)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 452637237995)) (leaf 35736342732817)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 62125695688749)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4358521) (leaf 66526963769429)) (leaf 461765157637)) (.fork (leaf 52212482138) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4440541)) (leaf 98416693764227)) (.fork (.fork (leaf 44) (leaf 62129856897071)) (leaf 4456919))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 62126769446957)) (leaf 671)) (.fork (leaf 55530505150469) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 53328528777233)) (leaf 593)) (.fork (.fork (leaf 47832447049751) (leaf 128107668906181)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 154) (leaf 53332555735117)) (leaf 40669405231)) (.fork (.fork (leaf 95115071037453) (leaf 87421711769627)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4407687)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4473317) (leaf 128107668906183)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4489723) (leaf 114912455614661)) (leaf 445254361817)) (.fork (leaf 631) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66528440148023)) (leaf 106114751783085)) (.fork (.fork (leaf 42682916941) (leaf 4522395)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 47830836387863)) (leaf 106114751766673)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4276581)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53689057392)) (leaf 66528440279095)) (.fork (.fork (leaf 4522423) (leaf 140203907735783)) (leaf 55024167))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4243741)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4211023) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 62127843418185)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 70926889525313) (leaf 70927023808609)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 55974555)) (leaf 136905775440087)) (.fork (.fork (leaf 35737416622125) (leaf 871577492225609516479219892256)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4292961)) (leaf 58186665)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 118211393151111)) (leaf 4555191))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 66528037642341)) (leaf 53332287299617)) (.fork (leaf 62127843385361) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 133606166782051)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 56548065) (leaf 65427854876743)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 50064736314)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4374813) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 56695539)) (leaf 132505178546321)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 118207768879239)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4538779) (leaf 4292989)) (leaf 91819355463811)) (.fork (leaf 55073325) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 119311039013061)) (leaf 48934106505241)) (.fork (.fork (leaf 40132468775) (leaf 445120127705)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 452503003883) (leaf 931005867666333557035696324664)) (leaf 70926620958785)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 127005338427527)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 141304358969585)) (leaf 124801482793059)) (.fork (.fork (leaf 4358513) (leaf 140204310323383)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 55450203) (leaf 1143928535577249675704961974350)) (leaf 66526426882133)) (.fork (leaf 18143888236565) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 1168690358751333830316596068440)) (leaf 56531679)) (.fork (.fork (leaf 67626206978075) (leaf 58384737)) (leaf 4211047))) (.fork (.fork (.fork (leaf 42817151055) (leaf 26)) (leaf 46843117578)) (.fork (.fork (leaf 4588017) (leaf 58384767)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4555249)) (leaf 52229017165851)) (.fork (.fork (leaf 106113677861009) (leaf 836910939368709853920291733522)) (leaf 4538835))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4325753)) (leaf 61029942616163)) (.fork (leaf 4210975) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 132506789404873)) (leaf 52883652708)) (.fork (.fork (leaf 96210421899303) (leaf 827006209981051255601953849414)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 673) (leaf 762606125262424593148619816980)) (leaf 62129454227497)) (.fork (.fork (leaf 44535523123217) (leaf 138003542139035)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 475188568873)) (leaf 457066963705)) (.fork (.fork (leaf 58203051) (leaf 57629541)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1138976170440675999679115264076)) (leaf 4571547)) (.fork (leaf 85214097530891) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 95115071168557)) (leaf 4522421)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 35736342732825)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4227393) (leaf 35736342749209)) (leaf 110512261111943)) (.fork (leaf 58384693) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 96211495690287)) (leaf 70926889607285)) (.fork (.fork (leaf 137997233119323) (leaf 4276569)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 58384741) (leaf 767577834835439091427274276902)) (leaf 85218258313243)) (.fork (leaf 841863304062539150880236142612) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 141304224751857)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 55531042021381) (leaf 4424089)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4522393)) (leaf 57088803)) (.fork (.fork (leaf 117111747322053) (leaf 54499815)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 467671458581)) (leaf 4538839)) (.fork (.fork (leaf 623) (leaf 46173003905)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4276583) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 1228113899115946189564484649072) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4440499)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 1148880900271092483464258256976)) (leaf 4309293))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 51133264076869)) (leaf 136904835801289)) (.fork (.fork (leaf 641) (leaf 140204577906811)) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 42951385169)) (leaf 4407731)) (.fork (.fork (leaf 4587981) (leaf 4374849)) (leaf 58384727))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 87421577420827)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141304358985967)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44535522664463)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 441898509007)) (leaf 4440573)) (.fork (.fork (leaf 4325729) (leaf 1030033818471898054197563752480)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1143923699357457876775989264462)) (leaf 4227353)) (.fork (.fork (leaf 444985893593) (leaf 53762445)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 55630449)) (leaf 56628003282983)) (.fork (leaf 96218744217647) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1247918824308831417896466317432)) (leaf 4309317)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440501)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4292893) (leaf 53332690001999)) (leaf 87421443301511)) (.fork (leaf 464449839883) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 54712833)) (leaf 98)) (.fork (.fork (leaf 99515801968661) (leaf 66528305913909)) (leaf 53002939))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4538773)) (leaf 96218475782191)) (.fork (leaf 4424105) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 5014111)) (leaf 48933703852101)) (.fork (.fork (leaf 57056031) (leaf 53332287348821)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 478275953455)) (leaf 87420906365063)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 85218258296859)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 119311039013063)) (leaf 4407759)) (.fork (.fork (leaf 128107132035269) (leaf 4555261)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4489645)) (leaf 85214231765019)) (.fork (leaf 53331750035473) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4407707)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 69826438291535) (leaf 97318389293101)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4506097) (leaf 4358523)) (leaf 4391289)) (.fork (leaf 53332555767837) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342045)) (leaf 464718308107)) (.fork (.fork (leaf 575) (leaf 70927023824991)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 103915728511021)) (leaf 452368769771)) (.fork (leaf 56908557) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4260153)) (leaf 35737953558581)) (.fork (.fork (leaf 66527500754985) (leaf 577)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4506059)) (leaf 35737953542169)) (.fork (.fork (leaf 97318524477487) (leaf 112705378295877)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96210421899279)) (leaf 4505993)) (.fork (.fork (leaf 4276505) (leaf 1168690358751333829216279134296)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 67626072694811)) (leaf 42336097181701)) (.fork (leaf 655) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 116008879808643)) (leaf 4571527)) (.fork (.fork (leaf 4276503) (leaf 53332287234073)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 131403384938543)) (leaf 4358509)) (.fork (leaf 4391271) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 42280214599)) (leaf 134705812644067)) (.fork (.fork (leaf 58384725) (leaf 1129071441495734758279226654792)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 822053844696854088489839919116)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555201) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 822053845287203942044074016780)) (leaf 138003407855771)) (.fork (.fork (leaf 4391269) (leaf 53332287299657)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4407763) (leaf 70926620958809)) (leaf 35736342749201)) (.fork (.fork (leaf 70926889607261) (leaf 4260113)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 911196409186092210184164016176)) (leaf 66526426767385)) (.fork (.fork (leaf 42334217707533) (leaf 106115557138605)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4325757) (leaf 136904835670185)) (leaf 931005867666333555936184696888)) (.fork (leaf 121509793800269) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 139104933028021)) (leaf 4243763)) (.fork (.fork (leaf 53565813) (leaf 64328745918563)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4538837) (leaf 133605898084451)) (leaf 4456961)) (.fork (.fork (leaf 66527500738601) (leaf 4407779)) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 43433863553039)) (leaf 138005018599603)) (.fork (.fork (leaf 647) (leaf 29139004465157)) (leaf 4276563))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4211019)) (leaf 250)) (.fork (leaf 473577759523) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 125906229502117)) (leaf 35738356211759)) (.fork (.fork (leaf 136905372803241) (leaf 136904835915945)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 43891023967)) (leaf 58006419)) (.fork (.fork (leaf 68727060930605) (leaf 980510172086854270676569718796)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 34638307647519)) (leaf 141304358985975)) (.fork (.fork (leaf 70927023349823) (leaf 643)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 807196750615330164414538596358)) (leaf 111610833232003)) (.fork (leaf 100617059360903) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 54893079)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 134705544192197)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 85222151577731)) (leaf 121510330736837)) (.fork (leaf 4342091) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4292929)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4440475) (leaf 110512261243017)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 48453926946) (leaf 114912724066501)) (leaf 911196409186092209084383756336)) (.fork (leaf 64327403610181) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 812149115899473287231209766920)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 112706183635021) (leaf 127005338443943)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 601) (leaf 4456951)) (leaf 4260193)) (.fork (.fork (leaf 4456839) (leaf 53332287348761)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 136905775325399)) (leaf 96217938911367)) (.fork (.fork (leaf 62125695672361) (leaf 4268551)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4489633)) (leaf 96214716899343)) (.fork (leaf 4260169) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1134023806189564056888371396682)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4342101)) (leaf 4506085))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 139105067032699)) (leaf 4276521)) (.fork (leaf 57613155) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 68725987057749)) (leaf 132507192058031)) (.fork (.fork (leaf 4473267) (leaf 141304224768237)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141303956299993)) (leaf 4555235)) (.fork (leaf 59928820162629) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4473271)) (leaf 455456154355)) (.fork (.fork (leaf 69827243728991) (leaf 4571571)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4571533) (leaf 78624276406403)) (leaf 53332690018385)) (.fork (.fork (leaf 58022805) (leaf 4292895)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 846815668756404478836625522758)) (leaf 645)) (.fork (.fork (leaf 96214716899367) (leaf 4588033)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 54352341) (leaf 4489713)) (leaf 30238650343447)) (.fork (leaf 458543538941) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 50467438656)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 134704738771141) (leaf 4260209)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 54696447) (leaf 57072417)) (leaf 822024830477183337389646970892)) (.fork (leaf 1158785629363652716749034520660) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4391293)) (leaf 57731273482279)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 119311441666201)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4571561) (leaf 92919001325703)) (leaf 56138415)) (.fork (leaf 4587985) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4587991)) (leaf 37934560485379)) (.fork (.fork (leaf 4538769) (leaf 673482905652448238364382052364)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 140200686117023)) (leaf 105015105675311)) (.fork (.fork (leaf 50601672770) (leaf 931005867666333557036501762104)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 131404458745903)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 53330676293661) (leaf 443777786579)) (leaf 4506063))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4538765)) (leaf 4399639)) (.fork (leaf 141303956250817) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 38521659407)) (leaf 132507057627309)) (.fork (.fork (leaf 88521357598865) (leaf 1247920940039705221737177874552)) (leaf 4325655))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1049828770395719859609753681960)) (leaf 120407194820635)) (.fork (.fork (leaf 128106594902153) (leaf 4555257)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 140202699579599)) (leaf 99509627953173)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 54843921)) (leaf 4325717))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 127008827564131)) (leaf 4325755)) (.fork (leaf 4522457) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4260121)) (leaf 4538821)) (.fork (.fork (leaf 35738356211743) (leaf 649)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 460020114175) (leaf 57809787)) (leaf 69827243532351)) (.fork (.fork (leaf 69823216672815) (leaf 4243805)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 136905775440055)) (leaf 62129453998121)) (.fork (.fork (leaf 44535388905489) (leaf 69827109511223)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4456857) (leaf 66524279136309)) (leaf 99513654485013)) (.fork (leaf 140204578824383) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 226)) (leaf 55401045)) (.fork (.fork (leaf 58384665) (leaf 5021876)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4243787) (leaf 4374837)) (leaf 629)) (.fork (leaf 4325697) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 137997233135739)) (leaf 140204578857083)) (.fork (.fork (leaf 64328477483107) (leaf 1228113899115955198962762645616)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 4424185) (leaf 42334217674757)) (leaf 4210991)) (.fork (leaf 130) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 54319569)) (leaf 458812007165)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 96211495673871)) (leaf 4456945))) (.fork (.fork (.fork (leaf 467537224469) (leaf 70927023743041)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4374789) (leaf 458677773053)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1208304440340565946931072008296)) (leaf 135805189939383)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4260223)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57285435) (leaf 1257824460501553204927940493436)) (leaf 55958169)) (.fork (leaf 132505178595533) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 59930430972003)) (leaf 4227449)) (.fork (.fork (leaf 130307497500845) (leaf 48934106112023)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 470893077275) (leaf 124807791796355)) (leaf 130304007577645)) (.fork (leaf 99509359501333) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 4309323)) (leaf 114909770817677)) (.fork (.fork (leaf 4530727) (leaf 62129454243913)) (leaf 4424117))) (.fork (.fork (.fork (leaf 4440523) (leaf 4358445)) (leaf 4391261)) (.fork (leaf 48856629288) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 29140078338053)) (leaf 4342093)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 34636696870927)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4522401) (leaf 140203773255855)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 96214716899371) (leaf 47832447000599)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 693292364427837482149534138376)) (leaf 29140078370853)) (.fork (.fork (leaf 132506789404841) (leaf 4506057)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4374835)) (leaf 1148876064014398190837610709072)) (.fork (leaf 53959077) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 134702322327605)) (leaf 114912724033613)) (.fork (.fork (leaf 51407077454) (leaf 4473303)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 1163730740281207899548793618518)) (leaf 140200686117039)) (.fork (leaf 56630687948871) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 92919001391241)) (leaf 134702322458677)) (.fork (.fork (leaf 4276565) (leaf 4309321)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 136903762043093)) (leaf 4505997)) (.fork (leaf 4473315) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33da6beccf710fe33e26bdccf709fe33e26bcccf712d233e26bbccf70bba33e26baccf7042233e26b9ccf7080233e26b8ccf70f2a33e26b7ccf7079233e26b6ccf7104e1b326b5ccf709421b326b4c76d0115359e5348cf69acb1b6c67b4d63862233da6b0c76d164d357e3b680469abb1f0467c4d5b887a33e26acc04919f1355e5758cf89aab1d4c67c4d53871233e26a8ccf900620bf25e5cbcb19f1353e67c878b05f935365548cf89a971c6c67c4d49869a33e26a3c8cd19f1351629d8cf89a87055467c4d41935e33e269fc61919f134f61228cf89a7710ec67c4d3999ee1e6467c4d3799ee0f3467c4d35926633e2699ccf90b5e33da698ccf910a233da697ccf7099e33e2696ccf901d633da695ccf9157233da694ccf90e5233da693ccf906be33da692ccf915ea33da691ccf905920bf2690ccf9107e0bf25d1cba319f1347e67c82eb19ed347626e8cf89a3703d467c4d19958e33e268bc36d19f134564728cf89a271db410e4d11954e1c6407e4d0b8e2e167c2fb8819054226240c68923138212cc0424d0f918a0c3a677ccef0c0a0d2267dc89919f22f2c5e38cfa993f269439885b51a1a327c31184c91a1e33bc64f8c9b1a120df426d834907b6181416a815f033e342a687c33708520d22685c6f51a15343664d86711116342e5ea84329a1333ac58a8c0318020acc0e0877919e1341e6758b15056607043bc8cf49a0b1c74681c2471a0334046818b571611340e60e8c1f0aa62b243758385100134065ac8b0899ff0cdc21484c899fb1b045bb82f099f70a3c0344cf794de33da67cc6e319ef206c24a4cf599923334679c4b117fe20c2678c4b1198e20c2677ca9519db2864675cb15075133a61d785c699cf16542e34ce58386171a671ca1d0b8d338634c85c699bf0ad42e34cdd9056171a66dc4a70b8d336601e85c699af2b5c2e34cd58e82171a669c2730b8d33462e38a5903e9333e2e3830103e933362e384ef03e9332e2e3895703e933262e381fb03e9331e2e383f503e933162e384c710dd330e2e380e110dd33062e38ab110dd32fe2e3872110dd32f631a86cc9977097c3664cb98faa1b3265bc44f0d9932d602f86cc99672c043664cb1847a21ba657cae110dd32b647c886e9957299c4374ca98db221ba653c87910dd329627d886e994704444374ca18f5221ba64fc86f128e13aa64ec86f10c613aa64dc86f159a13aa64cc86f0e6e13aa64bc86f11d213aa64ac5c7042a040a649c5c7080e040a648c5c7002e040a647c5c71666040a646c86f10ea0fba645c86f09ea0fba644c86f02160fba643c86f12be0fba642ca870d99320e1ac86cc990323543664c7f8a861b3263ec1610d9931ee4dc86cc98f318943664c7784a21b3263ac7c90d9931ce22186cc98e301443664c6f88561b32636c6cd00760bf2635c6cd0abe0bf2634c6cd13b60bf2633c6cd04e20bf2632c6cd0fc60bf2631c4850205318604f810298bf29e40814c5d8de6040a62dc40d020531663d0810298af0f640814c559282040a629c4d902053146081836912a5313e081854f12a5313608189cb12a5312e081863712a53126081826112a5311e081845112a53116081806112a5310e0818b0312a53106081887b07dd30fe08184fd07dd30f6081896707dd30ee3c686cc98730ef43664c3792521b3261ac3ef0b4e040a619c3ef03ae040a618c3ef0d52040a617c11907dd30b64b883ee9857178c1f74c29966a0fba613c79d07dd30961e883ee984724dc1f74c2187de01640004c1f87de1d740004c1d87de0e440004c1b8a5e07d260cc23703e9305e56d81f4982b1d140fa4c1386f207d2608c07f03e9303e52e81f4981b0c1c0fa4c0b89e607d2604c1f51696171a603c1f50f66171a602c3e503e9300e0fa82f30b8d30060fa8ad10b8d2ffe0fa88ef0b8d2ff624682fc97f702ac17e4bf98e020bf25fbc32705f92fd644e82fc97e711a42754bf1810613aa5f7ca6309d52fb618684ea97d713dc2754be9821a13aa5f3c96109d52f962e984ea97c707942754be1948e13aa5efc6bf09d52f7617784ea97b7217c2754bd989d6273c4374bd789d618ec4374bd589d6124c4374bd383ea058c4a94bd183ea26ec4a94bcf83ea189c4a94bcd83ea094c4a94bcb964a0bf25e4c1a505f92f1e4fe82fc978b19e417e4bc3852e0bf25e0c80d05f92efe24482fc977b29f417e4bbb8df60bf25dcc32305f92ede44a82fc976b0bf403d86cc97670bf452d86cc97631b4417e4baf85fa0c0c3664bad85fa21cc3664bab85fa172c3664ba985fa07f43664ba785fa1ebc3664ba585fa03ec3664ba3897e0bf25d0ca3f12a52e7e35b8952973b0b844a94b9b90aa254a5ccc4d312a52e5e0778952972b2af44a94b938e5a254a5c8c44912a52e3e57c8952971b1d7c4a94b8b8726254a5c4c9531022040a5c3c9530152040a5c2c9531502040a5c1c6ff12a52e064a9812902052dfe4a985f302052df64a9802102052dee4a98b1b02052de64a983b302052dde4a9859b02052dd64a9855100012dce4a9817100012dc64a989cd00012dbe17e83810d992db60ca82fc96d727bc17e4b698cba0bf25b3c28705f92d963fa82fc96c711c417e4b61800202344a94b5f881e00025aec01b00012d6e000860707dd2d66000846107dd2d5e000807707dd2d560008a5507dd) (ReplayFast.packedGroup 6 0x20141b74e439c862532785cdbd190a15fc05282e50b722bbc784ce4100153c1e28e8de30d813c1601286d715f53ace5ea8eb29e07191417f4ecd839a3b32646c9a519a2188c64684c89cfb138473e83de9e0320d40a64eff882a0342646cccf191a2ffc41883491bca3bf621482b3066d3bee5fc8afd1ca93be64248afd11853bde6ad8b4c9deb149c2518695123633ca779cdc504b93bc640c812e9ddf0b943394eed867200246024eeb92ee16d2761c06d1d853ba667a84c90c46269276dc585191e3b6a773cdcd07e53b9636b8e449dc737345a64ee1965a039276fc5b104093b762b688769d9f376c7674ec398e235ac35d85f51d860132767c74b1d9d39e673c830e9db732546488c770d7604e424d83610e3e09347628a0300993b666ee88249daf1a1c450827e9d133a244d24ed592c621f42de4ed3819612c4675870a9c8b36843c18e449da31fdc6bf4ecf8d3638ca736c6870a2a1e141608085019a2c7c3f6892313122834736818d0c1a0c2c26880db1d89384e709849a9d9b0d1402d4ecb8c1a0fa406d4ec98a4e20c4763c91b094533d62c682b3066e1e4c21485270692128c34a891b19e93ace2858e570ce210cc64c8eb29d5f37a4338850b07b61cc426d85b506fa25dc75788089d8b14fc63681569ca7176c7294e5183da3942677ccef0d6134161558d049a0f341c1744e579cae1bd2761ce1905f133c62c68cf09d533aa44cc4ec195662cb41a44e1f9c3e1fcc3098c21061d3ac67588afa9d7f000c2a087b69d7b0c3c30987f29d7732fc66183769d730fa43064eb792163ad62a08002982f1e2460b822a9d670d244d284291d113ac626a8e4d14a13abe6658cd109620d244d286950f8e149c5968ab29cf3114c73c4ead924612ca742ce850fdd3aae2be88a09d5320c448d88289d1b29b46e38e8c9d4f03c4752c17507e13a8e6e58c409c3f387c6824ea18a061a241214e9f87d21cba74ec52719e3128c34a891b19e139166b68e449d3737143e94e2194c2388274cc3e914fd35866188d609d1b096c1bf8a329bd337a41a48cc9134a188c74684b09d2f21244614e9586621e3a749c18d010a15f416085150f0932366688c8d06913a462be85149c4335b46d489211c8939c63c28e709c5334147148d011c422182747c2df157d3a3634a84c90a4e1e4a745c7c710113a2626486229c3b38745244e879b2e267a742c8b90c3d38867088e2107bd38466b58e109d0737ec3dc4e8184b6371c60c8bef146539fe20a83249cfb05dc0358a1299f336e467c4e7b9b9e050a67bcac5160933e623b87fd19f2059c67b4d07967a0c7472bc19f1cae0b54677c03919de341c19b4e6d819a248c73689889cf31a1c0a685151cef1e1441a4e659cca1a3273ac78508a639ce34385149ce30b040424ced885233b40654e6f947a234a736c687141a14540c687851cd20b0418580849cd716c43b24e6995b235f43a14e6790ce23aa732c06b12c605dc43e85bd09c1398e270817700d5398620a81a0991b332c2588cff934a33ac67f86229c3f387c1554c41988232346498cc303fd397e08f8a449cbb292472dc81f01f218fc5854e59911616d272bc15f134939160448afb1c8a1fba72acddb0a11394e3618e51959e09a43b784991a09393e0c68085141a12cc4c489229c9b16c40fb4e4b9a4236dc6a18e49961a2fac3204e479b6e16ac6a186409c8b22e41b24e3d98ea30e464a8c8f1c7938c62188e309c870fa44db4e418a82056a71fc04d18da07aa706cc391c1938f639e861d1c0207aa71dcd6b03e138e61528e3792c6082443e89489c6b301c2314e3392ea2eac18d4e3187da04040378bef015938be2e18c2705f138b65b18dad074638ae0d98b95054538a655585a90a3a389e40f89631616044c31f8a4901f1389660e85529c47186c41e82f09c430aac70fcb0b0c7e03e45248e1d8226258a70dc8a9051a1a4c61c8d6d076a1cf470581f09bef37dc5a84e0b87e2382c0f54e199c1226da70bca3d108138560688e13882a0faa708cd8f129d383e349894e9c1b1cf40f54e0b947a083a704c3e916a1381e45c8aac9c0b105424d4e03947a0fea700caad11722d226ffc5b10bb137f61b28dfb917208d26fcc72f1bef0fa40084df596a20fa45a04df39556186a6f8cd030b5214740f34d0583ce26440ec8d049bdf12c41a48ceb1bdb0cdc2144deb9bca20c26f4c2b3066e10a426486231349379e29386950961379658a877899d733ac0e04ced99da03026f1c92b1a09340e06c8d029a0326c46804de181722a2a6efc7070659377645285189bb704cc4c54dd98bfa08b26ebc425005d37561dd89269ba716940e94dd1945e1a9a6e7c2c71071373625b80d49b972a9c38c4dc98696232a6e3c53902a5371621c80429b872b943a74dc1870623ea6dfc56f032d36f64f8865e9b770a2c3fd4db988ea024a6dbc11712d936d62f082129b67100c0094db196621e5a6d7c3cb126136b651d86b49b570b6c4274da98b5a33da6d3c1dd19ed369651a8cf69b471abc67b4da185a233da6cfc84719ed36763b686509b371db413e4d998eda119a6cbccf709221b326caccf7016a1b32642cc8519ed364e2fc8cf69b2308a467b4d8f884233da6c6c02b19ed362e5908cf69b131e1c67b4d87877233da6c2c92519ed360e2d08cf69b03073c67b4d7f8626)) (q (ReplayFast.packedGroup 6 0x417636f8d7ea0b711cc6bf5059933631ba82bc1e318a5415635e8c52a0a7290c6295051812e3fd2827c3171fe941364978ab2a097086c5224cf192460332682cb0b1a093d2e7a58cf09d8736dc7614c9f9bb6327a71fc643190636b46ed86bb017638fa782cdc31e093b966e18bd719763b92790cdb11e413d866ef8f609c5736b47154de59bb6379277bcdcd1ded41266e7899ca08f373c45b50459b9e182a821cdcd000941066e880eca07f3744429503d9bb62bba81dcddb0f8940e66ed8756a06f376c22050359bc20952819cdc70a3d40c66e388aaa05f371c4c9502d9b622a82815cdd105b940a66d98790a04f374455d5025976a2722811cdc91495408669b80d6a03f374433a501d9b5a243280dcdcf003940666dc89aca02f36e411f50159b721852809cddf0b0d40466e68562a01f377c435500d9b9a23d2805cdcd030940266e68376a00f36c405850059b9e25fa801cdcf082d40066e781249fff373c1104ffd9b86112a7fdcdc304b13fe66e1805a9fef370c3174ff596b614127f9cddf161d3fc65ec87ea9fdf375c15e4fed9bbe1b227f5cddf01fd3fa66d98b2a9fcf36cc4964fe59b660f127f1cdb102913f866d883429fbf37340fc4fdd9bbe0e827edcddf0ee53f666e180ac9faf370c2474fd59b862a127e9cdc3053d3f466e384c49f9f376c08e4fcd9bb6179a7e5cde108893f266f080529f8f37844de4fc59bc21f2a7e1cdc90d893f066d682a29f7f37242df4fbd9b861a0a7ddcdc3102d3ee66ed88869f6f2f5c4a24fb59b5a283a7d9cb8712713ec66d681b29f5f302445e4fad9b8e037a7d5cdc70d593ea66e38a329f4f371c1674fa59b8e21127d1cd6d01113e866e187ce9f3f376c0264f9d9b5a07aa7c6cd4f1f193e6e6478dd313e93a166de8e849f332f047244f5397963d4a684cdcd1a113cf66db8f3c9d9f0e547674e4b9782392a708cdb71c213aee6e68eba99f736f467d4e699b9a39a2792cddf1e4935a661e8d689a2734846894e359aa238d2679cddf19e53cee6d88f3a9f2f37344aa8d330b9138ce6ed8e329c5b2f247164f33976e16ac7994f2998f63ca27cacdc30b122b7c0564f939bb60e2a7c8c18d141a26227c7c5410d1d3e366de8069054e18f27c5cdd7113d3e266dc88c89f0f36e429a4f6b9cba1fcc3098f6a9c1f35ac6db828d1c1d3e161f488369f07107c1604f81931a2ee478f4f7f8ad226243eb88189c2f046c09181489e63371c09c4f519efa32040bd89211bb61b5c65d8bd71ea202947988d751e153d4665d8c8116de32147a88e171bb6326c7bf8b6b16113dfe4d98f7f186a37144ee88f1117205d430f83d5009a1aec42b4f7f9932334a70bcc990e3e10543248cd29ea32dbc6ed8cbb1ada323c64a8f511c2e2ab445c861f0ef601327becc811242376c65d8bd71b4a068c7984e258dd638945ab8b089e2b219c47584591e293dee0148f71865233ae0d88eb384c6341e68380f307b63acc19b8ceb0a163dc43384e539ca6258a7bcc3db09b539764b18e5d1be13dde3b38f7581663dce2fb8d0f8b3e3cb638b8f6d9eda11bc7964d0d83263dbe7b78d0d1bd2343a7b8cde906f93dbe6468d0c9edb10dc610830e9ed730841874f6996ae2c227b3cdb9065e27ca7b2cbb71b6e2e8c5188d3d0c813d8e6ef82f69ec3355c19085869ebf1b741f14f5d975e2eac0c080751a4239246978d129bd3300c6008de899fb2d645ab876906720a645c14de39b7227ca681cd0305e13d2e5eb8d211a623d2a742cd4f026a2ee41334f3182f63cc4742838a9c53377c2c38be70ee5387e610830f0c261fcc6d881e71c3e38a44fb83de9e573cac0f3851d0b52378c55586c11a022ddc430872305e137c60f38c4f189214746f88de319f93d6e22685089eb32ee46a7891f089a221c1338f0d9e1a1202728c1131ca13d5e6ef8d331a5e2c3a620cdcb12b231027aacc39196e320c39e81eb071639bc1074f53970a095a7a8cc8f192a2342791cadf1e453d3e5e98bcd17f216ec2bb4f4d95d2199a7a5c9451a5e081c689858f063d3d2654b87e517612e364e885570672129414c88e704ce01a45cb8b8d17053d1e32285569e8b155c32288e69e8736e43304f4191c62c1279fc81913113cf65d1826a99db33b41a44f3b8a6234bc3884f299b6e3ca270bcc6f11a2385c2944d0d8ce2142c1ed80f304c606c419480290d4226ac4628835061e1e1468685150b6a1a1c39884529bd337a47898dea9e73201422a4f378c260a12678cbd71b6e34845868179152e25e43d28d131a662512684c527179a2f446008c031a1233c438582fb0196355c0fc4e639cc61a3279acdc315f630a43174e499b6e2e8c7244f339b6e2e8c11d8d4b04d53cc66b686d7011137965fb8419023937b66848ded069133ce0378d31122533ae6678ccb056633ac6f28cf29e5f36b40a78885121939760898e5c9e5b394c4b14f2b9a0616a428e81e69e5323fc7084f2780ce24fc3394f2589ce35d45274f1f9b7a353c78f4f2390461422790c8bf0daa052278fc9731a8a18f278ec9ed10ed3c6e159870a9e33073448c8a509e2f0d845a38ca09e2b06dc5474c9f98e636f46428b41136e16e44478aee9ceb0fa44a64d0f86fa341c13181b1065200a435089ab1a1e20d464f8e749e27331c6668cff896233fc1a44f1196ae3a6a787c4551e1b) (q (ReplayFast.packedGroup 6 0x348c3228b431f6d473669286450f9a1d62743cc0702ea2a6c74351cb9a4a03dc4df8758a393349454486290eb1471e66285d1146e039a8e2ccc5082a132c07351c39a4a1c3c02a8758a383348c32687a51f6d46fe692864d088e1d628decc07117214ac74351bb998a22e442580e6a373348c0f98fb6a36f301c19e8e86a36b301c0618e86a367301c3868e86a04b23848124f619a9a3d827a7c82316d63d3a705cc7b1b6e364461c8d6b1b5a1d442ac89871c160be278ccd6b1b6e15cc78c4e4797462efc7234ed999823b628d8ccc11bba06f2644cdc11912072a8d7cba31b6e116a8d6cba31b6e1f728d5cdc1134d46a66df810ea34f36fc2ea4e9b97a63a6a779cbd31de546965e68dd31471468e6e98c8f0cc52dc66d78b7112b946866d78b710611467e6a78dbd0fb546766a78dbd00d1466e6a78dbd08ad46665d18db71619465e5d18db70c8146566a78dbd04cd464e6a78dbd0c79372e6e58c930b9946466de8c850b71463e6ec840aa31b375464884b8a31735ac6db894e9c7736dc71d51899ad636dc5284e2f9b6e35ac71751879b6e35ac17c4dc59b6e35ac2e14e0d990636b47064c8b9916371464a8856a30b322c6e28c9505c52dd66e58b7515a535865b785410bfe35828c1cb6f0ba204dc6b04d699a3e22e43f88d68a303347c4f58d68a2ff347c32c8d68a2fb2dbc4c78d60990f2dbc1188d609a232dd46884d9d9b7e321c6ce4d999b7e321c6cc4d9b9b7e321c6cd4f1197a63c428bdcbb5100a06b440a5179976a2a242bd8814a2ef2ed43268681102945d65da8a05102945ce5da829d102945c669c864502b2092a8b7cd390c9a26d41254fa397ae05d44f48fa2a2db2f5c2a086571f4545ae5eb83e905063e8a8b4cbd711721fbc7d1516797ae11b47d1516597ae06447d14d0d92c6082468686dd0f5939464b18e5104113d7e4b18d0d1ebd399e1ef8e6708b2160a682c3df1a0a03e431f4e9583ce3a543604f079e0e079a78acf1503cd458e0f38331077d3cde0f3851d0b513c0617888610d5614f2680c2f110c220f46804ee186923b844614efd9dfa0d227bcc349078e0d5a72bc43306fa395c7bc4e599cb210ca72fce5f08653dd61be85691eea2b140314d0f86fa142c7bc4cf799ee0df27bbcf7706d60df2755c18d04fe3acc7554f739ee60a840c64e91831a3acc7484ceb99d61c0c13f4ef184fe3bc46874f71861e1fb47b8841f1e013dee18780851ef628a40a64e53861e21dc79b8e529cef0c3c73b814ca2c300cc360515f8962032c34a88b29d533aa42584ec7819620c476388b29e373c6c0654d079a0e18e42b4515d8fae15a27c1c7ed010a3dc47c1515b8fda02147b68b1f096545663f68b1f01993cb679683b70fd93ab60428ead1ed933be4d288c319de188a745ce8b13493b764d2804f01413dbe7b78edc976320143258bb09a2720142868d12a2af201446f5155900a11aa8a9c80509014546402804aa29f201457f514d900a23b27f8c64503163fc269ac645080a34d28a5c6450242344a8a4c64504d9451e3228022a28b191457951438c8a1b1a8a0c6450ec544fe3228086a27b191415d513b8c8a09ea650c1750bae3282768c1751da131be0ba852918dd44e60ba8726a26f05d45a7513582ea2c42899c175141144c60ba86a2a25f15041068ca0a25b15040a08c6ea257150434251298a8224ea893c541007d44962a0838ca247150425d51218a82130288fc3e907fe32826bfc3e9011e35fa7fac3e90dd23fd288ec3e90749446e1f48934a2330fa456e511781ee25bc69a4b8381ee24245c14f5381ee0d8c7a9511581ee0c7c689511381ee2b2a888c0f70e75443e07b81c8a21b03dc1324c059512256c602510b9512277c5d84e359512159471a510995120a4a883ca8902f944165448734a2072a241b851018ba20a246bf50ff8ba222d46374c538ba216cc62950fd8ba211ec7fa50fb8ba222c287cc5d1145943de2e88af099a710543248cd2a1eb105442d8c52a1e710544418ff4a1e310542c550ef882a0862876c41503a943ae20a8106a1d3105452050e7882a1e027d7c70f06823eba872c70f0ca63fc27d9c70f07a63eca871c70f05322e0a870c70f1531437e38783c2a1bb1c3c4e350db8e1e1c5286cc70f08c9435e3878868a1ab1c3c2b850d38e1e17ba868c64d07f23012867c64d002a34d2866c64d0cfa2e0a865c64d04f238d2864c64d13863d4a863c64d12f2344a862c64d165d430e3268870a183193417a50bf8c9a1d5285ec64d02dd42ee3268a64a173218425e853c9c4b21845558d009e9b2b243998f4d1c4942de45c89dd19a542d645c800f194142ce45c8a6b1afd42c645c860918dd42be45c82e718a542b645c88fca15722e427850a99172077a853c8b90e91429615c8faea147031c7d750a1953e3eba84fc4a91f5d42765a98faea13723dc71a509993c638d284bc1871c6942563f38e34a1271eec71a509182123012847c201180942362e78c04a1170dec7f850898b8a3fc2843c3731a69421613a8bb0a10715745d85081966e3eca83fc4091f6541f64ec8fb2a0f705ac7a950798a923d4a83bc8db1ea541d63168f52a0e7191c7a9507194022e0a837c1a9170541b62bc8b82a0d7223468950698bd2344a833c0751a2541960c18cd2a0c70dd466950618ac2334a82fc9651941) (ReplayFast.packedGroup 6 0x1f645839105265a4322997d10520ed4cb6697919ca42b1acc5b68d311a5e485483b532b9a8a464a994c84d1a364322993cdf723154c9618a87d1019e3e9274ec58d0446247c74e53238446247c7765321864248e2904cbfd241147ae77e83b10be247aa98fcefd03460294958531d9dfa1be433b92b0a63722046f552db9ce64b6c67852c7a58e3b1298cccb5262f367c8de53159d362dd48a1d1430a994c4e4b5915ca623015c85c530f918e3ed2985c72517fa2c64985530d862a3f42985cd5321254bf697e8e36a5c32db49705309a46203148c9530792a2060472a82b723594c166a68fe2a607464c980ca1f20394bfe5b382af1f814bf67b28e7ca5f72eec97cc14f20394bde6d79014a5eb37243b88b2311023b5a979c0e917ee424a978cdc91d8938067008f9ca5df166420c929ca5db02940d1838f25594bae19f8bb0a5d305cc882870516461e2437087251dd94b9e5dc8d4523394b963d19190a5c732dc92e52e19a36213483952df8a8a3b8a96ecbcf179a08aa96dced70a4239c296ccd15254d4b5e1729036a5ab31cc1c782271beb46446fa92829d4f3a9c7d052d39a2e4b465b5928aa59f152c1c78f92a59b089c94152cba4de398a964c15d23bd4b1e38f8e0520613b2e7658e68a58b088c94e4c6f98de2102961cd2f20cd4b068038d7d1fd54afe2cc84191302478295ec7d11f9d4aee6658ccf1de94ae65fc8e54a56f13346ad9092a56b46745df8ed51cf94a8e56a8ccf19964a7c95152b3999e332c77e92b197fe37ba957ce9516ee48ba956ced31e362ffe5ff8deaa5572ca478090b916ee4582954cfc723214a9e5b692a5956a41ca951d2a31772466a951d29f15aa2ee409a919d1bd634c46978de701d241cc5d79092a5432ee44c6919aa53f17c41d8929d9bd6379a94dc1811e8e4a64473919c9bfb37f47fd52998b1a17c41d88e9ca52f32dc7615295801a484a949d1631daa398a948c3150fa23f42947cbbb251b053c7da528b8b76419a902cd252389326e64d9204a5132f5472c5287a05a4a1689e88e6a5070ac46e25281997602048b6527f9a9246ba789cf130ce137a66f4867097232f0c5e3926f1cf948465c89210a4fb36446e2527b9d7a387293cc57f232149de3388e8919ea25446598cef1e472ef479152759932498a939cb7b16fe3a546815271884e4652937cf6f1da949b66278cd2a4d7349466283e905ae039a934cccb20a5499e7f58e431f25499679b8f071c4a310c5398d02a4c71cc45ea8e571cb23234338526186a237aa92fcc770d763e7a92ec6bb2079496e14689f7217247a292ccead1e7e1cc467b84531ed639cc7384e4f9d2a340a749cf371e0e310c6814eb39d66082c3d38e929edb3db400685bb1c9d342e6858f6ca4af2a748d852559d7a394c58492551c3a396a92acf3716c649548f88b631a42353c23e8d1924ae1f6458391052192466c09a81452216304460252579a3211f45b18d211a9e40747e08a1f1176466c1b785551a262ec48648be318221dd48bd52559a06310c7838507131a053c8cd836f1e7240728f9d16323e5494e89e8fe31a6a0f9c92552519a86465a927d2351c21493679f8ef102963ab2925c41b235149266e89006a48f3ce4922d197248720b480e52419e724072906cd5b241948fe2808422a47b3e44756523b8dc2108a91ccd451fc548de70f856b246b43cc1f55233a03a20b4918cd43232d48be8b18e22a45b39cc67891592456484c7c8522b9ce633c48ac800d1f2148a68b08e22a43b458c90e522798e248966c88e2ea4473c1c79b8b771a054876680921d1c49488663a8d911c1d487e5ac8b08a43b2ddc74a4f779e823ddc79f8cf11ed5486e4d191b8a4332bf43a58fb8a42f2b545fe87250aea424c698919ca42b1acc71a521396d63474833521196da120a907c41921253bd62c68ef4a41b410c77b84e516e9482e70e8e5aa40b3a2c902520995aa16348898de71e36007c6a9909aa40f2f5472c520597aa397a6e5ccc31b95480e4609004a403442421f51ffa3f63a2a8fecc991d16397a8fdd1d1180630048268ec1199233347544f2395fa3c8a8fcd16316fe2dec8f951f7a1723c046219160a3eb2f4c5e691d922b147ce7128d0118863a528f8cb7f1e0e2dec6218f371a0547be6108ebca3db308485a51eba3d637ba8efcb7b1a062dfc6108e771d2a3d3632d8e64a3c72dfc7128e951842398c73b91e29897300c60091e19e363b4c8f5ccc71bd547568ea8e94970347945c08b7f16f647ac8f08b8116f6312c621824f0c423d347b791df1c45478639182d322c2388c8f451eba3ca2dfc5bd91eb23ca2ca45c08b7b1896310c0ae8f011e9947ae8f38e251ebe2e045bf8c4523d6398c76a8f6f01c63c548f08f4ca3d72dfc74a51e9983e3d328f3d1611a0147967af8f14a3c7196c76a51e1a2c242e28efce6522c547767cb8e90a3b736248c551d9833a2ebc4fd51d78dee130c67951d5a2c6310c71151d38dee2f345e785fb0e0a0cac883914f19e62fbc7de51d1980630042c68e9ca39f2dfc5c08f4d1d2a37ca758cdc31ad63ac2718cdc31c613c7e3348dad178a3c7c787890c9d87376c7614e459b862f5c7224e2197ae32cc7104e1b9b5a36dc70d4fb79a9e36f4213863c9e47376c5fc8f229e17376c63b8f0a9d9b15cc6e18ecc9c7b36b465b8e3c9a47)))) (q (q (ReplayFast.packedGroup 6 0x4f649c98a7b1e76250c7ba93dd1b0237ec9ed8959202232fc6b88da71f1242dc77f90f9017e0f744078cdf20354f763dc84b50f6237149ca90151ae2331424f8fc327b94fae68b93d11ca236041d382a5218e36fc85d8c731ed64ddc67b93eb1b020e9c1528dbf18e63dac60f8d4923323c848168dd7130a2f7c6e88a5f1b5e49648d48f751b9a23047fe84d506ca237476f90f9215639fc8769397232240546e5920319b646329f5d3931ad6476c3dc83eb1d6a42a470390ab1bf63bfc9d993eb1dfe0e9c6df8f6b183a4dd49ea8f3b1b5e250c80a93971eea127c6458f17197609229f5d259246e3dcc53d8f3b1b5e250c9ca8f751ae24f5a9f4cf071c3a396a826c693187231d42ac86651f3a00441078e091c16413471d53e79fc640b452f8b70a09b07342fa80251942332466691fd1bd641346f3915f1d521e4c56a8e97024e46529f2d103144a3f8a9f1d259249a15cc91a91daa7c300648bb53d38f7e4f4c12453df922a3f02920cbbb1eca465c5b8882d2482193a9eec9a127ad4f6e6fd8d811d76402c6b88da71f1242dc77f90f9017e0f74407900319bf337c8c84fc3a24244bc65d83b50f7e092435c8fc2a7b335248cc89851e414f5e805895920214f566df8cf71ba2048c7b9900b1cd235c475189a91f114f4e2c28c8aa7a334fc2db902ca79f2d8c78f8f071c3a396a78fc14f131a3c7a9e6cd491eca16dc8818a2520594f2e9e38f74a79325cc2db9286a78f15644608f9d1fea0042942cd451f024a1479052879a8a4a1c8c953b1a50a48e29c7d38f27764efc9d88ebd24164eb41aa9378a78b350c5db8f651e8a3eda9e1cde7003e3c6a9e0ccbb0dae3e8a9dfcebd27574eac71253b1a71e4eec9c78ebd27621c8c905513f97c630441ad8775235244fc8ba53bd96ca2eec48a8fc0a7772ddc75e93a0a77316ac02091aca76f1d349ca53b59a3a48da9d8d3b11d7a394c9ba8b0916c64ed46389393273a141c7838e1d1cb54ed69058c3b1ac62c245b18d2116b24ddc92c81991ed633dc6a78f69177630749da85071e0e387472d53b5a73a4ed49c987690fb22c1c79c8d8f0d26437486f910527463bcc9cc87b907d63ad472890a91c0e242c3a6900718b2342c57b8d1d1eea431c6df906f029e4e5c7788c8b012209247628bb51b92442c19f8fa4a76b2c245b192fb1e0e387472d51bb9a4a46ea9d9ccbf198a416a9a0ccb726814e5e0a582a921e5482e9059384a7633af47b5937526ee33dc7298ebd27622c245b1939d0a0e4e829d8d39313ee1a4c6388e111d6a31c43498d8f1d7a3dac60f8c1d12160b0c18289a120a627dc7088d95187635ac3dc891507d6439c7528e091ac62c245b18bbb1b6631647e087d900ca44148a093991ca21d349d885910ed6143c8589397197a40646629064a7631d349ca9015198a1d344fb8e1107d6439c7528e090f7235ac48a9397075642c465d8cbd216a2a4c83253af9c4e4e129d6cdf32757482c79b53a998e24e9e4fb93a58d2638429d1c9f71c214e867138f06a7273874682538d87c2419a9cbd0071b8641449cb8b09200e41446e88dc1154603247e98ea31b7e0f847b99011197e36a485a539799622a74644538f9d7a4e3c9cb8e1d1cb64e343109392a72f310c9c291f71cb548de1f090c6a73f32dc1cf8f92a6e7231c9b953939d7a2d947b5937719ee4dd4729847d2726394c23e8b65273e394c75e8e1d1a0a31c423e8bbb161215ac24b869313ee48dc70f87b907d63ad477f890b272e4e64728839d1bf642ac68c8d8f16ca3e2480a8d711ade401c54e8ea3122a3f0458390c9218e374c6df83e120223dca9c9d2591d7a4e7c70e8d0518e22b9c5dd856b092e1a4c91b8345249a4e4c4638e51203a3c3c9cc539f96124e765dd9233143e031480e92511e8e01929cdc1c71d914e6669d8fb6a72f2d945dd836f1e7224547e05395874e3e228fecbd523f948ce5b18d431776464c1b7914d1e7248ca9c9cae718e2384475a890b07d63bfc3dc8d8f073a3e246b88d6f198a401c85a8a8302564e4665d9168a71f3af49bd8e1d1cb6093c9c6cf371c494e2e67a82fb0f263b8c77b8d571da633246765389868a43ca9c3c1c71bd54e1679b8d02a707464c9c0c7bd23294dfe7708edca6fb31d469b8d431c1e39f29bdcebd26f237cc70e8e5b1e6d4de690f91e8a6ef389c8f853758e62114c7398f2d22b23cfc7b58cf723e2396c75e8e1ca3ef3af470e51e5a3ca2ca45bf8b7b23ed4dce1998fb0a60f06043f08bbb260e46b45d79371905a3ec2909c00d24254dbe76b936d918e3ec29b5ceb5230d4da65fd91b8a6cf0d6c8395365974606048418233232d4d8e6b78f88a6c316346f28e331bce16646638ec8a6bf23fc8c3535d895628949a191091f9d4d6e3928d531632432a9acd153212d4d5e5468fb2a4d740549355355976e184479e53539f2233c29a8cb6b21054d3e6a49196a69b033c3fc816d1fa14d2e86f8bbb0fa24cd46f288811dd94d260518fe2a68f29ec7f153459a2641e29a1c59908323bb29a0c17b0bea3e4a99fc599089a3f3a99ed1090fb14cee5e68bd305294ce66968d2b21054cde6968135028a3d246088eeca66b231c3e88fa4a66738647c952cd98ee396c69b8d471a76350c78d8e37259a39f2998cb6d177246748cd8d311a5e04d47a990751dda426e5fe909aa65b) (q (ReplayFast.packedGroup 6 0x418a94bcd8918e6464462c8de1252e30ec6238b6317763ce46898fc11b7e1dd492393d2a52f0cac016877515224a5c77053fb9ce22eec5b18bcd179e29ec9ff53fda4e650047388b63179a2f3c53d93fea7b31cc42298e731cee196c9c78cf11e7e4f6467b84531ce639dc32d8ed51cc647c473e8db327f9436e78e8d4f1a8a2ee486d8c49189e340c76a8e63245e3a549bc8b631e3d436e67b8b7f18023b5473191d526f219a45b194031fc640b452f94071f82407450f8597105a22ec99588c702e60dbc2aa88e721b2436c8aa8d1317624fec5b891ab17c645dc9298b390dca4392a03cbb90ed21f6486c91051f6e2dc2a02cbb926071f8456a9302a8072ee4512869d220a3ce49814f058ae63c1476691eca8031a4c24b8bbb17a62f3c639857327d60fac62e939721e63b5c6e088c7203a1da486f89c51f594ffe48a8fc104564fde88680b6a48332f482c5297a52e3b5a923ccb71dc1473e6c48c731a2e36c479f873108a633dc6248c4f191e324c6f88d031cb63b54731922f1d2a4de49f48b630bca2c1c03290c70d2644f46df93d11c6e38e49f08e091f0a3ae48ed93eb184a49649ca92371ae235bc8088f90a3ab47546f953fda7fa35245db8d1708a6473c621922f26f22d8c9238a7b1fc5473e6a48bb71a2e39cc8ef8c45239e2d8c53d92471fc54ff66a48bb716fe4ff4621922f26f22d8c9238b631a92345c5aa902d1fc6297c920817921764fdc86353fd9a922edc5bf84531ce6477c62291cf16c6491c5b18d491a2e2d548168fe314be49040bc90bb27ee431a9fdcb631f82106c86353f99a922edc0c08e48a48f289434e9103248d4fde0918bd523514f6668b8db119e23cfc2298e731892313c6488c931be2340c76a8e631cfa3a549178bb71a924de49f48b630bca1f6458380652206431c89e93d91e4240b47388dd114be36bc9f0915d1d32480a9fad37719ee389c6f853f3a27a48e29f8cc751c1e38244cb9028a08336cc7f153e1932e3fa2948c70925214fa65dd8b63029e179480e52f997762d8c97c538fa71e4f849f45309987215643a893271f3a35cc6ba8b491bf6402a9e5ca731a2a29ec91c5327987215643a893271f394fbe5dc8d45250e40b40628a252206465a80dc7e104de419c7e0841b1fc54fae6c493eaa7c34dd475e8e1d1cb63cdc6f993e126f24eec24b8b0916d2348468a8bcb16f63dac80d815d1ca635145398bb927de2ee41468693187231d42ac8f9d002238247078d831ca2109c9438daf167e4f2a9f7d25914f648e4512869d105e441468990c919f6464c3d380e922ee4fba80dcebd1c3a396c79b8df327c24de49dd8c1d092e2c2468a8b7b26ea34145db8d4920363af470e8e5b1e6e37cc9f0937902ba4eea80dce5314e64f14728839d086a0e9c80d925914f648e45129103220a4c229f7c1451e91406e61c8c750ab219947ce87ab1692398487490ef27124e5c7038c8b16f2319c65d8cb70ce642d4666918e96f32da44d9861d1b7e374c9a2538996264e226fccdf91ff53f0e4178fe2a7c33af49dd8b091c3a3dac66f8d0527c234dc6a28d3f1ca6394421a869318e22eec376849716d22dec67b8fc3086a06d424b8b7b19ee34545b48b07218e36fc37690c91ba62eec5e58d2116f21da486e8ef300ca44f43ec910921b21a4c6388b5516ee2dec6d8835b01d23dcc80d8597118e22ec9f1910b1b8624543d38a7b22ee3cec5b88dcf27de002c3d18b411d6a42ac6fd8f85223638bc75190151cd205fc82053efa32237847198dd71c5e1ee41f58e4d215637ec77f879b1d46405473489d72081406e032913d0ed243645aa901b14f63cec5b890e121ae3444776818f022a0b34823501ba1be1a4c63893e31522406a7e1d01d1f82231c48a93e2a7c33af470e8b0919be34145dd86ed16d234845aa93bb1ed62dec67b8d1517964f8424b8c5d1f854f8672992551b9640747e08a1f11764cac1b785551762344c8648be318224f8280dceed1102406a9f6cb1d1c5e4d1e72691649b971f649ed910527313f0e3498c7117761bb45b48b7b1f86231c9f18dcb1a2a4d1c0324dcb922a3f027e1c69318e22eec3768b691a2a2de45bd901d0ed22c1c03290dd21be432489e8ef31fc603a40698a7b04823bb480d93e2a68f44f49a3501b82da3e9266fcbbb0dda2da46908d151796352466f8f6502f2440c85d90c9218e1f64512901d277a3f8c45d894b20363d2266fcd4917761bb45b48b551a2a2ddc9ed901d105a465c4e8910321b228949f3501b97c646a29edcd1516ee1da403290d9227a4f9a9f4cebd27d14fae9f591daa7bb462c9f5c34f1b894f3e70c8dc4a7d34fa46218d031e6e47dc72d53e9a71e482c9d68b0927d24f3c5848d1726ea482c61d8d9527d64f745dc8d451f020dbc8a68e48a7bb3c1c70e8e5aa7d74e4c6d98c5918aa4fac14686931ad62ee44548c751ed64ddc67b8c1d26ea263494293c9250e297c7288daf1eea360c9e38e0f24b21ee41f58eb5112242a470390f327663dcc55184ad19163c5c65d808104914fae7838e1d1cb54f3e72980e324154fa69bc93e9279e394c6398b631776345c9ba8c3b1b2a3dac9bb8cf70bca4bec3ec8b0700ca440c863913d1b7e4f4472882a5074e360462c8c5527d630a461293dd0bca2d8c97d87d9220615cc9c98d491f314f7692c92371ee6) (ReplayFast.packedGroup 6 0x43b68768e7f15c6230480293971ffe318c672918ca2ef35bc80351aba78a1ef47a2cbb7084e3d947a29194a48f0d541279272a10347ec76391fd1ef14f1e75a890b200d4fbe20d9066a807374479f8453075a17b48ae8f9115c63ae66b29006a09b3b547318b789d873b5c770919719763b0c73e510f9cfa31c47e3c693231548de7708ed70ed2437c99a4b798e4618849394e6d9cee501478e86210e46477a920ce770cb5436e6d9873126ea4e3c6788f3f27ea436c9208b7b19ee39b42298e731cee196c76a88a91be2396c6688ccf199632546478c3918ea2de492c92371a6e35146a48d3f1e3a39f471b8e390d260a347078e3d07d639347048ab700222d047ce91911b921dc46f08fc71dae47b46d789a91e764574887896b016e2c8a91bcdf1192a324c6478b69187231d468b8f3f1e823f8c1378a250d3a20bc8818d13246e36fc3d38f91209a397c65d8da904920b2c06d8e4d1d7245ac8088dd71ae6383c9428e7ca7e33a7c7628e3b14063c129e4cdf31b9e2dec5bb8ed519ee398c6278e94a3db3bfc80a833523d94a165db9198a09b332c6678ef519a23b0474551eda1ce3bfc8799015196232225bcc8a916d230e463a8d170ab219947ce87ab1692381c5bc8ec5197636fc8f690c7271220bc6d78f3a9cdb334464a8c931922323c53d8e6ca48336cc9ba90db18ea1cc42298e731cee196c68b938f19e23cfc9fa8f412096490478e8d45177241349428bb91a8a345c6d88c49189e37c46818e5b1daa398c74a8f81131a0dbc9e4914d1c6e39249f8528599ee47c476a8e5b115229ec91c929704de289473e91fb23a2441414691fd1f6e467471b8d831c1e38240088e0d1dba2264770504d8e62114c7398e77271e33c479f93f524823c745dc8d4521b6196c68b8f4126ea39c48268c49189e323c6488c93192a33446818ed51cc639b49428e94a09b33dc6008c0323e23b5472d904d1cfa500c33288a9187231d49e293ef1c6e36bc52f83a7278e4572a01d23928062892954ccbb01021efa8afc665187226a49e34ec78b1a300c6008ec7198e457a800ccbb2169373e74c8cf716fe3b5473191d49d333124732922ea7e339f46c193f0a807440c724504d8ab231d44548c390cca3e740088e091772413470784271b0638da920d0db0e62114c739924102ba038c8ef5241990a4dd486d8c3918ea1cc42298e731cee196c68b938f19e23cfc67b8c49189e323c6488c951996333c6688df11a06396c76a8e6311523a5492088a908a639cc73b865b1daa37c46688ccf199632546498c91191e321461c8c751a2e33c479f8dd11cda104c448915d1f22500c9e68e7d1ad63624349828d23163a6471e87b907d600445a088d91bf6373c73f8f9d1cd212b453a900120b2148c2c892a8a48349044548ed51cb630e463a8f3f08a619942ac8f9d0f562d240088e051c0e382430e8cbb23da2c4c1a2938923b640c46d78e7d1dae3cec5db8d49279a033c512913d1c6e440c4d4919722ba03148405241a4b2490468b8bb71a923c8451291031c91490673e8d6b1b121a4c146918b1c7a1ee41f58e4d1c123bfc55b801116823e746e487711dae4904067894301220a0479d84ab21be3ecc0e28fd0a48345749208b5d248e16448588cbb17b247b2923c0cf1dfe46447e393fd09561a748a78fd31b8243cc6d789a91c6e229c18a8fb2a48337ec6f88e5b19a2333c6658c93191e32149208591216232ec5ec91eca48346447e38d1727fa1a744178d13246e36fc7c889ff1cd14a5e68b8bb71a923f8c51291031c914fee36b8ffaa5e31a4c9f553fda7a23cec71b8daf066a4052840c0912101500e4548df11cb6333c6658c93192231d471b8e39074e36044d494031b9e12d43d186fd0a8e40548c89005066a30a471e8fc69b9f33446498c8f1bf642d40408e68a80726a4256849f200a4054898848a9cdb37444548c3918ea33c479f84531ce639c433285591f3a39b43d58b490022247473f8e071d3e457430e88c1197640047fc8cad23d9436e39884531ce639dc32d8d1716aa4e3c6788f3f27ea4dd486d8b7b16ee2da476a8cf71cc6313c6478c911926325474a8df326f21bb45dd94030e62114c7398e770cb6436c76a938f19e23cfc5bd8cf71be22ddc7318c4f1d2a37cc9bc8cdf1cfa31c434986ed1cb633446678c931922323c5b48b851a2e2d546d88d891b9e31c43498db127d638249f04dcfa4b2373c6388693170a36c46788f3f1ba2104c8ae8e9927c1373e9ec8fe31e7634fc6d78e371c724f847048f851d7244747179395202a35c46b78cad223e329c58e901123623e446e7923727f9500e78e8d451b96500c80e8fe3205a287c4638dd11b5e297c9958ed722ba0dbc551900525e2448405353fd8fd22dc29ecc69d1e724ef274cce091d32476c6148c2520094bc65dd8f391a263f046df92f0a1b71cc42298e731cee196c68b8d2116aa4e3c6788f3f27ea436c39884531ce639dc32d938f19e24dd49ec91cf16fe3b5473191d526f236cc5b18bbb08a639cc73b865b1daa398c67893fd1ce633c49fd869316c62eec6398d170ae64fac3dc83eb1c9a38248548e0709aa4a5c3f0826f20ce3f0480e8dbf1b92231c76b814b272e3fec6d78dd11e754a5e79f8f4120963b745a08c3b179a2f3c5c48d6b18e632148fd91d123fa4a5c2bf85912482))) (q (ReplayFast.packedGroup 6 0x3d140c08f649e8b1ffc4548e3d171233446678ccb19e23cfc7a0904b1dea3b747708f651e8a4c8c4e84f0d9dea254497785891e192e3677a89510eea4bbc786cafd1c65508669e9420a8370d5412791dea66b37240bd85851d2e4cd476b4f278d163c9a7a5c1811c9548cea0c9232a84328c479e52f598e21a4c70887b91c0e334464a8c8f1d8a1b5c5ec90b4a84733949c78cf11e7e1cc42298e731cee196c76a8b091be2396c5c48cd1192a324c64790db27ea4dd4a118c7518721ffc45492f503022b5408082d31e3a2ee4a108bb91a8648c40628db32325508673e86931c224c9c3dc83eb1c123ad46d992591c0e37ec77f801112164e647ce8e371b921d348798dc128063f4c6df83e104923e4465d8d65202242d46b89420a5eb3cfc32d8ed527ea0b4c78e8db31e7e3d046688ccb199e3bd43ff88a91c7a412c76e8ee11ef230e463a8b5916ae37c45c4873108a64bd46a78f3f1e8233446658ccf1dea38f48258edd1dc22ef47608e8b187231d45ac8b57171232546478d431e96350c5de8b8911324674786941a9e973e745a48e071d8a18746df8bb51976397c2998f4b233227449918b8ca5eb39f43498e11264e382475a92f4a84733949c78cf11e7e3124627873108a639cc73b865b27923b547318b0921b64fd49bc9423271e33c479f873108a639cc6728b091892313c73b865b27924de476a8e63192a323c86d937518e64c4c4fb86931c221ee4703918d1b66505a8c6ccf11b663cfc7a0904b1dba332c6678ef518e627dc3498e111c9a13541f58e050f722d8c5dd8b8919a23254648873108a6463492c93ff1e7e3d046658ccf1dea33447608e8b18e627dc3498e111d6a242c3dc8dfb16c6324c647873108a62c1c03293b522823e446b29403284a36fc3d390111b52397aa12c9151faa2fa47e953ffa03a3f049b98dab1b920e8c76b94111dc14c4e6728df11cb6333c665938f19e23cfc86d873108a639cc5848e770cb64f2476a93791cc639f49898ef503023d9471b874d074e36cc3f08b631776313c6248cf11ce64be480e8fc11d2a37249ff8d02a62733949c7873108a639cc73b865b21b64dd46d99312a8473c74a0c937916c63b546f88c4f18924e7473e8c7113ee1a4c7088e09132e3f92a10ccb12031507e14783191c9d4bd692c801112163e742c4889928061dc476b87d1283a0d9c01b87051de64c943c492f520da03a4754541da2122b7c719541b8e62114c6e487710ab23b5c92c87d1095e38caa0cc50708fa393aa0bc7e116c62eec97c8fc11d2a37246818ec51a3250566df9066a827221440190cca8231aec798540f996e503626b8f9ea58f35940a788a7246e401c0d3915d040614047d952379b5e2b8c7d9850122b9463679f8f411996333c77a8cd11d823a2c7038b6316b22d5c5c48c95191e1cc4229918d1d8a3c146df86d70616374472f8f911aba34748638d1320d22c1c36792f91dc60d6c871537397764dca9b7cbbb1b9216149b7531396c62eec5ac8b57171232546488c8f19e21cc42298e7326262d8c5dd8b892816407491b882d02f218448d653139ce246349898d3d1eca491492989d125f240748718dab118e346476b90c7029636fc96353139be2396c71b83a70e9a38e45b18bbb0e62114c0cc918d21ca40740cc83a70e9a2d8c5dd8c73192a323c79f8453160e443405b92531a5e431c6df8ec505961c7c76f90f91cd64e5c8c893b71dae37846b78a91200e374457b931316454ffe68c93ff1ce20664872540b8fb2440ca04c5ab0c2246b2872cc95192236ac4638ed7029643f40dc9030a4a71f648818e48a31b2d8c5dd8b571712334479f8f4120961cc42298dc902f616147e08ed70ed21f6486e91091dba3bcc9a58ee0a21f2214826c8031c9d33966728b08a1b72c2439884531ce6436c6728e771892313c8264c6f98de18727fdc11b013248a2761d16114e6388a763ccbd21614b2607192c8a2eb3534736cfe314be40b2826c65b1cca48729ffcb6317761f840c090671f824074112882d235948de5b18b5916ae4bec9de90cca48b2eec0bc8b07248933969c78cf11e7e1cc42298e731cee196c9e490db27ea4dd467b84531ce639dc32d8ed51cc647e467284531ce639dc32d8ed51cc647e4678923727fe114c7398e770cb63b5473191f91b66114c7398e770cb62d8c8268f1d1daa47c49ce8e7d1b1e31c44fb869323163ad44859402a7ff2d8c5dd8bcd179e114c7398e770cb6413478e857527fd48de2298e731cee196c76a8e6323f233c47388db316c639cc73b865b1daa47c491b8dd113821cac7c88e6d1a3a2d8c5dd8c01179a2f446908d311a563f7c52b86cf1e063ce46898fc1203a082c3ba88bb22ea442a736ce6d1b1e362c73e939d1e3939b60cc8b631ce639dc32d8ed51e7e3d048258e6d1dba3cfc7a091fb23fa47fc68e8d0916c62eec8f88bcd17a23de47638d571fbe295c36791031e72344c7e0901d04162a443ba882d1d86397a91bce731cee196c76a8e6303322d8c5dd91f1246e1f847368fc1203a34dc6978dc9118e419c76b8dbf02963fec26a8e4d16f23c746a1910ea46f3cfc7a091fb23fa474432d8ed51cc606645b18bbb23e22f4c5e7904b1dba2de478e939d1cfa363c638869323161ee472684d51e0a37240bd8585246e3f02672d24726f14e0621393811f6d) (q (ReplayFast.packedGroup 6 0x46fc9e890e2a37f35ac6b38d211b2a2d6472891bf1b0606fc86793dd1a721ee4a158dfb012a402a6e5cf811c4e3c1a67ec36f229a3922a17cb09285e33f46788f3f0e62114c7398e770cb64f249bc8f0f177634649c78b6d1b960abc2dd90c7160e36cc7e04dcb96ee3c1c6d9873108a639cc738819917762dec6788f3f19ee334464a8c931922323c73b865b1daa396c68c938f16da372c5dd873108a639cc738819919e23cfc9fa8b7b19ee196c5b690e50e62114c5dd8b7b19e23cfc67b8c93191e2db450a8fc10fb22c1c881943d1eca44c471b50e59e3a350c9e28e370e9a0e9ca208fc1203a37248724dcb9cfa1a4c6388d8f1c223c641f589a11c0a372c583936d1f82407476b8dc91b56511267ed3bb285d4b1e6f08788a88b052c8184dcba87a431c7c88dbf138239a2a20cd1916da2dec58394410d664322787cf3f0e62114c7398e770cb64f249bc8bbb1daa398c68c938f16da2e145bd921d0dda3c3c9c78b771e7e1cc42298e731cee196c9e493791daa398c5c2921d17761bb45bd8cf71e0e514473e869327ea34645aa8b6d0ae6372c638869328b9372e78e8d451b963f0480e8dc9143e43946d792869e1f496497fc5bb25fe452c032543182f23922a2ed3eb1c124f829a2cd1916da4d147e08b07218e22248645451977634646908b6d17961bb46a494511a922d543ec93db22063d92a28d01d105a22ec8cb9085a10a473e8638178a68b34645b6821716764d12a17cb09285e33c479f873108a639cc73b865b27924de48e7938f16d62eeca2882af28c22c1ca2d545197762dfc39884531ce639dc32d8ed51cc63a548ef94511c4a4e3ca2b945ca39f50bc6788f3f0e62114c7398e770cb64e3c67b8c491a063b547318e95239e33c479f8cf719963bd46788f3f0e62114c7398e770cb64f249bc938f16d62eec7978cf11e7e1cc42298e731cee196c9e49379177633dc7a08cd11d823a2c8258edd1daa398c6f88e5b1926323c624938f16d64fd43b487d9160e0194882943d1f2250c4583943d0fb2440c0328bbb0cb62dac7878f651e3a38dc89885bb288a3922a18ce7d28623cfc67b873108a639cc73b865b279245049bc938f258e49642dd82af18f227dc6c787310d264e8c75a890b28063f545f48fd2a8633c74a0c898d233650c49cc93231a5e38dc77090c7037e31f46df85bb07fa4e8c7388e5f1c9a17d46d48cfca39f33c479f8cf71892340c32d8ed51cc63a5490e8cf11e7e196c9e4937919ee3b546f88b6b27ea2eec78f93e91e3a1f6488193ab239e39f2a30c5bb17a62f345b590bf1d4227eaa2fd15106dd51765b5945aa6ff412c40389fb17f22fec6e48e5f1c424dfaa2dcdb3142a3f02a2cd43d02f2391aa2bccf11e7e1cc42298e731cee196c76a91f1271e4fd43ec8b07220a515c73e94591e3a50f46c78e731ce206645dd8d6323e2396c6788f91138236cc9cc8e370e9a06fc803890b1d6a31c470854598e62114c7398e770cb63b547318b78a8af1f64881865b1daa398c5bc8e471e3951466788f3f1e8247ec8fe873108a639cc73b865b1daa47fc8f88c0318024e3c5dd94511b664e3c5b58bbb142a3f02a2ad39927cd514e7b293e6a8a3345c5b58cf11e7e3d048258e730fb22c1c881943d218e3e446df85bb07fa359c7388e5f1b524eac76e8e7d1ef2009475480951972513e7d186d3028e50a2a26cecd1c9a38baa25c3b10be23bb2a24d15d15c6480aa23c501143608aa67eccb322c94b1e63c89f71b1e35946f88e5b19a21cc44e08f191216401c6d9874d258e38daa22cd2f229544c63a68d8b19e23e446b28e731ce206644e09007035e0e646fd9131201235c471c93b6a7573524724542fa85e2c249d58ebd1ed64de49c794391ca64ddc67b943b2726363c4fb869318e2462c75a890b287e4964a2285bb16d61f645839105218e34bca188cfca88b50cc7838e1d1cb53b3626a8ff91d9a510e012905e9e333ad478c8e2f004a44baa20c7690fb244147c68eec97432e849d0543f9776482c6b1943f28663c1c70e8e5aa87f370c3ec8b07220a50f468590071b661d349cc8e50a87b2dac0068d1d218d50ee7878f071c3a396a9b6cbbb02764db2a1cc723241550de5ac8b571eca274488190e30fb24be2a1acd4f16d634845fc88991e9215548cd4ec78f723b1ca1554338a0e4be2a18cbbb131a141c8c94f0f9a862eec4c6850723263c3c97c542f9d7a4eb29d5cebd27564ffc9bc942f1cb63af470e542f9ed63af49bb8cf71a2e4e3c5b58f07270a4fa42f28f1f1b2a2c1c0328e53218e44f46398dbf0b7600349e892591ee639446b383a7054a3604a1293931ad64bc43dc83eb1c123ad462c90ab1bf63bfc5a093b327aa464485b8f3b19aa250c805867b1ee950b62dd8d12a857382475a93b320c950a680590110cf63a8aa13cebd1c3942165dd8fc1203a0f5c41690851e8e465aa12d3e90fb2440c6a48f98a7ff3af49d64f458fc22db47a2518da3624052989c7e11a322db43768bbb20ce3d16839893d1f8148ce5b382af1c55508e5fe908299cb39bc7cf5375a03a2e848c94c41803e4a72875cb491bf61eac87590111882402a86dcd891c5d4e3e9c78cf11e7e436c9fa93750e62114c7398ce51892313c6f88e5b161239dc32d93c91daa398ca118d371b1e362c6c28e7d1e3a38dc213923326f2) (ReplayFast.packedGroup 6 0x44543e1546f9b6651bc6788f3f27ea3d04825873108a639cc73b865b285e4e3ca3d8caf0ffe0b4c1aa941b1e3a4e146818cf71772332c6688ef51daa398c76e8e951ef2263465592a128e23cfc39884531ce6506c67b8cd11e82412c76e938f1b6639dc9fa82d31e3a2634950836f22a650d47708ec11d16196c76a8e5b1d6e1cc42298e731cee3cfc9fa82d31e3a36cc950836f22a645340b990d522262634a0d8cf71e82412c76e8cd11d823a2c5dc865b271e350c6bf8ee1247e36d41d38f3d1c6e2f9c5f28cf91bc62e7c6948faf28913ade91f86931cf951c692c849d28e24ba473e86931b1e3adc7944cafa85e51ec4548db328de33c479f93f51e82412c39884531ce639dc32d938f16d632bc6008c0323e247ec8e891df2592478c76a8edd23fa30dc62c8f1d1a2e3de46a28ea9210239f41468693267639c453d849d28c23f0a657d42f28f631d4a378cf11e7e4fd47a0904b0e62114c7398e770cb64e3c67b8c49199633446f88d031dea3b547318e95243a32bc6788f3f19ee3d048258edd0e62114c7398e770cb63b546f88e5b19963bd466888a918ea36cc9c793cd177a2edc7708e7d051a1a4c6c491db1c1200445a094731f3a3194636947ca79b33c479f8cf70e62114c7398e770cb63b546f88e5b19963bd46498c91115231d46d9938f279a33c479f8cf7190a3d048258edd1daa37c472d8ccb1dea33446498c9118ea36cc5b5873108a63724432947f1cfa1a4c6c491db1c122d04a3c8d2b1a7e38e48c88de12906137c6e48b6b1a42138c22e90251dc23b5c5d28bf90fa23d2453b8fcea90749642dd8a7b290551e663a886519e23cfc67b8ed51be21cc46d98c91192633447a08ccb1dea396c8258edd28fe39f434991db07d622a4a3c53cda79a39f4146869323b638240088f9d18ca31b4a3e4caf9e3a35145dc8f8102e60dbc8a98cfd1cfa0a34349942d1ce232bc71d8e09132e40a275bceb7280550d65dc8bf90d2250d419f8fcea8934244392909aa47f138c39884531ce639dc79f93f505a63c746d992a1220a1c14a0d8cf7192a32443ff88a9271e48fc271873108a639cc73b8f3f27ea0b4c78e8db325420dbc0b9898d283633dc6688ccb192632446478bb91a9e1ffc4548c75271e3744a248dff1cd63e746368fb31ba2370c6d98f3f1e824e3c5b58d210e62114c876915d14363e447108e5f1e2e2fec9c48bb1117648da7d9c24d085a0594a2f915d14363e446b290091aea368c7d9903524ba3b5aa24cdd109c60b4c3ff88a918ea3cfc229852d101e51246e88dc31e7e114c3d58011041e43b48ae8a1b1f2235947109009194235d46bd8d791ae220cc1a29118a8933e746369449156e0d4c2968dc31aca3884804905f1b46135c81a903ca8933e4450d9448a47f4ba430089031dae48fc0a5915d206206e4a2fcae3118243f299dcc7526763e74a21c0111bfe382471d81cd28854cee6e484e31dc22fe444c933b28be4b9a840cbb91a8a345c6788f3f1e8247ec8fe91f11cb6474445484531ce64a5ca428cfd278a3f8c8168e6d1ce24b9c71b80a31b5e45743328de111320e9c84088c11dc24c64827542d9a2e2daca164caf97723b746eb85f51dc22fe49918afd1f7151ce68b8c7516d6372427192590b7629eca418d131bc21a748c893d11c7151f634991db1c12362468b8cf11e7e33dc7a0904b1dba33447608e8b1be2396c6498c8f271e2daca3e869323b638245a083eb21e23bfc73087b91bf639346c48d1719e23cfc39884531ce639dc32d938f16d6480ca398d3f1c6e38e48c88673195e35c46b794811e761a746898dbf202248aaa39cd171e7e3d045b594731f223f8c34e8d131b7e0ff472f80251b5245a2a3ed2590b7629ec24e9069290637849a18c9f1dc152066d789432901480e6e88b171d9a23048ae53cd9a2e22a46788f3f08a639cc6a49297279a39c471b8665074e52148168e6d1fc636bc8ae9203118251f2a42cd49144a440c72452039ba22c5c8ae89a92405520e68b8d130d3a0cac79d8b9f164551e668b8f3f19ee3d048258edd19a22dac39894791b923cfc22984e308ba3b8476b8bf90fa24d748168e6d1b5e52068ae88c121e551fe6e48d17115233c479f84531ce6352494b93cd1ce238dc271845d074e3b8476b8bf90fa24d748168e6d1fc636bc8ae8dd11182480ca3ed0fd101d51ee750938ea8f349642dd8a7b1a261a747f1529794f64a5aa3bcd45177e465aa3ac82f247151ce68b8e17287a20baa31c693051a22a463a8c390e7a386c70694690f5638ec15f8f16a8df50bca3794629aff2fe434880411f9932ae1d885f11d51446688c8e9f1ff23e84655812d1afd32ae13b8cab1b3149265fc86911f9d3ece0b986011f664ba46d79248a8e3350c8c9836f229a3922a37cebd06aa482aa36ccad236151ae882906c9f67033c18a8fb2995f3e247c38c2d135232bc76689d72361409663d8d6b0ab21ce4271845d1c1e1a4c3dc83eb1c1242c473090ef204a19cc64b918ea8d33824008946791523e72a31d3bf1b66518aa32c1bf1b064f72a31cd171d7a4ddc9c78b6b285e482c8df92590b76431c2aa8dcb01c6394a872ce8f1ff146fe75e920b1a2e3dac9bb8cf7271e2dac5ac8b5701c6394c6a78d451772372c0b9836f0aaa239c8a68d13287a44f46df8f731fc637449d5939318f6))))) (q (q (q (ReplayFast.packedGroup 6 0x51442b586211ca611f4a20936d1dc23bc492c9085237e3412928cf0f1d7a310c9c28e1d1cb546fe34991bea10b2dac5dd901d117620b46908d43210a4942a20cd1916d62c1ca20943d218e34dc6a18f730b7634146b292591a1627dc3498c71278e4f72a28cebd1c3a396c79b8c4325d6389475e8e1d271e514468293771776346497f92590ae61a4c24b93f516d6313462e8c63249a31749bb92590ae631c43498d19092e4fd45b58c4f27c64bc409d936d07d61da45838f3921e6437c86490c711821acc5608f751d1a4232926ce531a8a51049b68fc11de249346e490fda1fa1e7c0dc918520614bfe5b592fea8373a849c752eb9e6e4e143768e249e1f3c3c584543997fa30342414ee196d63b82a17d0ab185a2304751942e9c232ee49cc524382960aa42c290309e1f3c3c9218d8f1c2250e439884531ce639dc32d87ff27ea3af4678938f25d6040456a8db305a6506c78e8cf717724e646f88e5b1c6e1d340df8f2907d63ad44858ea1115243cc6e093011ce216ec963938f0e62114c739943927ea3af49758f0f1c22490c6d98355283639dc1698f1d0cb6363c67b8ad517724e646f88e5b1c6e06fc7948eb512163a849808e710b761ffc67882fb1a3a4b84a34898d232634c4a0192dea58f3e446b290071ba212747e94c41a55a351c8ce8f8d18813aa658e8a2721694c0639884531ce639dc32d8ad517724e6467b8df11cb638dc0df8f2907d61d3470480110f7233446498c8f27ea3af4a17922ca4873c3ca1c873108a639cc73b8e11271e4bac9fa865b15aa1cc42298e731b660b4c1aa941b1e3a33dc5dc8df11daa39f46a19193131a51a468c92a6a8d3340c7328e94a68b2eec97c93451c9d44c62968e6b200d384639884531ce639dc32d943927924de45dd93f51d7a4e3c5b592eb09d21f847508e11271e1cc42298e731cee196ca1c93c926f23c3c9fa8ebd22624baa708ce71055e16ec91991f520ce33dc68c8c491a063b547318e94a26306646e18bbb183e30746788b6b15aa1f8439884531b664c3c76b814b055244c46388693237e38443a687b907d63814a3490af192232548188dc91f8144c66d98bbb27ea196c5b581810fc21cc42298e73226236cc5dd93f50cb606043f08c490e4633dc78e91f11daa39f49219250a263477c67b8c8f192637c472d8ed51cfa3d94909901d1c6e44c441692511e3951a66d993f50cb631243918cf71e3a47c49cc92039c6e396a787d43927ea1cc42298e7325d63c3c9018cf7179e2f4c8f891df23c63ede39884531ce63af49c792d31ce239dc32d8ed5195633c463a8c371cb6196c76a886d15aa06046d980e31e3a35145dc932b1f6e031450f81c51c6e51dc73e946528d2372422e8fa51dad4af65fc8bbd2579480e6d9873108a639cc73b865b1daa4bac9c7943927ea3124731921d1a2e2b54901873125d64e3c5b584531ce639dc32d943927ea3af46478c931be2396c6248ed51cc648749698e711e1e199475088a9260239f43498db31b1231d497883eb0f7237ec75452039e3a3e0474a92a71a052e8626a866509c617d476681891f4150be6fd8693115231d433290f3271242d46d4802514c245a47348c6d11363e728c6c62b1b464022754d0f11dfe345c137845320ce48b46df8e691d52374433d862b1a7e3cec71b8e391b5e4e248c653019152199468b818104de114c5db8d49269e419c9168db51b7e36cc754d02d1fc639b46d78dd122ba39a44608dfb209d3c3e9fa8ebd19e21cc42298e731cee196c9e487e126f23c3c75493f51d7a33c439884531ce639dc9c78b6b0fc2312467b91f123c64b4c94a8e711f224db476b8bbb0cb62b543f093010296359c76a8d95177631cca178e7d1ad615cc34992f11b120fac7268eb5272e4ecc6d7857304de1f846d98fc11e7637246e88ecca6033c74334930126553aa66818ed51cc648749f48e94a85f2eec0c093aaa87350e479f8cf1285e4efc9dd8ebd06aa482a9d0c98d274150e679f8cf127764ffc9bc8ebd285e4efc9bb938f25d650e47298bbb16d61f846d98ea90fc22dac6d9930f1de22b545dd93991ca22e849c981bf0e9a46fa754d2591dc30abc7e04f799a5e464a8dfc19918e24e5c1f593a2a61f2eec09d930e9743350c80e8ba1232550be79f8cf127fe4baca17937927763af49bb938f25d64b4c92c8db3237d50be79f8cf11d7a1f849f48f071c3a396a975d2eb161151be6db8d4325694c8e5bd90c920ea1554991919ca5d74baca37873108a639cc73b938f285e2ddc7838e5b1c3a34645b58ab516f636cc16990c920ea3c742aa944b26614baea37873108a639cc73b865b170a2ddc783942f25d64eec76a8e63243a36cc7bc52eba8de3cfc67893ba9ef322a463a873108a639cc9c78b7b1eee33dc73b865b1daa32ac668904b1dba3de46658ef519e24fd468c8b7717962dac6908b59156a41ec83c90c920ea50b497585550a2e39c47708ea909c63c7489d8e7d1b124bc41f58e4d1c123814901801128223e7476b8c6d0c024b1c64f513b9e8e44f489d8b551a92514a754cbb91a8a2f2c7c692e727323aa43598c0b20f6473469a52eba2a62fe45de869126864bac7e75411992a3244a0854719b3a45a28e7d1cf1ec932ae14686651cfa50c47384caf9cfa1a4c99d54318b76345c5b58bb71a92431ca18547ba3ea) (q (ReplayFast.packedGroup 6 0x3d049fa873108a639cc5848e770cb63b545bf8bd323e23edc8e888a9271e3a8475e8cab186e2dac8258edd199a36cc9648f1d235632ba8face710b76452c576849d23e946ae6a28bb9290a33f48d55451a71e3c3ca13873108a639cc6678cf7161239dc9fa8ebd0cb62dec6e7937917762dac75094511b86509c787873108a639cc6678cf716122dec73b865b1b9e4de45dd907523c62dfca3493f51d7a4e3c5b5945728b5514673882af0b7647d43e1910d28b541d639884531ce63c3c667942719ee2c2468b8b7b1cee196c6e7937916fe4fd49c78b6b16b62eec83a8f0f199e509c67b91f10e62114c7398b091cee196c76a938f28a239f45dd873108a639cc7878ccf284e33dc5848d1727ea3af49c78b6b1d4215fca3d8d8918f23c3c667942719ee2c249c78b6b179a2f3c6668f191b66002c8c88a151bc24f247e050759e3a19a4a039300a8a32eec5bf93c6a84f509c5844dcb9b6629ec91c54279e7e33c49ff94271b964de41278f3f19e2509c75e9377271e310c68594511ca62ee46a28e1d1cb641d49c254519e7e33c49ff8dcb26f20574a134dcb97763cfc6788ebd26ee4e3c5b594271b9615aca288e531a9e389c68c847d1c3a510498790851dc23bc4a1d91bf24b1389e79f8cf1284e310c9c291f71cb55146a1386211b97372c79f8cf1284e310ca28938523ee396a9d0ccb702f617d463e8e2f1c9a0d4c9a08cdd1f3d372e750938ea87738746824d0b9a163892a13cf3f19e22c249dd8ebd24164ffca13937928764e4c0718e5306aa4efc6a29377271e372c5848ebd2776482c0718e5327422ee4349828d18ea22a49bb8b5916ae0d549df8d171c4e05cc473913d17b23dd44b990e29eeb3c3c6668ccf250e39b46d78f75118243cc82883eb1942009471d4dcba4b23cfc67893bb1d7a482c0718e53285a0dbc6e54e279d7a4eec90580e31ca63e047138f06a8773cfc67893ff284e4de49dd8ebd241650ec79f8cf127fe509c9bc8bb727763af49058d4901c6394c67e8f811e0e387472d543b86aa4efa7bcc72b1c8950fe266920ca84f3cfc6788b091d7a4e3ca138ead177650fc72993a11ef2141c7838e1d1cb53de62dd8b6b1dc21f6458391051ef2431aa1fcf3f284e3ab46788b0927763af49059377271e50fc39193bea87f2eec5ac8b571a2e50b497f85e520dd509e79f8cf11e1e2c249dd8ebd241633349c79427277e0664a1f8b091e7e33c49dd8ebd2416509c9df943b0e46394aa1fd39318e2363c3918f191ca6242ca1f54279d7a509c9c994251e1e2c2463886931a2e4eec75e920b26ee4e3c5b58ccf0bca3c7c9f48e53160e01942bf92f11b12431c89e87b907d638249e88c5518b242ac6fd8eff168239449ea91911e76336c97b54259e0e387472d54279612509c72d94251e0d3c3e7878b08a7934fdc0164fab9b82052c7d58ed6a837068c74b4f0f9e1e1cc42298e731cee196ca0d8cf11e7e4f24963937927ea3d2c5dc815d1e39313624b8c4d18ba318c87e4f4b9e1e1cc42298e731cee196ca0d8cf11e7e4f249639379189e33dc76a8e6316f62e1c7a5938f1d423c3c39884531ce6506c6788f3f189e33dc5b58d1726fe1cc42298e731cee3c3ca0d8cf11e7e4fd432d93c9258e4de46278cf7271e057478e8d451a2e3a845b5819b1c961cc42298e731cee3c3ca0d8cf11e7e4fd432d93c9258e4de46278cf723e23b549c794771cfa057478e819b1a8a353c3498cab1a2e3a8463a849718023d045b58d2116b22d545c38dbf001a0ff491591fd04de2b547368fe3205a4e045b880a313ca1fa48b791c9210d47f60cd904b23f647448ff91fd1cbe4cec76e4e4ba22a452c68987c311ce1a748fa92e703a23f8a9bfce710b7644543e1849d23e93d2e12791f2a67700946d4933b1c7631b49a35477970e3524a42947719fa46aaa3bc4531ce64b2478e51ab9a92345c5aa819b235639b4816919316e20314a3b89e49d1b1f648818e48a58f2eec78792c7283551666d29168a60328549f1c5751f814b1e39884531ce639dc32d8c4f19e23cfc67b8ed51cc62dec8f893f5170e4e3c963938f1d421cc42298e731cee196c6278cf11e7e33dc76a8e6323e22dec5b58b8727c63b547318b7b170e4c045c393c6a60318848f953e39cfa18848f98d1728f636cca0052c79e3a4b1c7508b7b170e39cc6a193e323e64c0467894591f223a8479f8f41033227047468b5f1e96370c5e98bcd16d647ec8e891ff23fa4dfc7258f4715d94b1e73e92c716d62d5468b8669280e28547e052c7a3e63ca624b856b0d2627dc63893a307d643cc6e08ea117a62f3c6788b6b1ce63eac76b814b1ce216ec7944fab8276231c9b68fab21be1da2a03cd4500ca44f4736940720594c0673882af0b7647d421f91031c913ca650a857523ea3f0488687c29d1b353c7468db321093a363ec91031c954f8e6a78d170cd2421489d8064a8f739c415785bb28f54f1e68b8b6b13f2285489d80651f814cbe9979192a8ef440ca3b541b9e1e506c9e38bb902ba394a9e3d41b271e3c3c75e93c71c3a396c79b815d1ca64f8c9bb8d4520e94f8e1278e24a0eb34645b5828f156a41dc83a910528964672926c099156a41ea9e3cf0f1d7a310c9c28e1d1cb5342e7138f36a4a3345c833541b9e1e4dec5dd8ebd27ea4ddc9c78b6b283649445e58d191c3a) (ReplayFast.packedGroup 6 0x46a29fecd1727a2431c6df86711ce639dc32d94691dd650ec6828ebd1c6e38e46788e711b020e9c79f93b50f4e3e4472c8d6714e236a464c8e8b1d8229ec7908f3b1a9a250c78d915d13fe4ff48058dfb09692e6e90593851d7a39f473887a714f62e6c80053939e3a394c9c98e710f4e40046a684871e412e6e6a68f20a00319c47758e59193232ec7458ec11e362e766d08b1d268e489aa2ecb0916b6397c7398f071cb651d47398e770cb63c1c9bc8b631a2e2eeca34945d1ce639dc32d8f07173a34fc8008cf11ed22e146398c8516c6345c90f907121c63b5489e87691cfa4dbc6c492f10f72393475a84d51ad636cc62a8fe32766374478250019cb63af470e4b9d9ed23c1c72d8d17243e2e746788c3b170a311c6398c851ce639dc32d8e5b16c641c48718ed51c6e452c3b48e7d1b020ac46df936f1ad64bc475387b91d6a315462c90a91c0e4ecc80093d2973b3af470e545da8ba34fc5ce93bb0dda3b546788e7d17363a7c9f04b9b97361bb469f8b631a2e2eec95d87e104de41cc7e080d31fc54aee6df8f3f0dda2f2c69f8b631a2e34846e18bbb1dd63ba433892bb1a7e345c6e18b0700ca42ec864913d1fc604145ea91a8a5774dbc80e8fc1118e22ec76b8bd51cb232640128e8b1d824aec6878e17144a20bc885913f21912e6e8638d13160e20bc83c8fc101a63f8a5ced2411a054cee8b591b69c2f39b47f1915d1ba23fde3078ff6a8bb3c1c72d8ed5273239f28e8d1690b812d6e58493790bca397c7398d1727d239dc032913d27a22d6c9bc8d170bca4fa4032913d27a22d8c58390c71b7e39cc73b865b1daa2ddca348c7323a233c4a2e8f691c2d51769c28e5b28ba39f25adcf1d2726394463894651c12265c7f3539998e6517671b82b128b9385e61d8b631a2e4fa458390c71b7e1f84774867100ca44f485d876921ba16346e18eeb18b22f548d48e591de6385c64c8cbb1a9a3a2c76093351e361efc3c18da1275745ac06d4ea7868a15cc9f581cd1d4d4cd63b490df0fc233d42c29335062a3b5a8e8cc73190a307475e9393241635ac3498d8927d630ec3dc8eb518aa31648548e0727664f4c65d8bd92169397e7398e5f1ce651a48e88b09275639cc73b93991ce639dc32d8df316b606044e88179220633d477490d321764cec6a48db31a2e289481686711b862edca348eeb173a2e6c70b8bd50b5639648d4906b1d162e9c7a88ef9043d4cee74a8ed51cc52d6e6a48bb71c914e6678e93aca3a339dc685865b1e3a4a4c85c8db31c4a4de48e893989cbf397c5ad8b091be639cc9ff8e771ce2196c99d93989cbf38949df8e711cee196c94990b926f249045848e5f22061f646d992f89cbf2edca04533b9a2e352499d9103144a29ec790533b9a922edc7244b5b9ed24de490f938f161235245db8b5b1c9147fe6b68cbb225947467128f371cb62edc7758b77029e2c245b1901d286e1f843ec8b071c6e33d477491031b0219c48258d2b1a5e431c76e8e592772326465d8e8b1d823a5c7be817b1e163bd276ecbb717462f7c5f191ad04663d22825c7d922062edc72454759c3a39dc78e5241a4824e62a2acffd13ce3fe29ccce951daa398a6e5c6d727a54eae5848f6926f24e3c90f93ab16b7274488187d927d2438a9c7ccdf16114fd69d68f070bca4de2777c0671ddd48a65b68d1925154f169e292a3254248a29e2c319051e48a295bcbfd256d4e6e2c693c31e36331c9cd51f59ab6426a98dc60114a6378498d92ec9b9f0e5c7ea4c5f8ab230e462f8f9ca6374c2c591931b1bcd4b165e38f8d258a467267bd3431f9949c669d9270a84f335477a53ab97824eaa787c8931de94d5e37093569e532f145b58d1908fa3ca29bacbc50a0e4dd2794cf4520cd51a6a348c5d1b663ca47878ccf284e33dc39884531ce62c2473b865b1daa398c5bd8dcf23ea4de48f893c51cfa093c8fc8d451a2e0a3463d8bb90a364fd475e938f16d6396c5bf8b5b1b9639c4349939928aa1cc42298e731e1e333ca138cf716124e3c1fe8dbf27ea3af45bd8e770cb6373c8fa93791e5247c476a93c51cfa398c1469469049e47e46d98f411b9639c4666851b1d421a4ca3a8c7b16d6412c76e91d123fe4cec72f547599e251d47c85455a18e155441787e928a931360a58c4ca73335145dc826f15aa39b49cc915d1c6e230491a94649b97345ca16869d1b954f167878b5b199e509c67b873108a639cc5848e770cb63b54731946916f6373c8fa93791e522dfc6d9824f278a47e2794d4271e1e1cc42298e73199e33dc5bd8e770cb6373c8fa937928d24fd40ae8f1ca3eb51a47878ccf284e33dc39884531ce62c2473b865b1daa4fd475e938f16b647d45dd8e6316d647c47948db3177633c45b591f117a62dfc5e78e731a2e4bfc7388fab280e36cc7318b6b23e24f1ca008e7ca80f3c74a0393c526da3f0473e8ed71b921a4c2b98c4c9e5347e43108f1d1e5239f46a18e8d260147d6750938ea78f2eec5bf8b79278e47e2a28cccd05ca3e7c490883321694e0669d9380a8d3509c39884531ce63c3c6678cf71cee196c5bf8b7b28d2514476a8e6323ea491c8f154759a2e50f40919474a78b35145dc8d17290a4f148168e6d16e227948818e48a3eb1cc42298e73271e3c3ca1393f5199e33dc5848ebd1a2e2dac75091f51e1e333ca138cf7179e))) (q (ReplayFast.packedGroup 6 0x3d046248c8d279251a43388e5920020b4c62790751e8251a464686711cb24f2480088a916123e3c7d58cd11d824acc71081011cee3dec7b8849d0b764f1ca3d8e9725da504421886f71c4e33aa83ac65b1daa398c90e8eb518fe3eac6688ec11c420604a2b8de125da41d47998e0f1f6d389e32a8fbca003324c647808119763b2c97f53c99e8251a464686711cb236a46688ec1256638844a88df1199e332c64a8c93191e37249e48c39010232ec3b8873d1cd23a5c4d092ef22424a041248dd717f238cc77c8fcd072a33ac5e18deb1cee379c32d930b1daa400473e53c99e823724a348c8d0ce239646d48fab19a23b049598e2107da06046678ccb18ea4f1c74b864328f63784482913925da3ccc8e28e831daa196c7bd8f710dee10c49858cf31aef49846f34e839be2324c6478c4f1892398c73e921d1b1235949af8e83201147167a08cd11d824acc9e38e9725da378471083ed10da3dac6678ccb189e31246a680a31c52354c6f38deb06a233cc2188be91ef639c47c1865b19d63b5498d934d1cc633f604c8e4ea2733d04a3d8de11f5633447609135280232ac5845135a8d232343388e591b522f646678ccb1926323c6b290090a5a051c7359135226e44e43ff90351b26403c8038ae30e9a3b62a3dcf4119a23234a3492b31d823eac33893c71d2e39646d48e2109d239746678ccb1926323c6278c4928f64a7ca2b8f1d24de3dec7b88e6316124b4c2dd8b6b243a50e46b28de7201237ac0a38a23226e4a8c956547b9e823344646946925663b047d58671278e3a5c63a8e591b5251ec67e9075238a46ac7db8d77161151ee7a08cd1191a51a49598ec11f5619c49e38e9718ea39646d48e21030237c46678ccb1926323ca3d9469191a19c472c8da91aca35cc63a8c4f18922c246bb93c91c1e3ad409f9028a7933d7c7108ad51be2313c6248e7d1cce49bc90e941f25cd51ee80489a1028e3ad489b8b091956500495192ad1e6651ec6d98c40a8f749bc73e8d8f076a4d7aa2bd469191a19c472c8fab19fa515c7108181176e352472454579f6e36248d5ccb318ea0ed48d5545ba32210446e24fb79c4237c473e8ed50cb63edc58450759c420fb439f81811be2333c6658d371b1236346c092ad1e66028c73e8e291a1a34a46a9803509863d9c94e4cfd9e823d7c1698cd11d8238840c08ccf1996313c624921d19fa36246c68caf1ccd33f67af8c4f189251a464686711cb236a463a82d31612487465991c51aee399c1da91aa995f3ccc95651ab9c1e3ad4726800b06a64b268c8888f206d47166428da91ada324c6478c51201214b42168edf2202464469282a523894a8e2ce8d931fd5500678a8e2115aa313c624921d1cc649bca0092a32542479aa00cf15189e312414794009957388456a8e5d16e23c747dbcf7b25a63dc25b8c19b25cd500618c91e69aef3d046688ec11c4206046678ccb1e664ab42ce8d1f1aee35cc6598d6d1fd61edc2e08e41206e1dec8588b6f282a45b29e3cccf19964bbc5de8afd1c4225447b58e331f9e2b7c5fc8f829883388456a8ccf19963102a03cc75051a1a4c71d4c419772310297fcc95191e30e44684fab9e823344a348ec1256638844a88f6b199e332c7d58dc90ab211742718e9725de2ef497f8bf51f9a4cfc7e78bdd1bd61f446f38ceb21261c948ac52ff9e82332c6678cd1191a3b049778e2112a219c46498c8f1cb22bf46d48a6126ee38cc7348bb51bae4bfa7d5ce210cca51a464686711bfa29845ea8e58a5ff45b44d052359be6313c62492ae9c433d046688ccf19963bd4760521b97ea355490d4dfd9e820fb44a88dc31ed633c46688ccf1996324c6478e691bfa26840a5834511823a3c8978f351c42375c3c192b31d824ab474b89811df23b5c683877d01ba33ca77cc7090ec238ca95ec995257937f66498c8f1bfa39a270bcbbd0efe486293ccc7324f14aee7518e68a2f337cca3a8e5b1e6d4dde7a08bbd1932333c57e8ec11dea4bbc4a88fce9eef343c7448670a3d33c1c79b8df3243e05748f44b7d96ee2df479b93851be6038c8f44eeba7a2345c5844e8b987230dc8ac8c9ba7763af49054f419e82326ca348e8b1dd53cfe5948f159ebe3c527a0cf411e7e33c47bb91efa3de4dda90fcb59161141e665d8c3b188e42a470390790f7d4aa665d8a711876311c8548e07255241e612486b919153ba625590d504de3ba42c680352002130c67c545d990a362463992f11d6a35ac9d987b919762f6485a539396124e4ca2e8e5f1ce64de483c8f69243e3c1c72d8b85173639cc70e8ebd1ce236cc5b18bbb122a3f0283cd3e11ce639dc32d8f071cb62d8c68b8d21177651a470e8ed51d7a398c73e8e711d2a340c5e586ed20f21bb45aa8dbf0f4e4f6c9de5079a18e41ac6898b0720f240747e08bd511760e8c8bc910aa7c334fc73b865b1e0e396c68b8e1d1daa3af47318e711d2a340c37693d914f63f8a9fecd171a7e1bb49ec8a7b1fc545e66089178a7b71f849ed858d1dd235348004b9ba1c61da29c9cb0928ba4de472f8e7328d2345c5b193e91cee1f8458380650b1a3ba4863913d1b7e4e4c9bc8d170bca4fa4032913d16c62c1c8638dbf1ce639dc32d8ed50fc23ba42c68b7728d22e6c68b90c70ce242eca348c491a1e4ff49f08dbf1a9a2f5480053e19a2e3c8453d8bd50246) (q (ReplayFast.packedGroup 6 0x3a548ce8d031a5e4a92a26ce2115aa39746278c490cb63c7476a8bb9026a398ca0f919a99433d04a348c8d0ce22f5472c8c7f1d063eac6688ec11c420fb417d8f6b199e332c956930b1bce37ac1a88b091d663a446508dd7124233cc37b8e7099433d046468fab1c420beca348671199e332c6688ec1255a2f5472c8c7f2616379c6f5835116123acc7488e770cb63b547318f6b19e23e447418c831be2313c6248ca11cee196c76a8e6316123a0c6418e2107da3dac6f88cd1189e31246998d2f1a2e3d5c714921d086208ec3be87ff1ce239f46838d8f11825132650cca11c9a1354a2b4ca1994238841f68df1014633cc11d94071cf9328690e8ca11c4206047994ca18ffe39f47bacd8f230d515e5848b6b1c423dac833928b1b7e3cd47384eb39a3a00347594c7f9e8237847418cb319063eac6688ec11be2396c6678ccb1d9a3a4494f94751e624ab42ce8da11b1a499a798ce21199e332c511930b25394d369698e709d9b2c249098e209d67355c4be92dea00332cc6418c4f189216746d092671f2636346c9835321f640a2741ce831f5640047488e2124262c22741cf4120023eac6688c8d28d24acc74b8e831d662f543388e591d9a32ec61c8c951922323c30e8c7505961c7c6ff8e051c8a22a47ce8c29206233ac384934ca0033d047d58cd1191a51a49598e971d063acc5ea86711cb23b3465d8c391ed632546478e770cb63b547228e7115be40047a08f311e8233449598e971d82333c66592ee9e633dac7418eb328d232343388bd51cb23eac66892b31d2e3b347228e7110463d04a348cd1191a4acc74b8e831d662f543388e591f563cc458492131c413cc65fc8e770cb63b547668f6b1be222a4798804115be31fc73e4f319cee196c76a88a918ea38844a88f6b19e237c472d8c9519223be47198fcd1d5637645e38bc31e6251d473e81b91b1a393470750018c3a31d445482cb1c9a37fc9108f9d0ffe4002722c6651dc931fe7058e709d9b3d046688ec11ed6333c6658dc90ab21dc49a68e7115be3c329a6cf411996333c6688ec125de38844a8886d189e31247488ceb1df21d845f48adf1ef6196c76a8e63161234745de93771b6637945d793671bce340c6f5934d1d293f161a28ff89d672f5475953c79e82332c6678cd11d824bbc5de8e2112a239dc7b88e910d224adc99f929c9d673d046688c8d28d24acc74b8bbd18ea3a0c7608e2112a221b43388f6b1be2333c6658e5917b22bf46d08eb31bae01045f48be7278e4bbc9248f7122b2196c76a8e7d1b221d448c38eb50f6e0d747f58fc51d9a372422e8de519d6379c6f58881213a287c7e84ecd98ea37c473e8e831b221d448c38e0900220fac8778e610d2622a46678ecd1f3a463c42e931b98ca19ca766cdf119a239f46c88751230e39340a58ecc9d673d0466892b31d2e2bf47608e2112a2333c6658eb31e8233449598e9715fa2ef4710895126363d046e48e8328d232343388e591b4231d466892b31d2e3eac7108f6b1be22ebc5da8bf91ee2456432d8e911daa2c2463f8fab1d222c2468e9469191a19c472c8e831c4219947228dbf20cd31fe7c183e11eba39f46c8922118fe4fb298dc9d51f713ace9778e3298ff1ee48538d9c9d073d0466892b31d2e3eac7608e2107da3dac6678ccb255a3a0c7a08c39199e332c6688c8d28d23b0495692b31d2e3eac3388c95191e31fc5848c391c423dac64a8c8f243636fc1fe8eb30ab2380263fce59197631fc98d8f41199e332c6688ec1255a3d7c1658dff161238840c0826f189e312463a88a91e663e746d987ff051a399ca2b921ca63744d430e4e838e9641d45fc8bf722b2379c7488deb06a21a6c4be8cf2a38b1a6c2268fb8a26b38844a88ccf19961a449858ecf253941d63a58e2112a2333c6658afd177a385c7dc8de70d3637aaa2bcd171a9a4d2263fcf410e9633447608e2112a2333c6658dc925de2bf47194e018cca31d44548e011d89400671081811be2313c6248e631cfa48746a49000a2734b4c90e5001978646627d5cbd51f554f267108f6b189e31247db93c91ef63e0c32d8b6b07fa3b548338e631a2e48729e4c7a703022edc38991991a6234bc8dc8baf20cd3eae7a08fab19a23234a348ec12566388456a86711cba333c6658c4f189239646d493c920024f1c74b8cb322723d04a348c8d0ce2396466892b31d823eac9e49001278e3a5c6598da91c4206047b58c93191e31fca2b907525da26847998e69194e51ec89a8f411f5651a464686711cb24f248008e210302334476092b3278e3a5ca2b92ed1e66324c6d48c8f20ea26848048cb31cd2329ca3d8d6f1ae60b0c6f08c7f238a180471081811e660fb46f88e5b1ed63dc47c1865b140e10c48eb8ed519e638dc71c8e7d1bba3e3a8e2d1c51d063b5432d8db3263544d66758e7722b239c432d849d1daa4714741513998ea5104956859d227251ec92c865b1e3a3b5494f8b711cc6487489a8d9324cd496673b8f7b210b148467554419e8233447608e2107da333c6658ddf18823dec7b884310dee4c2c6f38deb1c4f0d445118cf2988339746278c490cb63c746208ed51cc6507a98dcf4119a23b049768e21199e332c7bd8f710dee4c6a7dbcf5f189e31247338fb7243951ee92f80bb049a3814a084f8f85623e1a9e3cf6b278e1a442c48f82a0eb) (ReplayFast.packedGroup 6 0x4cfc72c8deb17ba2f7c90d8de6a78f3e0c5fc91aaa437235c77151ab9996333c9778bbd1a4238844a88b6b0d22492499f833f1bd6420c6a88de69c7b3d046508cd11d824acc6678ccb1daa196c71e8e9723563dc45fc921b15be3dec97f92ad0c564f1a90dcf4119a24acc71e8e971daa196c8d58ec1199e332c97790e6a5ff3d0466892b30e963a5a873cf4119a24acc74b8f7117f22ef4710895115fa3ee28d5cf4119a24acc71e8e971c4225448d590e71e82323476a865b25fe3deca34867117aa396465d921b187233449598e3d1d2e39dc64a8c91191e208c456861d19d631d4165871f017637fc7028f9d185240c2873d0e71e8233447608ccf19964bba873cafd1c6544d634d8e0186a233ca97fcf4128d232343388bd51cb232ec90d8cd119423b046678ccb0dae4bfc06d8e01226a4ab2700c54b1b4245aa8d5cf4128d232343388bd51cb232ec90d8cd1256638f474b8ed50cb63b046678ccb1bae1d2c56f92ad1ef6368436b91aaa4373d0466892b31c7a3a5c76a865b1cee3b047108951199e332c3b8855919d63dec9778adf1df144d67a08c3919a24acc71e8e971daa196c7108c95191e2c2489a921b0f4e0ff47008f7aa26b3d046658ccf19a23234a348ec125de39dc71089510ce232546488c8f1cb244d43a58cbb0c3a3be4786871f19d63dec7029242a08b223c8c84e3d9daa196c73b8ca11ba238840808b091c7a372427186430e7a3dec6758f710b7619547e94fb7915232846e88e210d9605a44ff8fb71a0e1a4c910896b07d63a9482290e71b5e32248284e3d99063b5432d8e77194237447108101192a323c6278c491c7a3b5432d8e771ce6114c5c4946f200a498aa37cf411daa196c73b8e7308a633447608b89199e332ca378f4116122dac6908ed50cb639dc6508dd119a23b0471082fb15aa377ca3d8de125da49bc5b894231a6234bca0081691d22003496f547b9cee39cc2298b8928f632cc931547ba8d2323473b8e7308a63a0c5848c83194237447108a530ce251ec7c98ceb06a626dc3008e4d24424f2472c8da122d636fc637862b0eb63a44683854512d636cc1154c6f9ba238840808f7b0caa3f4aa37d2ad24c63d046678cd11d82332c710930b1bce37ac73b8f31194237441f68a5319660d446798dd728f633ac30088811b662c8a71ecf71115230e465b8e3d0c3a1ffc33282cb0e3e21047bd90fb1c0a39bc8149411190a33ac92c946f1ada31bc32a877b1fb2375c7cf546fa8d232343388bd51cb132be1fe8d1d0a8a357477150059daa196c73b8e7308a640147418cb7161238846d091ab0102484c74851aba7564bfa802cf41196e2c247398453194237446688ec11c420fb417d8ccf19964ab47598f3126163a446f38deb200a36a404092ff06a2036c6798dd722d540165c49262a7932dac71084e917f60ff424185451d2218ac0b493c89d072e2474154239772353c7108ad5199e332c74291951bd60514a118de69f5722a47064e838b3a498a650cf4119423a0c6418fab19a23234a348ec10ce239746f88bd51cb22f6465990051ee2196c76a91ab1c4206046f88ccf19960ed42ce8caf1cf946ae8d58ddf1b4251bc6d08ddf1966320c6678c4f1892501c14686931b221ee41f58eb51c9a51c477f90f1121604fc3db84d506a6138c7fc900f1fd63e7c4608c2d1db24bb44478f8922ee40a2a37ce7d28de507c78e8d8d1fd6499c2e084e328e146ae7a08c8d194240147b8865b1daa398c7d58f6b22b23a44a34867117aa39647418cd11d8238841f681811be2333c6658c4f18924ab46208f331aae25f473e8d89235637847148d4d05a64872a0fced51cc6388456a8df1199e332c6278c49253e507aa37c65b1daa398c7108ad51cba37c46278c491bc24bb478e941fa83e51ba802ce8328d232343388bd51cb232cc6b68ca119063eac6678c95192632446478c51189e312461c873d0c3a0b2c38f80db1082448487c90fb1cfe43c473788a91c7a1ffc6138c29184a40a48bf9005190a31bc3bd8591207a3e7c05782ed194a51b49358ed099433d047d58e831942138ca348c8d0ce21cf48008cd11d8238847b58ccf19962f5472c8cb3254a4ab46d094710b8231fc7a08e831942138c39e8fab28d232343389001199e332c6688ec1254a4ab45ea8e591b4232cca3887b9280e3724a2b86111e823d7c8008cb3199e332c6688ec1255a3684a3885c11c42294c6f88c4f1892399c73e8fb71daa4a8c32d8de125da39dc9378e91283e15142f68788a8af3eac7418ca10e7a515c3218dc91c4204047b58cf1262a17b475586551f754c5671082fb09d204047b58cf117123ef40c786551d5615148ec8f9716c24c5263fce711ef63a4432d8ed51cc631fc9518de125da4adca26929ca8e3429ca3854578b762c22952ce831942190c2718dc91f56388417d81011ed633c45848eb31d223aac73886550b761bdc2188fbca0033d046688c8d28d23b0471083ed030219c46f88ccf1996375c5ea8e59076a16749568f3126163ccc6f38e7d1bd63b541a8865b19e61bdc7bd4ecd9bee3e7263fcb091c423dac6278c49243a484c9698e911ce13286a348c8d0ce22f5472c8ca11f5631fc7668e9098ff3d045848b6b1bbe31fc7418cd11d82388456a8df11cb6313c6248e770cb63b54731900125da51d4a0f92a11772)))) (q (q (ReplayFast.packedGroup 6 0x39dc71081691d22484c65051399c4206045db94089f6f3edc89c8e2103022edc8cc51399e823d7c7db8ccf199633447608c41255a374471e8e21020237c473e8e671daa48d432d93791cee2c246508a1522723dec31592fea27316ec7ea4fb79e823d7c78a8ccf199633447608c41255a38f4710826f189e31247db91391ebe38840c08e67178239227dbd379246a398c7338ed50cb639dc7398b090c223dec315872b0eb63a449558d071a3a3fec73651399e822c246678ccb19a23b0462092ad1c4237c46278c49227238840c08f98a27339f476a865b1cee32849098e910c5605a489c8f7a98832c247af8e3d1c420bec6278c4918823b5432d8e771f6e34bc6a58d4d1cce487491a937916c632847598e9113824a2c7bd4fb79e823d7c6e88c411daa196c73b8e731c7a33447608e2104de313c6248fb71c4206047994fb79cce48d49bc8ca11f6e34cc6ab8f311d2235dc2188f7b138219ec90e8d0713f239b27dbcf411ba233447608e2107da3cc4714540d999e332c5118b19253951066a58e21030239225f5ce210fc2313c62486ed27d2393a650cf71246a38f49bc8e7719a24acc6278c49209a3dec6e3910f1db72eec5b18e210fc23f026e3cf410eea2a4474b8ceb0552371c65b8edaa78f200c9b3504d97762d8c71087e1189e312448a8f2f209a3f0297fd2951d2135de71083ed199e332c6bb4c419c7a38840c08df11cc639f491a8d4b1f324de271ecf4119a23b0471081811be2333c6658e3d18824ab497f8f41199e332c6688c8d28d23b0462092ad25664f1c74b8e3d1cc63284146920717d6138ca2087b91c9a38241a98011281a2c246278c4919663edc90e8d171a9a32cc271828d1906374471083ed04de1ee41f58e4d06a63e4c6f08db31c523f8445486931a7236bc8b4812b21e55036a0690b4a8833d04646946919a24acc9e38e97240e501a97fcf331cf935de7148cf31aa635da8dccbb723713ede271828d1906333c6658f751d6a39341ae83531f260b4c81a4beb9e823234a348cd125664f1c74b9207199e332c7608c41255a2fac7db92ff05a651027dbcf4119a23234a3492b3278e3a5c6419207051a2fac7ba87b917b242d2903c671076a481a5f5cf41191a3344a3492b3278e3a5c3388beb19662f5472c4beb991a51a43388beb1e82334495993c71d2e320c70d8c411942501c75a83cf1f6e36a48134fb79e8238f473194071c1200441468cd125664f1c74b8e4d06a638fc3dc8b091892313c90e8d17199e332c7608c41255a32846e88e211ed645a46df8fb71c4204047b5843121cd3ede7c18b6b20cd2fae5ea8e5898833d046688c8d28d24acc9e38e97190638f47318b091942374471081010ce23dac6278c4917aa3964659859d1b4231045f48beb051a36447db8e2f27da370c3dc8e4d1c1236fc1a9801125fe51c471f8169243a4b4c8ac90851fa52fae6208beb1c7a398c6508e21030237c46278c491cfa184467e8f7b269e3d0432d8cd11d82507c72e534fa43a2edc9a74c419e82334471e8e6319423b0472e8df118823edc73e8cfd1ef6196ca0f8e3d1cc637c46208fb71cfa38840c08c4f189248742d5927ea83f507c1698f1c99fb2c246e88e2104de313c624872b243a345c6a48fe31e4233f27dbcf4119a23234a3492b3278e3a5c3388bd51cb216746598c831942313c6248d911c5e3ad4726813f06a63edc271872b259e40a27dbcf4119a23234a3492b3278e3a5c3388bd51cb2167471e8e63190636447178e0900220a34726835317b24bfc71f8eb50f6e1ee46db8da11966377c5848ca11d823dac6278c491ce251c47398ceb02d227fc683837f243a3edc6ee8fed1bc24bb46554c419e8251a4646867117aa39646d08cd125664f1c74b859d1966320c71e8e63161232846e88e2102023dac6f88c4f1892370c6208e2103022edca044c419cfa0a346c88e2f27da1ee47268e091b7e0d4c00892ff28e238fc0b4921d21cf4b4c8ac8fd70caa33aa97fcc831c35511668b9066a81b22a46418f9d18da50328dccd21030246648d68d311a5608cc8dc8b5d21054f1e6f88e3d278e39f45e18e2103024ee29e3cf411612334476093c717f246aa9e3cf411996333c6688ec125de0a3463d93c711521a4c78693771b921c24a2292ff1e824f1c6658ccf19a23b049778f0d26ee372438494450d2622a41468c7b1bb632546488c4f28863e7461c8e8b21ce33ac620814b25e2384c81852ff9ef64bfc62080111c12476aa22c8a9051a31ec7b58c95192248841f58e091c0a004497f8e0b22b2511467553779c42254457e8e32a5ff38844a88f6b1f0639c461c8f9d1b921dc471987d119d54f1e7a08e3d194237446688ec11c4225445298f6b1be2333c6658adf278e30e43a592ad25de31d445480411cfa0a3470592211ce238246d980111f3a37243b88bbd164633ac3e888811bca4a729e3cf4115be2c246688ec11ed64f1c7a08ccb199e3344a348ec125de32846ed92ff255a38f47318dd11c42294c7b58c4f189218ac395875b243a4ddc5fc8bf7167245646f38e731bd6341c08a8db316454dde7a08b091a2e22a46688ec11c4209bc7b58df1192a32448d591591ce63a4468393771b921c24675814b206206e472692211cfa36cc6a48e6ca6ef3d045de8cd1191a3b04710895105f619c46678ccb26ee) (q (ReplayFast.packedGroup 6 0x51a4a20920718fa2eec73b8e210fc236249f88b41055a26dc8c88db318822d9c50a9417261e3ed47bd8ceb1b5601b4a084c419ee2223c65b90369aef2d8c1d18fc0a82f0abc71087e116ce3f029f8cc8d28d251049038c7d1c1238ba741ce21028a420c5b18b089d9736cc7a08ecb19a24acc7418e971cee4fc45848edb1b922eec5b18e210fc232546478c4f1892505c80e871f1b5628ac702941119d5443e6278c49221d4fc65848a1516c638843f08bbb1f813b2e5848f711b66285476d4e8396123a0c73b944119a232546488c8f1b663b2c6e483a3037602f47bd8ceb0ae631c43499243037220841568e4d1c0e4fc2765cbc916122d8c71087e11f813a0e7b881bb1b663b6a727cc4f189217943768e4ea8833d7c7a08e3d19a24acca208e67246a4de47418e9717923b2c6e48b0916c638843f08c4f18923f047158e951006340a765cf5f1e8233449598e831d2e51047339235161238f49bc8b631be239f476a865b1c421f846278c491d963d7c6f894411cfa3b5432d8e771ce6114c7339235161238f49bc8b631c422e249318d771b7e29848338d1d1d2135de7af8f41199e332c66894691d8235dc9568df1288239f476a865b1cee39cc2298b891882399c71e923526f2498c3c18b0916c64bfc7108c93191e3cd41b280f11bf64f047348dfd1ee13b2e7bd8ecb1c5a419c74a8d191a0537f69098e909d073d7c7a08ccf199633447608d77255a37c4a208e7d1daa196c73b8e7308a6399c91a8e3d26f231045c48e831bfa3cc45d98bc524de3634976902724c53cc67af94411cce48d46f88e7d1daa196c71e93791e623d7c7a08dfd28d2333c6658cd11d8235dc9568df1288239f476a865b1cee39cc2298e831cce48d45848e3d26f22d8c62092ff178246ac7108821055a37ec74f8cfd282a3cd28d5d1ab192a32440a582a9206146ae5488cea9e633dec48a8bc09bfb3d7ca208e67246a38f49bc8dc917823d7ca208e67246a38f45dd937897832c245b18e210fc236cc7e04d779ebe510473392351c7a4de45dd8f5f2882399c71e923526f235dc6e48b0916c638843f08c4f18923f047158e951006340a5d1cbc1174544e65848d1d16c638846278c49278e340c76d88851d2935de7af9469191a19c45ea8e591be2510473e8ed50cb635dc7bd91391cce48d45848e3d26f22d8c73b8c411c4209bc6278c4920ce36fc6fe8b0916c638843f08c4f18924f1c6818bbb1e6137f67488dfd033248749a4cd4d13f24d2289ccf5f2882399c5848df11cfa3b5432d8e77188238846278c491a2e347490e8e91033229846fe4d779ebe3d04a208e67246a2c2471e937916c633447608e211d96419c697940d8862503437b8d769d9751045848df11cfa3b5432d8e77188232546498c8f1b7e16ec1f08f711d223b2c76254419e8233447608ccf199651047a08c411c7a33446469469256638840c08671189e31245849139235636fc8dc8e591b422f0c2d591ad1bae010474b838f1966459487d8fe4a8834ab45db9440a5970a948c84bc1971224849314bc39e8238f466892b317862f045df8e9726f20e3c9659234a3732f7c5f191b8a3573d0471e8cd1191a51a49598e21030219c45ea8e5923562ea45b58b6316d24de474c94092772391c32d8f7b1d2e3dbc7a88f70a3573d0489c8e3d19a24acc71092c326f248d473191ab1c4234bc83351aba3562f0c5df8e97071e49ba8d5ce2103023922898cd931926323c6b2913123194b0e0c092c31f3150865db9420974732cc8b64cfd9926323c68f8d1d20123a4297fce21191a19c46d18da11d22396468e820b20cd44e689c8e3d26f22f04a348e2103024bfc7a08b6319a232349598e210ce2375c0208e9719fa34dc69790671b7e2f7c5d18e5899fb2f0471081811c914bfe2d591ac9747368465991d1a3a23faa89cd2351cc63b5432d91391e2a3d0491a8e631daa196c73b8e7308a633449598c4f18922e8c5db92fe97474aac6c98bb717463a5c0208cfd23562e240cc8ee524c546ae7a08ed50cb633449598ba31d2e3b047b88bf9235544e689c8f7a99fb3d046468cd128d23b0471089510ce2333c6658dc919fa37246d087831fd6170477d89e727213bee71089511df63dc267ece5917ea4bbc7e64ba39e823b5432d8e771ce6114c5db8d93174633447608ccf19963a0c67e8ed50cb639dc73984531d0638840c08fc5190249bc6a18e4899fb3dc463b8b6b19fa368465992a30f6e001c7208edf206e223c8c8926f1a864a7ca114cfd9ce6114c5c49262a04f368465992669f8b05ec65b8d9319a23e4c933861f136e368485a8e9f03323f1297fcd491c4206047244fb79e8233447608ccf19962e32620cf4119a23b046678ccb18824ab47db8d2f25fe3524813861112222c2471e8e210fc23dac6278c4919fa3c5471e8e210fc2313c6248e771ef618ac3958e9125564de45b193c71e5e479a67ec65b1daa398c91a8cfd243a4de4738816916c63a449e38f311a05409e78a8c4f189235248138e631daa196c94a92ab0e5644e47bd52959c7a38840c09379178216ac8d650279c7a38840c0923526f22f042d591aca5ff3d047af8ccf199633447608c41255a37c473e8e671daa196c5848e771c42313c62492ff243a409c5848e21252a3282813ce910c563dec9698ca09e633cbc74a52ff9612) (ReplayFast.packedGroup 6 0x2c245b18e2124a236fc72794411b1231e466892b30fc23dac64a8c91191e2eec9a28edb203a3b146468dab14561a4c165871f1d2e39347028d77231639c4614903119d53d1671e8b890cb63b54731923526f2393c5848b631c42494468b87e11ed6313c6248bbb27d23a546818f45209a3e0a903d2f5288231e45c4865b1daa398c91a8b091c7a4de47b5920728223d045c4865b1daa398c91a8e3d26f233449598c8d0eea3a5aa08cdb31712196c76a8e63246a2c2471e8edb26f1481e34993a307d63814903941127e236cc76d53f1a7e204ec1998f82a7e333ac73882af22b1481e7a08e3d1712196c76a8e63246a4de45dd92f5161233449598e210fc23dac74b8db31db635dc0dd8f82991b4bd4a208d891c7a2e2432d8ed51cc648d49bc9469191a3dac90393f1196e26dc48a8a91282e39c297acb890cb63b547319235161238f49bc92f5221e285476d52f59712196c76a8e63246a38f49bc8b0925ea37246d98edaa5eb510463c8b890cb63b54731923525e2393426a87b91c0e1a4c97a85731b122c2471e93791b6e38841378df11cb63dac6688c95191e313c6248ea71d8a42d48ac80251f423ac40a58dd119d64e645c4865b1daa398c91a8e3d26f227047488a9122714e6690e93991a2e2fac69f8fe2a5eb3d04668944118f22e2432d8ed51cc648d42b98e3d26f22c245b192b31c423dac6278c491b7e494490e92f51712196c76a8e631c7a48d49bc8b091b9236cc76d52f5a5ea2e2432d8ed51cc638f491a93791612443c50a8edaa5eb4bd488792f122b23b6c1f587751522381474b8ceb28230aa4a084ccb9976333e36b916897133d045848b8916d633447608e21199e332c97f92ad281a3d0478a8ccf1996334476092ff255a39dc7108b891c7a3b2c58492131d224de4739826f189e312469389c10cf64aac6838ffb1a2e45d2693cf411e2a510471e8ecb161215cc6678ccb19a23b0497f92ad1cee38845c48b6b26f248d47318e730e7e313c6248d271e82333c6658cd1191a51a476092ff255a39dc7108b891612484c7488e7308a6510495986711926323c6df83fd1cd239644d080251b5245b45d18bb520ea3a5a693d0671a3e349c6978d171a324aac7118d8f22c23d0ca208cd118e23c627a1c90b200e36bc3a68ae31a1a341c4218f42a81b3dec9458d2f1e823344a068ec09e87229c7a152819b524a0297fcf15191a39dc7108b891c7a3b2c58492131d222dac9bc944128d219c46688c93191e313c6248d9125fe4ddc78a8d9116d635ac7108c93191e31446278c4925a64a2c9558d1f1a4e27dc0b48c6920114dde7bd862b130e4ddc4c3862b0ae636446498c8f1aca44c48c68c2b1d8626829bbd2ab1a2e419c6df83fd1cd239644d08f1918d645b2761ceb5231131a64d0852d1d6a39ac8038c2b0e9a4e8c8e38c6922012e267a08cd11d824acc6678ccb17123dec7618e9715be3c32962cdbf0f4e396465d93ec9d873d0478a8c8d17123dec71e8ecb161251043498c7126f248d47318cd128d23b047108ad504de333c6658c4f1892481c7618f411c9a0d4c6468f71196e51a4a20920717123dec6388e7719a23b046678ccb258a3d0472683530f7232347b88cb728d251049038b891ef631c471e8ecb26f239dc6688ec11c4204046ef93771b7e4f1426b86bb216a33ac92c865501023a442f68fd2a78b3c5491a8e631c422b546278c49278a40da9bbcf411e2a377c72683530f7232dc64694692882481c6388e3d26f248d47318cd11d82388456a8c4f18924fb485a84d7278a40da962d2ad0dee4b146e4925f24b14b167108101258a1aec9218ceaa58b39341a98cb71c4204047cf839f248633aa761ce2f2746489c69b8d8925564ab49378d17090e3e047618fe2a48719542188fd8a61b033c98653c59bc24bb49e2926ea7db36446d093ec97133d04a20869318e232347b88e771ce6114c6689469256615cc5c48f411c7a3b2ca20869318e232347b89379246a398c73b8cd128d23b0471089510ce2333c6658c9519222ef46d992431e8251046688ec11c422b546678ccb1a6e3624962926ea4874f741f58e05248633ac3e892ef0e124ddc7e7874b176a2fd49568e591b421b5c9f64b899d2e481c71d87b91c0e2e22765cf4119a23b046678ccb17763b2c97787751f6e31047108951175e2f947e74c419b6638843f08fc09d9736cc7a08cd125663a5ca208ecb1cc62eec6208de1273e4fc406d8e771ce6114c760921724de4bb47418bbb1c421f845b38a151f813a0e7b88e831e823b2c731921724de3344646946925663a5ca208bbb188237849cf93f1132e481c63e8e3d1c421f846278c4925060a941f58eb51fd23bfc4858b0913ee4edc3a68b631ade401c7e08f711cee334495989151b8e3dea741cd0d1a822e24a068f7a97132e2464a8c8f02f63b1436b9262a42f3d046688c8d28d24acc74b94411d96398c5dd8c411bc24e7c9f889b7240e39dc7608e2115aa1f846678ccb1a9e46748cd8d2d026a37ac6f392171ee23a0c50f8cb7175e3ed46e48a91282f497c675539f9c422b5469b8d8924de15d48ce4c419e82388456a9469191a3b2c7318c4124de15d45dd8ccb19a23b04667929f233a34dc9f889b71a5a466c6a79441240e31f43f081351bd6379c90b8f711d06287c9a0939f175e49647da4c41991a))) (q (ReplayFast.packedGroup 6 0x16647dc4bc18146288c6aa90129c03028c7004f319a922edc8cc53e59a924f948cc4e2d9ce216249b04dc79a4e114c7398cf50082184474b8f7d1ce14ede6d29030a79f223c20893cf206d3fa667a904d0df219dc77a4ccf997636846674e8399ea2c748185217a83632dc6398c8519ea390481b8f930ef640c48ff809b22d93c2663982e524f23c2481b4c3f987a30fc8595121a1aa35048fd803509863fcc6948d531ece3bb2762cc8b1d8944a6894912104921efc35c8c8aa81f05eca07539f997636a48b253c59842083c7378b490ab231d467a904d196e514481893c51de9310663a8c5e9f6f3b0c6388cf5230e35d49e09030a78b36949e04ec399ea00948185337876a40c25b2c47d16ca33d482693bd25324cb658387691772353c8fd919d23364cdc9964c2b86de3ce49de513199ea4a648264c6986de454c67a904d1d3a2ee45fb8afd1f71314618c92a0a6ef470c8674f4395fa38ca83acc77196e26dc67a8f9f0ef640c46b69058974733d4826858d27320ed478d8f3328753c3e4058f0ea837376c67a904d014a506a649c803110a3a4a8bad3991b4245b27fdc8bb227e420a80bceff198a33041ce83a7086a405a955cd19051e4a9a6b9cd7321d54a26a348c992511349e67a91fb1eed39e66108f5f24e63f947bb8e790cb53b2e61094749caf37b45ea8e56a53b4abc9bc4ded8f2630046018ded1992333494e50339d2e33bc6f68f009ccb39949574c358f3e06e461a9032a06340c4a34540d98124bfe67a8ef520992fae5ac8b5718060c64147906ca51333bc9445139956a41da94dc18123f64a6ca2589d0a6674ccc717529ba5363d1c4738135177236cc8cd529b830247ec7a388e713a23bb494d8c0d01d2505c6d992a0a53736cc0c08f4711ce47ec4e8929b282e512c950529b9772060467a91fb13a23bb48268f47229a36cc94c929b1a6234bc84b8baf20f54e66a348cf51d1216745ea8e58a407480c79b4ea798fa38ba6f8cc77206d443e6988c0b2329505e0c091fb1ed2274490f90e2a7e3364c6c894119c4a39f479b4ee582f63b92826d4691d823264818ce89251130a66638cc91d923b02646cf2f26f14d161aa92229c33386471d4c8f81324a9a648cc01261633d47bb4c95979a2f4c2bb4f6b9802300c94e52b39ba225f479a830b1d21519e3329466a78f32d40d18c811f2550a64d08305285138f66b98e2e9de32f3c5e685faa30b33b46258f76a39b51a464e8c971cb2395c6f68e88a38f3d9471b52e996fe4ba280dcb6320353d666de8ddb1eb150fe600943ea27f245449e913ea41b30049064f559b5a376c7aa4f5b977a376c7ad5301978a2d9c98052e398ee0e7c971539d96c64e7296ac2a51b224b5268dcb651a354e065dc9380a49b2db468a924ca6bf363c63d935e9a4b34948e34b7396e647328e1cb73238546ee61f91ba986b30d48c24c8b986a322a5bacbd116e934465e88d1099df33bc3384e899d1219c28aed15d1de13dce8ae8f72a6972a449a551ed9b0e47b2966ced525994c8e5e39322a6072ee49815365976e4d92758cdb71d6138c66ef8e30a4cf202c93350278b3a409a8e9c43123a5506656f9418a54736849514e458ab23912a07cc77281d42de65f8e3d216d4c9e63d9326a277345c89d53258e124c9299fcbbd267d4a460679290a3af10c48eb5219977a4862797cbbb1e5d386e63e8e1a9a37346c9e351358e9644d26bbcbc91aed50163349404a6cf346c9b35409976e5022727cc7125e14db65b3936ca61f2d9c98753b9977a4ee29a0cc7d268148565fe9214a6ab16ac9aa52f388324bca668cd491c91483e5fb920e9c1f31ec7075271977249c28fac4cd23e94fae63c93eaa4a32d8c928532996da4ca298cc80b263148c65df9230970336f45c051db98f2476a721cc210e56224c6668e4318d632cc17290390c3e26dc85a8e7519a1390e6108d930e56224c6668e431c9e3c5c63b902699a3180c7924e4f912609340f7903b1e8b338c7924e4391262b0c301903b1c863c92903c80320e54d8e9b19006a55f4abc6f94cff9e0219c493a8cfe9fcb3f949c28ed51cf93f965bb8ed51cfa3c1a70bcbf71c2d51a66109468a88317d47334edb9a8e071c7424f15a1723cfc6218f14a50731c46c192829c430cac2fd5419915a19547ec4c499a8e4652733cae71ee93e9e4e286551f4d45862a285faa4ef46540628f3ca5633bf4449880b2561499e6cf8cb524cd4cd65db85ab23593dde71e8f769e834cd47a04ec79c7a3b1aa15ce3d2855343e71e8d0f24ee498a72bce3d1cad3a5e74b8f40a3f747ec7a04c539c7a314a829ce3d20a543d671e90f49e2b3c548b04f5f9ebe399a82ace3d20a9418671e9060a0cb38f483250639c7a418a669ce3d19a5313e71e90b6a0af38f482b50af9c7a42ba780ce3d1a1d3cfe79f8f009d833b047a052f59c7a1602945cb6b251539766a18bbf2331506e7a08cf528363bd291acf411d824bb474b931d19d92e261a38e589c7b308471e540596c63514a024e3d9c7a2e2432d8ed51cc648d49bc8e5d25ea3c745e28c4f189250645848b631c423b6c6278c491c7a4bd4a20869318e24e8c75a813f1fc93b6e90e8d4526054bd671e8b890cb63b54731923526f22c2497a8dc91b663b6a97acf4125ea31245c4865b1daa398c6279207243a3d1471e923526f2) (q (ReplayFast.packedGroup 6 0x396c1278e9324ca342c68c93b0a4cf33d493b94271dde3a5c6a78bb90d2631c47168e831b2238bc1f58e09209a3a745b28bc31852113409a8d971cc22f7c6b58b871612349c2298e7317ea3d647dc8d3114ee30ac8e08ba50f4e4164933915a9787398424b8b87161233d4826858d1dea379c0338bf70ce62e946158afd1f7130ae6908b591ed247ec3788a7721c62da47a44b65a4ee509c7418c711b2238bc75a87b719ea41345b2877b1bb249dca138e2d1b223a0c6388e2f07d6398467a8eef1d2e2f7c8268e9d1c1235ac69384531ce6365c6149059026a499c8ad8c2b06de454c2c48f4296cb3bd46718cdd206236847f64c2b977236cc8cd526798422dbc67a904d24ee509c7778e971d3a2ee469384531ce630e49338e712371499ea348cf5209a3a74a138c71170e2c245ac8e891ed247ec9629267074650748368d1920d5499e6108cf5209a3a745dc8b091a4e114c7398e770cb63b547319379245e34646d9919b1a260dba5efccf5209a3a7463886931772353c24b8b87161234845ac8f6923f62ed46338c610ce637647dc86f114ee19b4871911316d23d240a28db3233546e692a937a9ddf3a0c6388d911c5e0fac7308693092e33d482693df18ce32d47778ef4a7bf3c3c7418c711b2238bc72683531d6a1edc3dc90a719ea413481b8f9305ca3bd481893171b3e4fb47f586ef265b01f46ce4e2d984249dca138c711a4e114c7398cf5209a16346eb8e2d1cb6387475e91591ce22b7c74b8cb708623c6c91387b91c9a0d4c78790371f260b9477a9031262e1bbc9f64e2da4ee2e1c69384531ce63cdc7498e2d1ce22c2468c8b691be62ee467a904d25320a3c99693b11c4a093c9ef93789c5b30845849277170e33d47498d191e6e375ca13904d1c5a46e46108cf51772413494c9254a3734dec94c828f2762093c7124e2d98423af479b8df31772349c2298e731d5a456c7168b09170e33d47498d1916d231c43498bb9092e349c2298f6923f6501c1468c3907d6382412780111a1649948988e0d1f3a35148ce8e971b921dc462e817326463b5c07490f321ba437c3e88eed1b823bcc8dc4e2da6f244c492a4f0f99ea3c3c82653b194f64ec45b851b991023ea2a13cc21284e46e47168b09170e50547498d1916d23cdc5ef8d2708a639cc738926708fa30ac5b25267a6f2093c71292651a8a499c1b788e71a2644f44c292389c5b3af4716943aa37330845dc8d2708a639cc73b865b1daa46e46f98f3727e639f28dccc21284e2ee45c38d2708a639cc73b865b1daa46e475e8e7127e639f479b8e9317863514712824f26f211f46158b6497872e1c7498f3717864c84127937897873894932926711ce44f49e551b997724a6ca1d8d43233150566108d2708a639cc73b865b1daa396c73e8e1d0c2239c475e4bdf9842349c2298e731cee196c76a8df327fe3cdc73886111cf9499e5dc913123394c8623e8c2b16c94fce94d8d432331509ea138c2125362e1c69384531ce639dc32d8ed51cba39f46828f371d26387475e8cf122b20a3c8988b091a322da46f9929b1cba370c67a904d0b1a4fcc693845319ea37240bd85591d2e4de47a1933d26dd4fce9f98df326424cb45848b6917721dd47e05321a6f2199461c8c411692381c9908b091a322da467a904d0b1a0dbc2aa8c691a2643246f38dbf1ba632f43df5321a5ce093c71253f39d2e4fcc63b8cf52732390c9909030a7e73c6c8188bd727e5390e610939919ea349c2298e731cee196c76a904d1c4a4fc43958e4324ce3bd2996cb0916d24cb2a13cc21170e2c2467a8d2708a639cc73b865b1daa41347168e7d1a0a3cdc7498e1d1be62da475e8cf122b2509c0bd85591d2e4de474e847d265a4dbaa13cdc3170e2c2467a904d0b1a509ca348b091a322da46eb8b5519ea3a246a28a73264239645ef90c70aaa20bc3f48e1127cd509e712819920622f5c65d86d71ef23c6c9cd8db327e54cb63ec910526594fce6a38d1916d22ee48ce836f0aaa239c8aa8d13219245248d487b5129638a2990cdc317ae1b5c9908ccf06ca44c49738f3511ce37449f95321961233d4826858d1e364e6c973836f11ce4554689913d264246a29f0d46919ea010474b817b196e3a24826858d17aa08ec72c8f1b0dae3de2716d29b1c8d49de6108c1f183a33d469384531ce639dc32d904d1936488c829905722b2396c7209475177249dc7168c2124ee307460f90531d6a488c72d8b091a4e114c7398e770cb63b54731869318e2501c9418e3b27464a7471b8573243a2d8c78f93e09c5b3f9471680411d2e31dc65b86111ce205ec7cf8f9320620b94a1393c0a4ef30845dc8c1d183e33d48298eb51a4e114c7398c9b1cee196c76a8e6316122d648268f6923f616346eb927711ce44f47168fe50d2631c47418ec327463c6c738921d1a8e121c68b92391e4229cc97a527798422ee494d8d2708a639cc8988e770cb649dc6108d2708a639cc73b865b2446396c60e8c1f20a644c49388e37074e3ad476a8e6318e2360c9d18e0f243a4a7433492e6a4ef3f946a192769c5b4a6c6a19198a35710645fb8bbd013a2bf47dc4bc18efe3a5a67eccf5209a163467e8bc11e364e6474b844d17ea46aa67ed46919ea3a24826858d1cb218c467e8d2708a639cc67a904d27321e0c7168e9699fb3c6c5118e00a357) (ReplayFast.packedGroup 6 0x2b7c1d18afd1fe2431c9628f1b0986422c6d9910d1aed3fc656f8cf5209a29dc9b04eef9d2e3bbc1da8ff119e2349c2298e731ed2372439e817b073e4de47388ed716c64dcc463876921ba437c7798fa69fe33e7c7c9925f1e3637641728de11dae10c42618ec91fe20cbc44090a2a69734145db940b277a093c9bc503fa09e33d46859031207e34fc5848b8719ea396c7498d19209a16345b28d05163a4d2c78d8e97090e2bf404c8589257e3f8ca0e8a24a07f2c245c38e5b1d2640fc69f8b8719ea3a4c24b8d2708a64134638934b1d2e2ef456f8afd27fa4de461c9407051a38240088f9d1b921dc49b08a7b1dae02748a09418a07f40fc68253bd9b664ef29d2ccf5206137de14682bf1c1a37dca0351899dde3c6a5e0cb491c0e1efa5b2cb09207f026494b53fda7fa2c229a5ccbb1612346467a904d0b1a4f7c70d8f1b26f2121c97593d91fc5413e5c38cf51cb63a4c826904f1a164d2c81f8ec31a0a3d944e88f47229a02744e98b64a07f40fc5e08c21209e4d2c36b8cbb19322c245c38cf51cb63a4c68c8b691a4e114c826858d207e34143498c710ae6510c9f68e3b18823c6c3dc8e4d26f251649cf92eb1bce3e4470b82d9219229da5e0cd051d2e1a4c63885731c761ee4726945906a64c8477a503f8dae32ec5eb8dc3161234645b48cf5209a3d949c78179239e4de485d91a90cca156461c8c411b9a1eac5a4801121d238147039459199e3a7c88d89b31dea3e8464583c105523cd40a58fa1205e0664467903ea69733d481851218ae638ea620c6651881413e67a904f1bae3b0c682942113a23d1c8a6809d13a62d94818504f8332349c2298cf51ed247ec827833b185e1a4c8188d0527c250844e88f47229a437404e89d31de644840bd85590b0a3a5c9bc934b1dad448636b8cbb033233d4826858d1f423de41b280f11e36516473791211dea379c9908bc0a09f33d4818856b0332125c6938453209e1b5c65d856b03322c245c38cf51cb63a4c68c8b69092e349c229904d0b1a516466791691dea379c78d8d391aea36a46a084c31f220b648c482d90332349c67a90f311823dfc2c993a5161234645b487df1b6643229d2ce291fba1dfc9f08e97274234128c4c7ab07d631048c493791a0a36cc8649244a09f1ee48278dc10296230476b8f7f138a076c9d2803503323d949f09110a74b341463893a496cb375c67a904d23f616343c189211e363a5c8908e170d363bb2888d111211546e68ac824f237144c6530916898d349dca138e2d1d8631c434985731c7639341a987b919ea31a48989459206144c68988b8719ea41342c68ef51bce4c8474b8bf716ca4ddc6679030a6ef2ee467a904d0b1a3c6c9bb8c4898d3308493b94271c5a3b0c63886930ae638ec726835317722e1c67a8d2708a639cc826858d22b23af470e8e5b1d260a3c63494271d8631c434985731c763ad448583eb1dfe33d4826858d1a6e35146a38d3b1a163c6c728856b0e560e749b14c6998d2308467a8c29026a2c245c38d2708a639cc8ac8ebd1c3a396c7498d1916d20a3c7618c710d2615cc71d87b9177241349978dd324964e6c74e93191d2d492e6108cf51612349c2298e7322b22e1c75e8e1d1cb63a4c1478c2917723e34473914906de454c68c813516d24cbc6e9855502e63cb47618c710d2615cc71d87b91a9e3484826858d24963c6c98c8e971e8637246268ef91dad31a677a8de717be49548ce937b18d23a5c17284e320723c3c9bb52679842349c2298e731cee196c6a28d3b2407480c7125459997a1b5ca2c532182f632dc1728f9e97bf33d494c904ca49751a467a8c291a4e114c744924b1a72355c6aa8f911cb2298465c91689c5b49dc5c38e2d17be163467a904d1e36351c9cd8bb9264249dc5c38e2d0b1a33d48268bdf1e364e6c9338b6f16122d647b491fb026a3b6c0b9855511ce438c8a48d1906a218c47d78cf31b660904864532198524ddc6d9919ca4cf49dc5c394271c5a2f7c9338cf5209a4e6c990858d19ea41345ef8f1b1a8e4e6c7169277284e31c46b58bb91a9e2e1c5848b591ed247ec6158e091b6646740b9836f0aaa239c871914916d2346486490fb16122da468c90c922a634846cb8c07185232f482c8ba51762492c6aa917b226a034c76750fb81d2379a933cc210b1a33d48268f1b27362c245ac8d2708a639cc73b865b1ed247ec6c18d8f178605cc47390e3227a45248908e371ca2396c75e8f371ce24f2c7124bc39842163467a904d1e36351c9cd8bb91a4e114c7398e770cb649c48ce8e371cb649929bbc58d19ea413478d8de71aa6351c9cd8d4f26ed492e8678ff3155e470a615cc711c5e51a46a38bb91a9e2c2467a8e89209a16345ea8e59076a3a5c6158bd51a8e353c58481351db63d641b7855511ce4ddc5d7915322aa45246998d57218e3d0c9259134985730a46f38d531c2e2fdc9bb8c2b028a46525b2cbb91a9e2c240a281c518563ee29bbcb091a422d647b491fb02e6155447390e322923464890937697bf51a47169277284e31c43498bb91a9e33d4744904d1b223a0c71783eb1cc23bbc74b8e9d17be2d945e18c29026a499c72c93ed1b7e33d48268e9d24ee2ee45c38b0916b23da48fd8db3233605cc2aa90e316d23464863532198422ee45c38b091a4e114c739915922b63af492a8e1d26f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc547bf8b5b1dad4ed67c88f2f276a2c1a5adcae315460aa4927508d99ea41348fd858d26863a5c65b93df1e362c64511908c9e3f308458493ad26f22d8c70e8e5b1e0e349c22991fb1a163c7c9c9504f99e2349c2298e7322b2413c7168e7119ea310c70e8e5b1e0e2c2462c83551a1629ec08d929728762d6c584811b14f60f847738b0907c233d4826858d22a6344c5d78ee9184233d46648c2928c63a5c56f85891eb53ba66f38d5b18422ebc67a904d23f6301c46b8ef51dee33342768a5728c638d49a18e969dcf1a7452686cf1fc63cec698894316ea3b9a5adcf9116b6454c774808120613ba6a348d67188633d463a88a906aa342c5848e1d1cb63c1c08d929728760a343498a7b187647ec7748cf5209a163469b8d4d1c1e3c6c3dc8da3215637ec7db900a9dd33c842558ee928d222a463a8c3b19ea3a248fd87b91c124aa40088e591c1a3e7474b8dc9177a2b7c67b4ee9a80e462c6eb8d751b0643ac7288e0d1f3a229c2db8e971b923ba45de8cf696b733d48268d270b1a1a747f18eeb1e7634dc6a68e511286383c78d8f7f1d6a3a0c19a8da313fe2d6a67bcbf519ed3ede80889ff1d452d6e3db900e9c5b308467a8e1d1a4e114c7399159187633c4826858d1c5a32ec36b8b5b18ea22a433285591f3a1eac5a48011041e43a470392a920f2382474f8e6f13663e446e984791f6e322c77a8de71a0a052ca288d5b176e3e8474b8dd70f062bf495f8bf726b23ee25adcc431c3a396c78393ad26f22c245b18c8d19ea4eb49bc8e1d1cb6324c6218d2708a639cc8ac8b5b1a16066471686d719763c1c61d8cf11b2a41347b4858d0ed21f6479c90dd22060cac7798f411ef23c6c799943b0d2631c47618d8f27463ac43dc8e0915ee270483c94271efe3e446e994469c5b33d4818542799ea37243ba90751d2d2d6e6108b09275a4de45b18e1d1cb63c1c693845323f636c478f8b5aa09f2c2468b83551a153b765848b63176e1f6458392532206431c6958edca4ef30845848cf51a4e114c7398e7724ee2e1c8278c2124ee125c67a8d2708a639cc826858d1772509c3498c711c5a3b0c2b98e3b0f720fac75a8e4d121631a49028c211d8631c434985731c7638240088e4d06a60fac87890ef1cc23bfc3dc849719ea0e7421a8d83272a40548799397271235c4460903124ce308467a9031073a2ee424b8d2708a639cc826858d1bb63a743a58f1b027a333c77a918f22b232e4339925522d231949bd898328cd499e74b8cb322d2260c7c994511e1e46c2902d2050ad6363c87990312532499c6108d2708a639cc36b91b8a4cf499c610835319ea413465991651afa36948038ef511365142933ce970e963c6c66791b8a40b51a46349277284e38b47618c710d2615cc71d8eb50f6e0fac3dc8d6b17722e1c5848b59183e33d4744904d1ed247ec2c6920524ce40fc6109277284e38b47618c710d2615cc71d8e09002239341a983eb1cc22ee424b8cf51a4e114c739904d17be30849338c1f284e3b0c63886930ae638ec1f592051d4a1ee46b58b871a4e114c7398cf5209a1634a068d97196a40c46d2916928b229848ac8f2d23023e4475e90b31a16364478d939b1786355c19088e7229238a25efcec900ce2f7c99082e522b219cc92a8c6526f6138ca33503f9d2e3a743a58f1b1b2240fca068135089a3a146cb8d9f02e60dbc88290b321c6454c68f917f16d218ac7f5900f19ae37747d78beb2646185c7e78bdb2262396281fcd2708a639cc67a903f22b2333c818503f9842163467a904d1852379c5c38b091d7a38746858e5b1a2e3a4c1478b6901d24c8a827ce5328ea3c748bc8cf122b2396c7498bcb16d234648278e51073a10d481f9379271e332c5c38e5b1d262c246c28db1177610d41d3839d16d2125c5aa8d2721b22eeca0593bca1b3341463889f72746493c1f58eb51b66370477f890b202a4d8c48a94031bba2a747e08f7f0ed22c1c86b90d921c24ed48d08d112091332e7388ccb1a0a4f84818538fa8d2413c67a8e51207e4de421a839d16122e1c72d8e931a322da469384531ce645646788b551d1241342c68d0b25d64e3c6828ccb1ce24f648c4946916122d5467a8bd716ca360c5848d1916d2349c2298cf50f720fac77f93951ae24f6c6df808122963e441ad907aa7b751a465d8bd716122d549ed91691aee4d825b2d283194e0ed49ed8d771d2d462672c87a7218e2c1c3f48d7727ce3a5c6a69188a7c306645dd8b091a42349c2298cf5209a16345eb8cbb0dae16ac9f091ad13a205e47a391c32176431c03291a926de3de478d8d571a96433a927cc7113ee493a9b0c3b51d2d332e6c18c71074e33d476193dd0f720fac77f9395206235c4665503f886a0e9c69384531ce6456467a8c39049e342c81f8cf5206231d421a83a7170e33d472d8e93092e41349b08b871cb63a4c6c18b651a094d865b28d051c360a348c58e9707d62ef456f8afd21e6370453d858926c23e5281fce710cca156462087ab169243a49cb8e072062322c65d86d713654d869b0910900b9413e5848b871cb63a4c68c8b691a4e114c739915919e2413c738903f269615ac69384531ce639c48ac8cf1092e2c2467a904d0b1a1a4c63889f727460fac72690f306a637041279379274a32ec01a8eef28d200d45848bbb18e233d4744904d0b1a) (q (ReplayFast.packedGroup 6 0xa948c88de128363fa474b8f1b0eea1d2c7a14e1f9e564f8a78fcc2119ea387472d93e328763c1c5be92231e3e1a4c6c48c73161241342c68e1f1b8a4ec49df8e831a2e4fa478d80651a9a121c93b53b1984250ec9f18e1d1cb6488c0718f1f0d264eb46398dbd1a4e114c73991fb1c3e393c9df939322b549de89e8f20a7c7308467a904d27c6394c5dc92772532495293bcc2127c62c249ff927726f24ec468b8355277d4ec661093e327fe4de461093e31ca63af49d8943b2536391a9d8cc2127c649dc6218355277e0a3467a8d2708a639cc74588a918ea4ec4826858d1d9a028c0918f1b244238240088f9d1e5a3e446108cf524ee310c9f18ebd1c3a396c7838e5306aa4efc7c088e7227a25cc6a28d6b1b2a41342c68dcd1ace4c946108cf524ee310c9f18ebd1c3a396c7838e5306aa4efc7c0855502e635141468d2708a639cc74588a918ea353c5848d21209a16346dc8d832386383c8678eb51c1234e43db80111f3a372460780a31e363a0c7744c0f98424f8c7298cf5209a4a6493b8c431d7a387472d8f071f02444c05b8555218a05cc4b98b851c5a303c3c453259ca216dc7f080a31e3636449108da323761ee2796cead0ab23cb2766cc2127c6394c67a904d253249dc6218ebd1c3a396c7838355277e3e0488980b711ce44f44b98d45051a349c2298e731d1622a463a8fe10b6e2e7c7288b231b0637247668e0ea37746ec8594ee99ba22c5c80783351efd4ec66108cf524ee310c9f18ebd1c3a396c7838e5317722c249ff904d25320c6492a937906aa4ec49df53e3984249dc69384531ce639dc78f8f1d18422ee469384531ce645646788c4319ea39dc32d8ed5209a3da42c6929927c63ba479b924106324a840b9836f21ba437c8a98ef3264a308467a904d2532349c2298e7318863ba492083192542239c8a48f3727c6456461d8cf10b1a05ec65b8b9b184251a465b817b253630ec6ca8b0919ea349c2298e731cee196c76a8e89209a163423c8a711dea379c7c88d1d21ae36fc1058e591c8e248473e907522d635d49d04b9b9736349c2298e7322b232dc61d8cf1161233d4744904d180e3bd417293ab28d232dc0bd8c771a3a435c6df820b0f7e3964420892119c94eae7c88d67061644a4a148da920612e6e6f38b9b1f224eac6108cb718ee33d482692991a4e114c7398e770cb6163416588411c9a39bc966946b12fa355c714546b9e364e647878f92a7571efc36b9030a64b3a5c9928ed727562fdca358afd1f7201043a58e7d1e36489c3dc8ccf20614eae6108cf5209a4a6418c92a1222605cc4c68bb9253630ec69384531ce639dc32d8ed523f616346f38eed08f21b8422690a52756375c7618e7d1a862fc479e53ab997a161467a93ab2061390e3c19030a7bf33d44909030a8d730845dc929b1a4e114c7398e770cb63b546eb8ec31f7239f415b8d431e794eae36b8da527561efa7dac97d1fb52e6e61d8d670616369c89494289dd34f8c69384531ce6456461d8cf1170a37cc7748c21170a2e6c6218b0919ea349c2298e731cee196c76a8b630aea4e747da8b9b19ea413494c8b0916b23da48fd93e928d62dc27dacfb518e231dc73e8e9727be3c1a7dac57516124e745b18b85173630ec6ca8d2708a633d4826858d1c4a3ed49478dc90eea2a4474b8ed7196e390c78d93fb0d2e40c46b68921216250529fdcd2708a62a4476b814b055233d46e4819927f633d482692990aea4a84882814f131a14043be907f27e636bc6eb8ff5284d4fee7bf8af727f60664a2f53fb89aa4fec8184fb5984215d4584939d16c62e145cd8cf5209a4a645dc8c3b188636545ac8d2708a639cc73b865b1daa3da48fd8f07219a39f42aa86931d864e8c8cd8e09143e509c7da4ee9a6f231d42ac9467241a004474f87ab1c0a349c2298e7322b2156433288a919ea413494c8bb919e22c245ac8f6923f635140cd8b7102e60dbc473910521ba437c871915322923bcc4c68ee91842083c7378b491a4e114c73991590ab231d467a904d196e4f14a288dd719fa3b22774ce97264a3b5c0a58ee919e2349c2298f6921ba3bcc86f93251dae33d482691fb1bae33f47648eed127e2fdc8178fb91baa233c2cb8b5b20fd3ba67d086d720612d6e4a18f7ea7bf1dd494754158c3e497a9f1cc21170a2e6c67a904d25322ee469384531ce645646218b0916b23da48fd8e7127c62e145cd8cf5209a4a645dc8b0906324a84a0a836f22a633d482692990b1a3b9c82793df1d2e1bdc5ad53df86de454c67a904d253216349f98f1b209e4f7c74b5415a82a3cdc7d893b124194f8e92090cd0aaa2dc49068b63122a4f8a9d8cd1727613ec65848b63029e24547d84ee799ea41342c68adf08623a5c5adcf1b27bf32dc9ef504f8b123d0a716d1fb234a48ec77653f391ce45240b991fb1a8e33cc8098d5306a23bb2a0acc211a4e114c7398e770cb63b5473e941527e548366f98e2506aa4de286bc555218605cc86b88d724192e6e67a904d25322c245ac8f6923f61f645cd910518a13c7e6218f1f1612349c2298e731c5a39c49d6904f26f2310c70e8e5b1e0e2d8c5dd940b1b664bea78fd43b18e21a4c69384531ce645648278b091c5a39c49d693791e3e4e8c75a890b1b1e27dc5b18e1d1cb63c1c6788db3122a3cbca0187691e720cac8468b230a02) (ReplayFast.packedGroup 6 0x39cc73b865b19ea41342c68d4b1a7a3c6c71c8e371fd21d348c891550f46505c5c290aea217442c8669417248a465c1cd9370a86f51a469384531ce6456c8ac8cf116122d8c78f8bb719ea3a248fd92231e0e324c5c292fb286e502c8258e711a5634bc9f0510b96c62edc6908bcb1a32200c80e8fc1248a22ec863910b21914f869f08edd1cb1456e61093e30e46326a9dfcc211e3e2edc9f18dbd1612349c2298e7323f64efc6108f1f176e2c246908d2708a639cc73b865b1daa398c8b18c4322b630845c38c431e3e2c245ac8d2708a639cc73b865b1daa398c7b491fb24a630845848d1727c606d45c38f1f18e633d469384531ce641342c68b6919be02649bd913b22b241ec6e980e91bce32f497294691a4e114c739915916123c7c68b8bb727c633d474480a327ca371c5c452e59e3636347f4931725c9494e917907126f227e489d515b9a16340471290b91d7a2f2c5b48d191e6e4de472d880322b605e47a390c9218e019480e8fc11176442a9dfce5f22b23af49ff93bf1c3a4de46a48e5b16c6494c6468f06a21744fc7a4515b98424f8c0da8f1f19ea349c2298e731cee196c826858d1eca38dc21a91551e663c6a8aac3a727c6360469384531ce6456478f8c7319ea41347f4919116823e1480a813d1dea40c46e393349e3f30849f18b0919ea349c2298e731cee196c76a904d0b1a3c7c6218b8722aa34dc6c58d891b1a39f478d8f371d2637cc7128d1922b64de497580a322163f8a8add3e302ba3c7a70fc30b21d545566108f1f18864f8c69384531ce639dc32d8ed51cc6455470f809913f248bc8ad4e1f9842455470f8f1f18864f8c69384531ce639dc32d8ed51cc6458c68090b91006456e0ae9378a2ab30848aa800b1d6a456c67a8e1f1e3e310c9f18c7316122d6469384531ce639dc32d8ed51cc6458c826858d224638bc7278fc71bae3a0c78d908d170e2c245ac8cf5209a3da48fd858d1a2e028c6a68fe30956289441790e3220e2da486480e91bce3bb490b8e00a11b342c680925b1d7a2da45dd8e710dee24547e087690fb2019479c9107228242347b08fd8a24730848aa8b411cea3e1400591231c061e8c8ad8e1f27c63c7c0da8b871a4e114c7398e770cb63b5473e8d051e6e3a4c6f98e251cda40b46108c27184a33d470e8ebd19e22c2468c93e31a4e114c826858d1b5a442c6af91a91842349c2298e731cee196c67a904d0b1a353469f8f1b1c6e405409e8ef520621e0ca2c51a99fc6374405181231e363e447f48da31fd61e0c818502d82ba4de2736cc2119ea387475e8cf1161234645b48e8f27c606d424b8d2708a639cc73b865b209a16340ae8c5d26f2442c7368d4d1a7e3c6c71b8fe9074e405419a813d1efe3bd47648b17197a485c08a93171ba63d4c05b84229cdb349c2298e7319ea41342c68fe31cda374453d80a3185e39c478d902d20613d865f78cf2a05b1e0c36b8ffc9cdb33c42298e731fc639b48168a7b1efe36bc73888c120a1442e5dd8d1916d22f2c6908a250d3a20bc79c8d1321923f0480e913f1176442a8aacc2119ea387c9f18f1f036a310c6398b091a4e114c7398e770cb63b547319163209a16340ae91911b663784a0d8fe91d2e3c6c3a59155177a2c245b187751e8619b48868fc0a2ab4de485c922f16d235340518b091a2e1d2c7f18a250d3a442488391551a26413c7b090131aaa46a28adcc2119ea387c9f18f1f036a2e1c6398b091a4e114c739904d0b1a456475e8e1d1a1650ec72d8e9323d22da404c8bbb22b63ad400591911bc2506c7f48e971e361dd43a5933d1f81456e5848d2708a639cc04c8d1727c631cc67a904d0b1a38bc7278e8322b63c6c53d93d92609387e9f186211e3d485e9f18cf5209a163451185991e363a5c6cf9399242d3c7e61093e31a4e114c7398e770cb63b5478f8ebd1c3e308469384531ce63c7c75e915927c631cc67a904d0b1a36243498ec71d6a371470793a32316393c6eb8e831ce23c6c61093e31b7a2c2469384531ce639dc32d8ed51cc647ec37b8fb11a2e4e4c6a68df3255e49045c28f2109562894417913d220e43144518e2d1632288c7764e2d823635347b090131aa638b27d8cc210dee2c245ac8d2708a639cc73b865b1daa398c8b18e2524b649045dd89151f621da43ec80651e72441c8a0908d19e62fbc7ec4ec79842349c2298e731e3e3af49f18b09183e307467a8e770cb63b547319163209a16348298b8501c61c8c7638c2119ea002c60e8c1f20a6349c2298e731e3e3af48ac93e30e46038c5c28d891b7a39dc32d8ed51cc641348fd939323aa3b9c63992f1190a35ac61d87b91c0e42a475a8d89188e315462c93b328ba4f4c36b8bd921693b9e7388ee718b24edc53d8b091a2e4f8c67a904d0b1a3784a0d8fe91d2e3c6c8278d4d24ee02729dbd2791dea32f49db91b29d8f47cc85c937916c622147638de128363fa474b8f1b0eea1d2c99e928e9d8f2c245b18cf50016349c2298e7322b230ec9f18d891ad633c46398c85209a49e48c88c5918aa3bd42c88cbd1d8e46cc7278da7276a39c270fcfe51cfa3cdc6f98f2b1842349c2298e7322b24f8c6de91fb1b62038c9c9533da67a3d0a78fd3e318e62c2467a904d0b1a3874a1d8e5b1b12488c78380e316fa3c7c75a800b1c3e4fd49f487d900ca442489e8eeb1ca2))) (q (ReplayFast.packedGroup 6 0x274c2ad914d22263b6c9aa8e7d1a0a2c2479b9475285a484471252039a4e114c7398e770cb6362c6c092029aab35540f491c0983335541fe91c09eb33c7c5fc8cf5185211342c6904d1eb23c6c34d8fb90de23da48fd8c191e3e1a4467a8c290b1a41347ac8f1b0d362fe42268fb9013a45248a9832b14ee2db455a8b8b1b66432260cd21f21c62a3437083511f5d2e2e7ab8b8b183200b27accc291e3e2fe47ac8f47089a349c2298e731cee367c66b8e5920d637847f48fb921ba51d478e86f1013a44246788e5b1a0a342c90f869122822c2468b8b6b26be39c4710927b22723a0a835cf4718523c7c5fc8f591cb2335c8358f4719ea30a478f8bf91eb2396466b8d9f1d12390c8b08dbf1e22113478f8bf91ed247ec6e88e2119e21a4499f935d1d7a2c243788d0b16b22d7c79092331fc53c467f587b716120ff4a278cb922d945867218d9f1e3e2fe461491611b2251a47f58e2119e21a4499f8ebd161229dc6858b6b1a2e431a8b0ce431b3e30a42268f1f17f2349c2298e731cee196c76a8e7d1a0a2c2479b8e1d28ea2dac7128ebd1b1a33c48b08cb91c423fac78891d10b82052c36b91bd1dae374c4ca848324023d6a8b0ccf5206141ae835916116113a0e7418e93151a1b84a348faf1bba403a9dfcf1f0f122c8c55a86e11d2549ee7b491fb023648ca9afc5bb14f63f528b0cd9f1d0645847f58fed112e37449af8c291e3e2fe469384531ce639c441185bb1eb602748a08fd4a6bf437463c8e2f0f723ad485390ab1bf6002c1e78ea32322318464d8c5918aa40ac9f19317202232a46cd51618f6e3ad47419226a0d73c7c5fc8d2708a639cc73b865b1daa39f46828b091e6e38745b58e251d7a345c73888230b763d6c884906a9cb3349c2298e731b1a3644a3a8d04a467026487154698f6e3ad472192269c433c7c5fc8d2708a63744315875b1f223dfc2cc8691267e151408a91531c413c4669384531ce639dc32d8ed51612345c6c68e7d1e6e37cc78f8b6b1c862fe47f587b71d1e44543368e551b9206ec7fc866526f1390e67a8e4299af30a478f8bf91eb23d1c69384531ce6335c7418d051e2251d266bcf4719ae51a46c98d9f18523c7c5fc8f591a4e114c739923319ea396465c90309cb3364c6cf872b1fd61edc75a85c118523c7c5fc8f591a4e114c73991bd1cb245b4a2c8a6122c2170485687231f354586a3a92271a09396667a9030a46748cc78f8bf91852349c2298e731c3a51d475e8cf11ce2208c7ad9153065639646e8805702d23dfc7c88599022a4582919ce5b1a0a3cdc6f9921f1612484486e8e7110463d6c378809d0cda4504919937926be3ad43db927b1fd53c4669384531ce639dc32d8ed51cfa484293dcdd124f548ce8868f1f16d63da48fd92331aee438c5c59114a42336c43108f2aa4f7349c2298e731faa39c272ccd931b3e3fac0038edf0f6e3ad469384531ce639dc32d8c730c42464439184111b8a3f927acc1351eb151a65849469184236fc6c98d9f1e3e349c2298e7319ea3a241fe85bb1cb232e47b691d11d061e0c6828e7124f549666109258a8873084a21539398424e4a64dcc21193545e66109178a8eb3084a3a4e5f9842397a754cc211d512e866108ba0a7ff30849ff4f1998423c629ddcc2127754dee610937aa3ef30848fb4f7198423dc273bcc211ced417e610905e9e2f308478b50b5984242d2897cc21225d447e610911ea89f3964a344f7b98423dea691cc2117a62f348ec8f70a4ab308492a4ebd98423af286ecc211ca53db678f8d2708a61cac0b48f6c99af3084a348d9f1e8e33d4614844d1e3e2fe469384531ce63a246f08fe919b2335c7dc86f114ee027433690bf22263a14729947519e2396c6828b091d064374a348f1f16d63a0c6cf8d2708a633d4744943d1f2205a48058e5907fa348c6999114a1bb43746df83fd0b7648ac72c8e711aca513a86ecf1f21ba1a446d88bf91e3e2c245b58f37221a445433792111e224e149b6920ca017359494080811342402a7a3cf1f17f230a42268f470d2239527a3c09d1e8e46629f1ccbd23793c7e78f93e3277e456c7a38f31277e3c7c9f18d2708a639cc67a8dd70082184474b941b221650da825ce1d2817396c749515b984233d469384531ce64efc8ad8f1f27c6502c6eb80410c223a5ca0d910b01c6326aa05d3bf1e3e4f8c7988c21277e456c9f1940b184233d469384531ce64efc8ad8f1f27c62c2473b865b1daa398c8258c2128d2349c2298e7322b2274404e8cf5277e456c7458f1f176e4f8c6398c1f183a3a2482691fb0b1a4d0c8d58f43209e379c7768dc91ce232f422694671f721eac5a48bf521d243d47038e5908f2372a825ce9720961ffc3328e711b66038c94b921ca097349c2298e7322b24efc9f1915b1152307c60e8e0d0f56038c87a540b81c6326a885c8a922b239c43328f549e633cc40718c211a4e114c73993bf22b64f8c73b865b1daa398c169921ca86f30849f193bf22b6038c64d515ba77e05749f153bfa7c64efc3108c21277e4f8c69384531ce639dc32d8ed51cc6456c39192aea2b74efc78f8bb716122d647b491fb26f22d8c8ad94371cb6442ca348d2708a639cc8ac8cf116122d8c78f8bb719ea3a24a05904b1ce234ac6978d3d27c1442e646910b18424f8c6c58f1f18e6307c60e8d2708a6) (q (ReplayFast.packedGroup 6 0x39cc78f8f4719ea454c74b8d2708a639cc73b865b1daa3d647128f371cfa335c8184f47a8ea4ccc72d8f4699273c7c94c8b0916d6349c2298e7328ea396c5dd8a1519263f0285fccf522a63a5c69384531e8e3c7a7acccf522a63a5c9ef8cb51a4e114c7398e770cb63b547338e7d24213d1e271806d26f23b5c649930e9ccf32047338eb51c9a002c1a98f472321443670e8d0b1cb6484284fca231c01442667a91531d2e4a6475e90dd283650ec66b9030a66733d48a98e972532349c2298e7328ea341463e9332a2a7454c614859922a630a4226910914ee2ef49248f1ea2a7442453b8bbd1e3e33d4826858d1bce1a4457e8de4a1a3001ca348edf1a2551a669384531ce651d4a348d04a21347ec884859908324342884cbbd1e3e1a4488491fb19ea1c948688f69243e2ad4866844d17f24cfc3709153151a427c195858d209a379c886811b16463d647b4921f23f63c7c55a90cd02362ef4348872521a22fe499f86f1217e34b469587471e9222ec9ab4f5997ce3d62886cbbd1e3e1a447b4921f23f6442455a90cd17f21c94868933f0cda443485f90bd243e3da48fd9413251942f65c392991a4e114c7398e770cb63b547319163217a4a749bc90b90e4645e285ecd2708a639cc73b90bd1a4e114c7398e770cb63b54731916301c60b4c68050bda8ea3c7472d920b1e6e483285fcf1f16d62c22884cf1f0d222fe48fd8cf52212434499f9153065619b42c6904d1bce42fc85e90bb177a487c7b48bd521be43345b68db326523d4c0168d2f1a3222047ac8e9b15be469c2bb50df9e3e1a445fc91fb2212434499f915306561bc486f90d3089a42fc85e8bbd1ed22a34370802d213e2e545f88bef1fa2087c74d8ea1174e0a52884d1091e3e1a445fc8bbd21962bf47e7866d1a6635645848f1f16d616ec88a4d599e3e1a445fc8bbd2196356457e8fcf22a60cac04e91450de2356c6a990bd1ed247645cc90df243e4c3418a837f005a49ec80f51d99d363a848ec5109977a3c7c5fc90cb23f61a4457e8fcf221234cc90f8f69219a2db46d99076a5d33af470e4f3d8b563cf25ccc789173217ea8ecd0bf21760a548ec8b6b234d4cc67f58cdb201d4a6667a904d1e3e2ee494c933106de4ba47439215243e3c7c7b491fb2192444c05b88e7228a44f4743939b1bbe33d48269299242a42fc85e8bb91d123c7c7b491fb131a0c647648319131a02dc743939b1e1e4e6467a904d2532503491d86e1196a37440168dc90c6242946ee8f250f6e390463b8f929d933b248688bfd23ea426c6988d331a723564a278f450a020c545cf8e9b1f5e3da490a90bd1d3632cc9cd8f1f1b92127429b8a151fc248f478793991a4e114c7398e770cb63b5473191630c3e17047c990391906338c42c93791e4a4c448ae4faf8f123ebc58485bb250e407a7d7cea123b13d16743939b1e1e4e6467a904d2532485485e8f1f1ed200b42118dc9093a18046e88e9b247a187c2e08f45207143268668b6d051e432468c8b08a5d3454c74b8afd24914cc667a904d2532485490f8f6923f6314499890cca47b32cc743939b2732485485f8d2708a63c7c8b48dbf247a201c5b58b08a47b333c040923c9d0f4e6c787939919ea413494c92151b7a487c78f8f6923f616346e9872512062ad46f390d1219a32d46cf8e87263204d43708b8718a20c6497485250c3e17040b98dd11fd63c946c98ddd1f5e376481b8c831fcd4e6e67a904d2532485490f8f1f1ed247ec2c68f1b2736444c81d90cd131a482439290d10dc22e3a904ccf5209a4a642c68f1b243e4e6c4c69113242a48243708b8f8c620d44852520999ea413478f91fb18524824868503ba42a3c7c5b68ab5051e432468c8b08a87f003468e943ea07340e4635903aa737163467a904d1e36351c90a8bb91e3e3da48fd939b1db646744c690d1219a2ff46a98b8f219548566d98cf5242a487c2aa8bb9209a3c7c7b491fb253231448ce919b170634c409a9448a73733d4826858d1e364e6c624521599ea413494c85551b66485288bd09b2396445a90acbb919ea413478f858d233a466c90a81351852379a998cf1f23f62ad414793309a27363493c4f619e3e16ec2c68cf5209a304c6148de71aa63c7c5fe843116321bdc24e872521960e5c3ef8f611f7945061da8c7d1f25304e2188f1f19ea304c37b914098273a5c5fc91c5013a452437b9134a2834504a064d559e3a342a9f9ce4d06a64fca8e2cbbd238945068a08f1f161216ec5b5843113a61f7c6aa8c131a5e344a8a0c43118520d445118cf2a7e70afc63e84d7206d35565fd8d549827304c2188cf51d12513c5848c2927e632d478f8d2708a639cc73b8c7d076a450466b90dd1e3a33c48358fe913a6453ca168d0b1b1e38bc72683531f2640dc6e486bb1715304e614843116123c7c5b585bb18264fcc69384531ce639dc32d8ed51cfa3414a3a935f238230a42188351144633ca9afcf371a9a48447124c13976e352c8cc8179229a431c4e98d331825450678f8b090b7630a41a88de119e6274c24e914f1fa94fce6ef8cf5209a3b6c9cd93f29fd33c7c2dd8b6b1852304c69990c6a0d730a41a887df19e6288c6144cd79b1231f465a83b51c5e3ad4726800b06a646447a3c88f206d2e2e9218ed69827404c6098fdca38330a478f8d2708a639cc73b865b1daa) (ReplayFast.packedGroup 6 0x1f7c781935b105e1f7c5848d210b1a33d48268f1b27ee379c6a98f1f17fa354490f90971a9a345c3928b190146426484a8fdb222e34d493d86e51fc13c0e75e90dd221a353458c80a31c51425e678935b160e3c7c5848b6b0b1a33d48268f1b27ee379c6a98bfd22a63a5c94c8d2708a639cc73b865b1daa398c8b18e890e4a2c6484b909922a23c0c7598f91287e37247b08e7127be05ec271806d09063b5c6df83fd26da513c9bc8cb31b5245e485c941b1b164b22a1fd43f19ea41342c68f1b27ee3bd48a98e972532349c2298e731cee196c76a8c131e6e396c73e947518fa430c6aa941b1c5e3ad4726800b06a646446749038982738946f9858d19ea413478d93f726b62c1c77a91531d2e4a6469384531ce6304c6c58cf51d1239e4a278cb31e15304ea3a8c931cb64de41278355244539e667a8bd7206150fe9ad81790b1a33d48268f331e35355669384531ce639dc6c78d891aa9430e67a9336a6b73c7c2c68cf5209a3c6c9fb935b1bcd4e7e040939ea1834304861943ea77f3f745f78fd6a6b72ff49ad53f79a4e114c73993f7277e2c1c94c8e791826504467a91531d2e506c66b5411a2f2324c9bc4c139cf22c2467a8c291826349c2298e73282208ec8848e7127ee33c49df8b0722a63a5c94c8e770cb63b546828e7d28ea3cdc7be8fa31be648ac7c8937920d238946c58f469cf3349c2298e73282208ec94c8e7919ea30a46098d2708a639cca08823b221239c48a98e9709c63c7c5848b6b19e24efc28b8dd7243e3da48fd942f1b663e4468e8a2312fa1514759923b09da01e47a990e29cf3341473c9474a7ef33d481850699a3a353419090689cf333d40ae80e31cf141a678f8b6b105e2c1c90f8f6923f64fa48348fe30dda438a9f9ccb527e54efea08823b1bae33d46148c1322a63a5c65a92991a4e114c7398f1f21864efc8848cf11ce24fdc67a8c291826349c2298e73282208ec8848e7119e2430c78f90311f463e447598b08a7ef51d45848d051d6631f47178f910f72369c8989030a77f33d461490c3282208ec6098d2708a639cc78f93bf1b12341470e8b091d7a3acc6788e711f223e8c81853bf99ea30a451190c3282208ec6eb8c1322a63a5c94c8d2708a639cc78f947522f243745848e5b1a0a33c47388eb31e6e363c7c88e2501464efc9bc84e3285d4efe94c8d2708a639cca3a8e5b243e3c7c7b491fb2826285464993f7277d50be2b98c7d196a3324a17857318fa37fca218c2f174150be3498e3b0f720fac726835317423e4c66c8c21285d504667a8c291826454c74b8cb52532349c2298e731cee3a2478f941117f6513c60c94751e3a437472d8cf11ce24f7c84f924d2299427e69384531ce64a6460c8e771e3a30a460981790fbe2c1c799943b213e342c6c78f46983333d47448f1f28222feca278c291826454c74b8d2708a639cc60c93df1ce23af45d18e6702f1306667a91531d2e506c6408e891e3e50445fd944f196a306481b877b225a33d474491531d2e506c6408cb5183240dc3bd86bb1f263c7c750941117f6513c6d28d6d1852304c6cb8d2708a639cc87f83f7008a46d47cd8fa31ce23efc0ae8c9aa25b36946b68d9718b246cc62b912ca1ff43fc26f9182983333d48a98e9728363a2478f941117f6513c6d28c29182632d469384531ce6187c8de8c191f4602547388c9b1d7a18846858f590fbe427a60ccc2906a2349c2298c1919e23e4478f8a2312fa33cc3ef8b0921863aca60cccf51d123c7ca088bfb289e36948a98e97283632d430f91bd215a3a846148ebd1c3a335c6828f3302f23e6c3918f58a8232c2467a8e891e3e504460c944f21aa430c6148c131a4e114c7398eb32406362c7ac8ebd19e23e447d18e70a40750448618f1f19ea3a247598c19289e36948a98e9721aa506c65a8c291a4e114c7339203259229847c88cf11d7a38748a48e1d1a16396c908520398524354a088c131a4e114c7398e711d7a38749014fa39b4a35b467a91531d2e506c6408cb51b2e4f7c7be8a6122da45a48b58fa32366187c04a8f93206e138c3bd917d20b13d6670e8d0b2293396c8a452c9990245b48b4800b0c3e4b22733ccf522a63a5c6098d2708a639cc9ef8e711d7a3874901ce5b1e6e45249088e24a1ab504467a8c291826454c74b8cb52532349c2298e731cee3a2478f94751e3a43745848e5b19e239c49ef924d1832513c8a6cb09218630a469384531e3e3acc7c88da72292342c0cc89c114c23e8c1cc80f11ffa30b475c51499446487c78f8f6923f64522926cc291a4e114c739929928ea396c73b8f1d243e3c7c7b491fb249a34dc6148d2708a639cc94c8e771e3a51d46c28d8f1ca234145578a31284227448a690d513a63d9c6948a231fe549366858a232293427c051845f229249ec451924d277e4334481923aa82330a494c8d2708a639cc73b81790fbe427ca08920328ea3c746858d851b1e3944a108d04a82330a43ef909f160e05e46098f331e8d480e69384531ce639dc32d8ed5240636246c5942128213d1e67a91531d2e4a6469384531ce639dc8848e711e8e506ca3a8f1d22f2396c6858c9326f2093c1aa92229e8f33d48a98e9727be32d494c8d2708a639cc73b865b1daa398c8b18f471be645e485c8f371cce39f27a3ccf522a63a5c9ef910919e232d494c8d2708a6)))) (q (q (ReplayFast.packedGroup 6 0x47ca999cc1d183e414a84bcd47003e38a27b6cc991cad3c966848d1d16113c3e6b38d651a014e667808eaf1e2637aa9fbc5890b3238ca5ffce5719323b047b58f7719fe2ffc77e4e579cae40c28a9c7831cae40c2693ce771ce6114c69381011ba205a43958e911ef60f8448a8fd49c233c7c56a8e109bfb3c7c78e94751bfa3dc294ccb0918863c1c5b187e11b664bea78fcd2708a639cc73b8cf5209a3c7c94c91531d2e4fdc9cc8f0f1e4a3db4720909728ea3c749998e5b1a16001c2e08ce31dea365c65a9319230633d48a98c771d2d460e7c990370cd61dec8188d6d2162316c911824f2305338e67a91531d2e31dc67a91531d2e0b947b68e4119ea454c74b93f71e1e4e6481b8cb32061339e23f8f92a12f4fdc6c68cf522a63a5c6408f0f209a425c0038edf2322339c6898ef4a12f4fdc6c68cf522a63a5c6408f6d1c823c3c9cc904d212e3bd46718fed1b4240c284bd3f71b1a425c9e38cf522a63a5c7b68cb523f6204c8ba9030a78f33d48a98e971eda39049fb8f0f2732413481c93c705ca3bd27b6ccf522a63a5c9fb8f0f209a002c3db9333190236348c88ce71a263bd2999d3331e4a4fdc94c8d2708a639cc73b8f1f1e3a43745848d0b19e2364c84b8dd11eda1cac0b48e711f22184424e943d1b9d4cce79292991a4e114c7398e770cb63b547319163266639648bc90b90c421c8c9574e59a7ee4a6472c8f2519ea454c74b93991a4e114c7398e771e3e4d6c8848cb51b3e3a9c67a91531d2e4fdc7878c8123f6002c6144ea79e3a3a9c68587b91d6a4c643db90310cd6425c0b49470a2134fdc94c8e5919ea413477a91091e3e163467a904d1bce2ff49ad8dc91e4a4fdc8a98e972532349c2298e731cee37446ad8cf5209a487c77a4d5b9e3a43745848d0b19e239c45b585bb02d23e443928d5b218234745838ef71926295c36793791c6a454439e9438a213425c3db8eb5243e3a9a999ccf522a63a5c9fb9399209a4ccc75a8e411d4e4f1c90f8ef4a6674fdc67a91531d2e3c3c9cc904d00164ccc77a910919ea413400593331dea4fdc94c8e591e4a454c74b8f0f2732349c2298e731cee196c76a8c812322243c6748f2b207239f41a98e4d1c5d44267538e4d06a60b9481c5333a7ee4a6472c8cf522a63a5c7879399196a4ccc6408c2999ce46428fdccf522a63a5c64093f71b3e32d46cb8f0f27323c7c7209127206e3a843bd9031225a35b496490ff1b3a001c8da807d212d3a9e9fb92991cb233d48a98e972732349c2298e7328ea3a9c682521f99ea454c74b93f72532396478793991e1232cc818535b9b924fdc94c8e591e4a33d48a98e971e1e349c2298e731cee196c76a904d09c64de463b935b19ea454c74b8c771b864fdc94c8e591e4a3c3c9cc921f1a4e114c7398e771ed247ec6148cb51b3e44247a38cf1160e3ce4a09832b221a3c7460b8d511fd6390400390371dbe4112886d3f7253239647928cf522a63a5c78793991a16443439594691fd54d6e77a8ccd26b633d48a98e9727ee3c3c94c90d0a6b7425c3958e251a163cdc78e8e7d1a263c640054c179a4e114c78f8dd10c56305c2a28f909e4b33d48a98e9727ee3c3c9cc92991a4e114c7398e771e3e3c9478e935b290a473c65a8f931e0633d48a98e9726b652149fb8f0f2732473c65a8f9325323c945848d2708a639cca3a8e5b22f242646788f1f176e3524a188e711d1a42fa781ce59287638bc3dc8eb5214e4c643db90310cd6425c9f6807d102636729adccf522a631dc74b51cf99ea413477a948519ea454c74b93f71e1e4e648188cb305ca40daa42d2991e4a2c2468b8f1f16d6349c2298e731cee3c7467a91531d2e4fdc9cc8e890c3e52146ba8d871cb239448e78dbf07fa513c6599168a90b26dc73a83531c9a4a647928b091a2e33d469384531ce651d472d8e771e3a454c74b93f7273238bc84b943b1ba22edc6a494851e423f8c04c8e929e4b33d48a98e9727ee3c3c8268c811b1a3c949fb8d8d19ea454c74b93991e3e002c3d18b411c8242b473a909726b632d46cf9319278e19ac818916b18b23c0a9add3f71b1a2d0473a800b1c8233d48a98e9719023c3c9cc904d1dea338c7f68da120613c968c88ce71a263bd2673ccf520624fdc6cf8cf522a63a5c65a93991e3e339c30f8e41215a4c648b48d5118b20e1c7814ce7a7ee33d48a98e97196a32047879399111e40da781c07d1f35338e67a91531d2e4fdc787939919c640c46599036a12f33d48a98e9727ee3c3c9cc9096a13333d48a98e9727ee3c3c9cc92991e3e3af458490dd27fe38745b58d8d1cb642649fb929921ba363467a91531d2e320475e8f0f273241346a48d3f221250ec7288ef51c5e28447815099a13237446738bb71d1a3c945a08e75212d3c969fb8d8d19ea454c74b8c811e1e464463092231e0e038c6464ce7a7ee4a6486e8d8d19ea454c74b8c811d7a3c3c9cc904d221250ec77a8e2f1d6a002c3db919119ce3c9284cd3f7253243746c68cf522a63a5c6408ebd1e1e4e648269099176e52149ad5099a21250ec77a8e2f1d6a002c68950979fd636848184d51a7ee363467a91531d2e32047879399209a002c3db91911fd63c946cf8ce71de93c0e75a800b23214d6e75e8e1d1cb62c2468b8f211fc6026474953f799ea4a64826858d1e364fdc6f38d5326b6) (q (ReplayFast.packedGroup 6 0x326c6199159196e38c4944512b9992333497f8ad51b3649c47138c512256363c1588f8b203144ae7b684531ce639dc32d8e511c6e3af472d8cf11f563e427c5c2c31d6a4ea27d5ccc9199a4bfc749828f16122da49b350c797e6389c7b684531ce64374a3a9179161233c48ac8e5b1f224ea44fb8e09002238c494490c71f564de2863cd1d07c2332466692ff1a363a4c5b190c7160e3cba80cccc519821d3480c4e319992333456f8f0c9b3733346648d9b25de4a229c3cccd1992247c9c34d9b9bc233246668d9b1c623e2c6c9912b21324a7c75d4f8b999a3324a1892aca257364c7b6845319e22fcc73991591b86332466692ff0202330465f800b1682390473a92e31ec63fb476b8dd100ae375c7bf92db05023f6284ccf6d08a639cc965909924213aee7b684531ce651d47b08d049c632fcc7b684531ce6366c8ac8cb71bc233246668d8f1c6231dc6608cbf044e3fb43db8eb51c823aea718d43125593aee93e897b206d366e6f08ccd1992330465f8ebd1ec250ec6c793a91d6a1edca1892ad044e3fb27b0ccc9199a4bfc0c094089c4f33346648e27255a10c4a188cc9199a389c95686f71ec132766668cc90d361dfc7814f619992333471392ad1aca2fcc7b684531ce64bfc1f68cf3287e404c7b08cf122b232745f98f6d08a639cc6648ccd1c4e4ab497f83ed19e650fc8098f6122b23c349448cb71b36370c7208ebb1992333471392ad287e38c497f4c9d9342037488481a71efd3aee6e4925f25b5442665f8cc322123aeaa1fcccd199250fa6cdccc9199a389c95692ff07da3db46eb8d9b1c4e370c64e8c9913423ad489593a91f15366e6cd8dd1034e50c467980dd1efe33c47b0943f2025366e7138d651b8632fc64e8cc319323aec80685671b3608e42178e4d22664ea47c5543f9aa649846f34f619d7a387472d8d4724224372a18cccd199250c27c7cf6d08a639cc73b865b198a330471b8e391f1d389e65f8d9302d233046e18d651c4e3d8c6648ccd201e375c0578f0d2511389e65f8cc319321edc2e091271bf63aec80685671b352fce5f98cc9199a389c9568f61287e370c7b684531bae18446828e1d1d7a3eec6784bf39992333471392ad1ec23db42298e73161239dc32d8ed5093a36c497f87e117e64a2c6828e7d1c3a3cdc75e8df319e2500c3ff922926f23a4c9808b871e5651d2a01cdd11992333471392ad1b2650fc6e18f6d08a632fc6618c991f22500c6b2890b1ee606ba5f9ccc9199a2c242dd849d25fe04047ea4fbb9f2235946c98cc1197e330c64c8169201e1edc7b985c0a51716ec6648ccd25fe04040c0928b1a5e46bc5f98fba9ee7449c6fd8ebb201a0e1c6cd4e279992333497f83ed26161bdc6f38deb0862389a7b0cf6113ee363c24e8cc9199a4bfc4a88f6d1982330c7b98dd7044e4a245fc92ef1fb63f345e493df26da0eb4a0d8cf11efe500c571890b14163ad473f918b185e3ffaa0dd3ff21ba4de431093a6a6db3dcc6eb8cc9199a089c94492ef16124bfc4a8849d1c6616ec0808bed1f794f7e6e893de9ee73d844fb8d8f161250fc24e8cc9199a4bfc5298f6d08a6330465f91871d6a1edc8078fed1ba2015c0b48de11ee63e446788ebd1c3a396c9ef8adf25120e3c86e92ab1d26140418c8b22a7bf2c242dd849d1992333497f81011fa93d8624e8cc9199a4bfc4a88bb318fa4a245fc92ef15be3f32a1fcb091992333490992fea4f7484c5845117944637aa7edccc9199a4bfc4a88bf9178e4ae47e68c15270f088c78153c39992333495693872785425635d8c34a17f38dca3a847d1c213a366908f1f0fc24e1479b8bcb16d237cc9bc92eb1776420c45d901ca863288c58c8f02a13339dc32d92fc9e0737ac6f351cf88a639cca3a5053983e30746ca9052a90b0e1c9f15469a8d2120a868cf1f15aa3bf46768edb1bd551a63198806a08b39dc32d4d51998e33346f74f6b996e1cf47c9504d9ed641329e1d3c320993c36786904c971b2e3482652ada55a413295fd2bf20994a7e94f904ca5df4bbc82652eda5da4132769ced32099379e6f3904ca3c347848264f1b9e364132625cc4b20993426684904ca6a74d4c86e4c17851e47ca96cc09925b1443662a905aa82719dc63991909e7336049654fb59aae3ed27a3cd47178a46728a8c6e12476240c5914e35987642c2649cd131b1a2d0473a9330a55f3c7c3f08b091e6e3c1c6f992af1c4943066b58c7920b141363c9904c96fb2df48f4521f8e464a725b3cb67142a3f02808c0812021356e0409168a74f4e9c1aa8eb526652e5e5cb919c9853364c0b48fea972f2e5c8ca4ea79016224c62751098ace40329add2ab1e394abe9f493789cb311e49f1543d8c563faa99dcb63110a4bea965cc73259537d61528df49b9f373c04d82912675373e82c91ff22d61bbc8d94f819e3e2b547c051759e023abc7898ecf1bd5465e78f8181176e465a97ece5b1e3e060476a92fca3f73c7c0c08bb71a96465a9e3ccb32061303678f8ad5177235145399073181a46728c1cd1701d202645b490729deb361c09e8fec99a33c7c0c08bb719a13b06951872b02d23672618c35107da1cfc01a8d411ece34a47f94c33986630c485851859eda46147604f4d99023d32671cd8927d610448c84f4d92423e4a792cb7f16f6377c7b68ec11e4a14441908f7b1e9a) (ReplayFast.packedGroup 6 0x35ac6388ed7265651d46428d8916ce456448a87751ce24a2465b85f524be0d4c7268e3d22012d9e6648ccd25fe2eec3f08b66a417332466692ff0fc24fa458450c78bca1bb47495017a02e0faa9c6cd1d16c64e32895ccc9199a4bfc3f08f6d08a644ac8638f371be62c2490592ad1b263a3c64c81990ffe309c75693792032326474789f72876332466692ff03023d9280cce5120323bfc0f7921f02d23e4468d933b1d25326674790c71e6e37cc584912b1eda114c6648ccd25fe32648188e6b1a3e358c6b29223270a3d8c9bc921126a630845d993ad1c3a396c5848c43270a34645b48b871bda49d42298e73197e33d45db8bb9177634149bc828d0a36093c6858c8f01324d9c83991e90d26374c7298cf11ce245647c88c5f264e0c2c6b953539a363eac9a94f63a18e39ac6b1824f24453eae5b48cc9199a4bfc56a828f253e41cc8cd80e9026a3c0a735ccc9199a482c95690c722563db42298e731cd61cac0b48ead1ce23e447d58cc9199a431c79b8df316124bfc3f08b851d260d547b14faba4462e1c7d5862121b93d8e99d93789cd73324666920b255a364c8638f371be62c2497f87e1243e001c73590070ad6488c783835526764de290fccc9199a482c9568d93243e4a246608cbf201e02bc7b14e8f9992333490592ad1b26431c90f928922563db42298e73198232fc6618c991d7a39c43958199083a403c3db80070b82449c7478e6b1bf630b47b684531ce639dc8638ebd24223c746788d631aca488c7c88b871f5530b68038c2d0ad63fe47fe922302f631648c68d98a417482c8638d9b28764844a1f520ba416375c90f92891eda114c7398d6b1b1e31f44fb91871b6e49548958f6d08a639cc6db8e71218e27dc90f928918fa363c9058dd7230e3ad49088e4d06a60d746ef8ccd199240d49a05255a2b2333466492551b2a358ca1552559b66431c5848cc9199a4bfc9c28d19254d36de86389f7243e4a2463e8d8f2416375c8c3921107d63bfc6db8ddf1992333497f8ad51d7a495486e93c324e1482e863921124162f144fb921f251231f46c78d6b286237448958f6d08a639cc6628cbf19e239c4a2087b91d6a242c5c68d65200e42cc62e9052971b3db4229897d1f21482e9058ddf1992333497f8ad521ba4f0c5dc8b97171950fe9058ddf1eda114c7398e771992333497f8ad51e3a4f0ca1f4bc5978a482e6a38d411a96482a5e2cbc5218e48425e2cf6d08a639cc73b8bc51992333497f81811e652f16a1d8f1d218e3cdc6ef93c31b62332466692ff15aa2e345bb8b97270a2f14906543f97722e5c5c6d0c71e6e37cc7838e93049e2e349bc54319992333497f83ed286233cca1f92ef202635046a5920ba18e44ac7b684531ce6482c863921f25123db42298e731cee42fc63e8e151ca2484478e50bfa18e3db42298e731cee50ec9088f1ca41739c490890dca4ab3944a1d81bf20312e366ef8cc9199a4bfc56a93c308fa3d1a977cddf1992333497f83ed1a8e4f0c809521fa18e3cdc6f9921f24464bbc1aa9378a5df332466692ef1719487e6648ccd25de431c79b8df3049e2e349bc52ef999a33249778cc9199a1d2c9568bbd1b262f940208dd7218e3cdc6f98f6d08a639cc73b865b198232fc90f8cc9199a4bfc4a89248a43f487c9bc9255201e1edc0f78eb5244e34149058c43202e188485f9384a417431c7b684531ce6332466692ff15aa488c78387231b664a84a3a5255a2563db42298e731992333497f872b02d23ab47388f911d7a495468d87232415487e8638355049e488a863d12b1eda114c7398e5b1c3a3af47388cf11cee196c6668cc9197e431c6b58d8f15ce487c71b8bf31d7e4ab47139475190a188464e92890bea461c3dc91bb187a358c6b290af1f2230cc65b9159286235046648ccd25fe0fb495b8de71bd62abc7da50c79eda114c7398e5b1cee196c76a8e7d25fa2edc8958f6d08a639cc70e8ebd1ce2332466692ff030236148638db5246246b48fd90f9000e3b7c96592ed00824a22918d0c71eda114c7399475199233346da92ff030248c264eccc9199a4bfc64e918b17ee379c6f5874b1861462e64e8cc9199a4bfc4a892189c4f332466692ff15aa4f0c9384bf39eda114c7398cc9199a4bfc56a8c7918fa51d4944938724e1487e8958f6d08a639cc70e8ebd1ce231c470acd8f037e519470a90189d7f2b9c6c78cc1197e1cac4c3900f1d7e461a87ccbb71992333497f8181198232fc8d691fb1bae4ab4395900e9b37332466692ff03023cca863ccc9199a4bfc0c090c71b0a44ac7b684531ce6387475e8e711cee196c76a8e63199233346608cbf0e56366c6c28cc51982001c87c8f87054a3db42298e731b762edc6648ccd25fe2b54a3a8d431b66464a6cdcf63201e02bc6eb92891b3651d45c682d30c42487a863cf332559366e5db8cc9199a4bfc0c08d431e7944ae8958d9b1eda114c7398e770cb63b546648ccd25fe2b548638ebb17e639f47138b851d2636cc9504e27a2562fcc5848f6d08a6389c6828e1d1d7a33c47c883e11ce639dc32d8ed51cfa332466692ff270a2da468c906697e7332466692ff0302350c9aa50c7a2563db42298e731cee196c76a92111ec239f2895c69313ee44ac8638c8517e631c46c78d6b1eda114c7398cc5197e462c31087b91c1242cc61e8d6320aa))) (q (ReplayFast.packedGroup 6 0x4b6485c921d02ba4de2880cf6d08a64404974937b277633c47c88b851ce639dc32d8ed51cc644ac90e8d1516ee3c1c72d8cc9199a4bfc1378099024632fc7f1537ba5d244049058f6d08a6332466692ff02ba2c249bd8db316d233c49b38f90a2034ba49059101241642cc6788cc51a3e482c8958f6d08a639cc73b865b1daa398c8b18cc9199a4bfc137910925d22e148958f6d08a639cc73b865b1daa398c6608cc51a3e3db42298e7325aa36247b684531ce633346648dd114f639c42ac87510616028c95689871c1617ac75852d5a5aa332466692ff04de36cc7f14cc182ba4872884d379217232fc884920b1eda114c7398e770cb63b5473192e9170a4a74895916326f242e46608e8d1c9e0fac7048e7f2082318c6e88b171efe307460f88c120aa317480151099ce229ec6d98fe2a167396c5be5101a77605749bd4cbf9eda114c73992d59a7e4b547468e70998b36246428d6b25d22e148958f6d08a639cc73b865b1daa398c6648ccd25fe09bc6628cbf220242cc29684b5221237447c7904102ba487468a8d3f01323f8a820d2e9241644ac7b684531ce639dc32d8ed51cc6458c6648ccd25fe09bc58493791a3242e469f9040a5d3482c8958f6d08a639cc6648ccd25fe09bc974940b1d764ba47b684531ce6396ca3a929f1c4d3aee79b8e93270a2c246f98e251b2a345c9bc8f8121ba39c475d8d6b14f63c8469b8e0f18aa50aa94fccc9199a4bfc56a929f16e1389ea058f6d08a639cc72d8e1d1d7a39c49749475241644ac73b865b1daa398c8b190b923e634049bc8c551c4e332466692ff0302184472e4e279cfa389c7b684531ce639dc32d8ed51cfa35ac6ca8e5b1992333497f8ad5198a32fc75a905b1b2a3db42298e731cee196c76a8cc5197e34dc6a18e7d1ad6443282dd05b27e2360c6d993c31c6e08bc8cf4e279c1e48846c18e271c6d502e974920b22563db42298e731cee196c76a8e6322c6332466692ff2816389458490b91a1647cc6808f3726f23af478e8d95245a44aca058d0b1d7a33c47b684531ce639dc32d8ed51cc6458c680920b21724de461b8c7525d23c747128f3723e62c246648ccd25fe32fc2ac9467002238249be938724263e447878a711c3d48b6916898d17723c3c9448d371a864df473e8d6b28554a266648ccd25fe2b546d99192a70f370c7b684531ce6332466692ff15aa26345dc91951bc24f0c9c39289083a442aa05d2e91eda114c7398e7719923334826940b1e3a3e045848b5716b243343f48d1716aa3e046a28cc9199a4bfc1378e3d1b664f9aa05d2e92816482c7b684531ce6332466692ff04de32fc66193ad1c3a4de472d8b0918ea3a4c9c28d1716ce482c9d69379186e31d45848cc9199a4bfc137855928ce0044704900d1612345c90593ad26f222a463a8cf11992333497f826f1eda51941d3943b22be35247bf8b171e4140369e88e5096cf45649168b6b16ce359c8338dbf19a24034a1d89a11d6a51946d98eeb1ca138f66648ccd25fe2b549c0540b9d7a437470e8f8128154ba69748e3d184e3db42298e7322b23ab47478e770cb63b546648ccd25fe06046628cc1250a309c7b684531ce64564756920b1cee196c76a8e631b124c9c7568e5b26562c22993d1d50d264c9c9bc52859cfa4bf46a49285232e0a946c08041047636d47c392891f0a32dc0bd92ed193d4c9e45493269d5b2c24905912b1eda114c7398e770cb63b5473191631d5a2d645ab920b1eda114c7398e770cb63b547318cc9199a413468b92e91ce23d8478691d5183a307c64c93789d5b42e468080e326f13c367b684531ce639dc32d8ed51992333497f826f1e1a396c73e92d514f63c82786d20b1e6e4e146f980e326f14b567b684531ce639dc32d8cc9199a353469f92ad1c6e4b549448adf1e194ba69058ebd27fe38749bc8e5b01c64e12613d12b1eda114c7398e770cb63b547318cc9199a4bfc61392e91612309c905912b1eda114c7398e770cb63b5473191631d5a332466692ff170e482c7b684531ce64b4c7388c9b27fe038c9bc4eada17234040719378a5d347cc5848e9325a6396c73892e8984f482c7b684531ce639dc32d8ed51cc63324666904d184e3a3c5848f6d08a639cc73b865b1daa334471e8e5b265639f2613cb0923aa2d5c5ac8c1d183e4de464cc15d01c64bd2747d20b22563db42298e731cee196c76a8e6322c642e468080e326f138f69058f37270a37cc071937896cf332466692ff04de37443158f211a9a4ab2995d20b22563db42298e731cee196c76a8e6322c6332466692ff04de3a349e890b91a02038c9bc53d19a2e046c9e84e8d9b123db42298e731cee196c71b8f8f05620b0c9f5ceb527d5482e7b684531ce639dc32d8ed51cc644ac9058e8d23e62c245b18cc9199a4bfc3f08db325f53a367468b0916c6332466692ff1a32419a746cb0916c6332466692ff0fc23a346d992fa9d1b44ac9058f6d08a639cc73b865b1daa398c5848b5f16c634846648ccd25fe47cc6d9913f97962eec3f08fc1203a41cc45d913f2105482e6d6912b1992333497f87e124163a346d9932a9d1b431c7498b09170a34545b4907324a22eec7e0913f1d194cae5dd8b0916c6396c70e8ebd19e23db42298e731cee196c76a8cc9199a4bfc56a87e1198a32fc7e093f9203a372473e88c7143e) (q (ReplayFast.packedGroup 6 0x2ffc87b877526f23af4454915918da31ac6e485890e123e0c6759467127e052c6ff8c34a1ef33345ba8cff177a2bf46f24c019daa410e8218e7c98cf3af49058f710cb63b54731916322b22dd46368c6b18ce1a4c6008dc90b121dd43848f8319d615cca218bff127e0aa40a58f9d186a4de472690f71be64eb49d191db1e4e42e478e8f811d2930066668f71177a376c5ba8c6b1802333475e86931ee2196c76a8e63177a376c5848b7518d62ed46d68b631cae32a46518afd1bca39547e78cff15be4afc74d8f831b2249f44fb872b1c9a3ac2600cc0119fe2bf46f24c018cb63b547318c0123e241346048f131cb64de470e914323f2304478e815d01c64a7a608cda719362dc28a1c24f274d3a6e74d91f896eb32e472b4e9b995a27e47e05469999a2ef4226891f1f71410e77593b8a6a3369c6a38bb91b6646725fecf1f17fa2c246909350995f482c65990b4a0cb482c17290649d4718046754f3f9a2e346479f526d8ad627dc8284cb5a41632d49364c2f9c123a7c6174df7915237da617c573185d40467519010982b33347e68c151ca9357666493d71a3a2dac5ab8d5d168a2fec2a28caf100e410ca348a1b1d36450c5ba4ee3999234c46978ee2a1071e0c667504ba5fe355c28884311fb93ca67948f1e99e333c475e4c9ba41647ac44c8e96a3df320465b8f9318a60d4a9ffcd831c1d43760208e9696fb482c5be8e889d7b369c78f8b091d7a348486e8d4f27fe47bc5dc938119364e0c09a8145209634645b492ab051e33ec8419073233a3044a25908f22e62dcc5f09086993731d46a28d431a1650ec12793a6a707369c9c150dda1ba4ffc0ae80e319354ffe58493ff26f22f2c6568b0927fe4de46d98b631d7a387472d92fb1d25412e4c6904a997f369c8c9919b1a8e0ec42f891e0a77745048184ffb9e3e345c5b18d21227d2f2e6568f1f1a322da48338d211796200c8398bbb1f823fec80e537b9b2636447af91f2a613482c6768e889f7b329c2dd8fbc98132dec5bf91d4980724846018c0917fe32e466a8f772612482c95891851dfa37b46f08cb306a6324467f8d5119aa37ac8b283511cd23dec9ad806d24bd4c268b286d71ee139a697f86f7086233ca9adcf1f25fe18c41a88e7719d61804440909d143e4d6c5f4865519e63dec4be8a611d21425e97f8d53212d30be71d8c2f1f41330e63e83b506a639343498e3aa69344a468b9348a40f3c7c5b18ab51a32481a7a3cda70aea3d1a808cda920214d3678f934d22b14d6e9748ceb138a3f4271accb71c694e2e68e938aa02f48a478f4b7d980a3bf29cccccd27ee10649cc4f23999a3c8a8bccca9262e01f48154c059aa237aa753d20b196e3a9c81b506d980a41b27b6d20b00163db40da941320c14ebe5e593ae9a2b482c26b8cb71a2a40da94fcf011daa398c9394c95a7ae325268ac80b112641827c3c8af1f0d494678f93ad1a1649449bc52ff87da3c7a666c9511e3d3c0e5298f1ea2571b2c78f4cc985f63c7a974c86d1e3d4f5e2748f1e994f040478f4da795aa3c7a6b3c73f1e3d3bae0c08f1ea25309bc78f4cad8fc23c7a88ecb731a6930962ac8c249f0b31848c85125a23639d47f69169112e02048154c53983e3074391862118a5309661c9466a2431a4c8904c1b82e604c40168c1b233533d66778e891c66254467a4c23a41629c461d8c23184a3b547318b09252631143498b5918f236245c28d6b00161e8c5a091251f0a36cc88e857f1e3e3a84137905d225e07846568673202a319c71b91291b7e34949bc925b1dd6475288ed20b0f462d0488e8f851bf60f745388d671b2a313c6d393e32376217480a8cad23623c5c65393d69a4b3c7c3f092f924a247ca82ecca720f1311663c8d891ad631149058c7920ba482c6c48d6b0f723ad40058f6d2046313a82ed225163a289c78b4c4587d6489458e8a2724160f747b68c451b2a417c818912f263a41849658d9f18aa349482e50239b2a31548114f6d8df249e2811ceb500161ee46cf9413054a46ea758c3f709aa3ac47fe814b204544066a680a302363f82905d20b22023db42298e7316124ba4a3a8cc91a094ba6974912b16d23c0a905d10125d22e149058f6d08a639cc73b865b1daa332473e8fe51e6e37cc0ae937899933344895cf6d08a639cc73b912b1a16332466692ff0302440432d8ed51c4a3cdc73e8e6325d23eac78e920b22c642e49bc8b8502ba48727d5cd43177e3922880d2e916ee482c7b684531ce639dc6648ccd25fe09bc8808fab1a2a4a7c04c94751e3a45e472d93791e0e2df46e88fe31a6e34fc70790171ca12df66648ccd25fe4ba47d580991a2a440494f8b0916d241cc6e98f6d08a62df467893671f22419c6df8e730d26482c8bc937911524d6c1378cc31cd20c2c63d93089cd339a473889a114f63ad47f18d371c1d3c0e68a8cc9199a4bfc56a8f029f574ba4880912b1eda114c7398e771612342c68c8f1d17723eaa9add2e922024d6a781ca731a8a2ee46068f8d1e052df68958cc9199a4bfc56a8ebd21ba342c5398d4517722c2468a8f8d16d23034781535ba2563db42298e7326b6456475e90dd253e342a9add12b1eda114c7398e771992333497f92d916124d6c6855101a5d22e14905912b1eda114c7398e770cb63b5473191631992333497f910116fa396c70e8ebd22b2) (ReplayFast.packedGroup 6 0x3fec74d8ceb1daa2e1c0a582a9212a3934890943b1cfa3c7462992ae9d634614758890714462c645be8f011b664b72758cb0916c64a3c5e58e93230a3ccc7a38eb124de39f47fd93491b0a398c8f98bd9274145ce8198775257e30be57e874b1c654eee74d8cb702f60c2c8f78c7d277630bc4db51ef9d263d7c73e91f323de49baa25cd1d1aae3f7a691cf710b76348a9d0ce5518fa3dd43dc8e77230a2c2472b8caf1e263dec9d08f711d663a44898cda922614e8636b9459274242dc8b44f1388621bdc7348bef1fb13ac658493491e8e36145b1928f17963ccc6748f5f16124d248f986211d2a1c8c6814f65a5c633aa74dc9211cad335e98f81a3014a41347bb4ce99cae4bae64083b51966436c3dc8eb51c9a4bac0058353232240dc6748cd7189d36165e58b63251e36146c48d811b163a6c8f98d0d1eca3d7a6c2ce9324de3dbc73191f31b1e361497e4ffb96124d2432d8ed51ff63a6c78e8e1d1cb62f2c7494ffb8cb63b547318b0926922f2c74991f31cb6387478e8c811ff63dd47998e7c9d37398c6c58bcb23e53dd64fb8f751cab0ed472b4ffb99022c245ac8b57183e30743dc8eb500164bac8c8872318c22de497a52eb83460294627528f910a4a3a685c0251cad32a65c28b771ce62c2473b8dad28ea3c7472d8f071952342c92892eb1ff532a65848b63177615ac8df8ed7118e36cc80e4d259a32419c690947508fa44fa9d6ce5727da46125aecb0926ea2d7c5ae85731ef6196c8958e7308a63b547319163051a2d6492d9379275a302478e8f01177235147c091d5181a29cc7c68b7ca6eb2c242b98f7b0cb63b54731916313ee0a345ac925126ea15cc8958e7308a62c241468f7b0cb63b54731916316b234948338b6316d2496c9bc91d5245e31148c28d4d01463c829bacf1d26ea2d8c5b4925b1acf4de47c091d4a6eb2c248b189f716b2419c6978d171a32496c9ba91f2999346cc8304d25961215cc7bd865b1daa398c8b189f716b2345c68c925b1b6634929d7cd4f1e3a4eba774c5732711503e419940ea77f32dc0bd91531f25329e8c2920b003e3542666c223123e2df27d5d16321723e049738a7323a944a678e8f6f28ea3dc47bd8e370102130c8258e909d7b49bc9388d0ca69b4d3475e5101a2524402775ceeb1f554f4689493d0a27f44fc78f50d1a71a3c7a93dd27b1e3d482e90590d0a573333495c51519e0645428c1d1831e3d2e5e6d38b969893369c62453efa7de3c7a96cd2d91e3d4fde66693f6986330c478f52ffa5fe329c9df51c5999a47128bacccd22e949c66d39270a38f3bac8e34cf19dd233c27bfcf7f19e140ce9059032a21f369c8874c8d995a3232700d2ff1c014cd677593349db7369c76d4ef19e063bc2628cda718a14aae9558f1ea563482c95852b7a56e3c7aa22d4451e3d3ace6648eb2a6d34da478f5249999a4922914d2291e3d510e9059442a8a3369c5b85135a5fe44d291ad20b2469308661094509df3333477c5243994e490a70bcccd1c2d4b0e9618f1ea6eb369c65693749aef32b46bb531fa4164c7aa02d4051e3d508677594209d53482c75452bd999a4af29c0cda727014d9e9b38f1e9ecb3bac7b254099dd650229e5d12927953c669058f18a86732b4a1953e9995a4fa29b9ccad26e54dbe6788cad26dd4fe69fc8f1e9e0b482c7825313a6263c7a97cccad25f14c3e656930ea037406c78f5303a6063c7a770ccad1dc14ee677593b8a3d7482c8f55339a6723c7a9aaceeb26a94d969b28f1ea5a34b4478f52d3a5a63c7a99fcccd267d4c76905931ca5234ba494852fb995a4bea95acda725694a866d392a0a5e74bcc78f528f995a4a3a985d30b1e3d4a9e9538f1ea5c34b8478f52dba5b63af296ecf0325b94b9e6d392e69bdf482c6f751d7a5fe475a833d0671e3d484e9098f1ea41f483c78f5073a0e63c7a755ceab19e13e467c88cf0a3bb33245e68bd11ba205a48ee4e859b4e3a127c6cda71f1945668ac8ebc9f073e0c75e5061a4164182831d20b20c5334e9058cd2989f482c627505fa416417a78bd20b1e2d42d690590b4a25f482c897511fa416447a844d0891e3d427684e8f1e9e673bac7994f5d9eba3c7a83ed07d1e3d3d9e6b38f669daf3b5c678512b9ce23af277ed20b1df948666669218a47344a491c4f95994e3e52790d1291e41348e9eb8d22a127424c78f4ceda41633b2797ccad1e5d38ae6568e2a9c933bac7244f999dd63e62714d2ff1c513d5e97f8f569bcb33346f24f5b999a3d6a7a7d3d71e9d3b3e6668ece9def332477b4e479dd6391a67ccd6719f1411e89590469cf744ac73d51af9dd646ba67dcda719f546766d3919c9e4f369c8cd501d995a40728ccceeb2331404e97f9012a32b369c8ca51939b4e464a9d1d3d7100d378e6b38de299e74bfc6794ff3a5fe3fca61acf0316453cee8948f3a9fc744a47f14fe1a2523f82635cf03045531b678185faa0873c0c2114fdf99923f7a7cbccc91f2d3f7697f8fdc9fb3329c7ec4fd7994e3f5a7eacca71fa93f4e6538fd29fa34ba47e84fcf999a3f3a7e6cccd1f993006781802c9f8332b47e050f7a7ae120a719cccd1c653ee66668fb89f5b4ba47d64fa9a5d23ea279eceeb177a010479e4c6798ce32ec72b4c679ee2196c63390f7180247c287bcf710cb6319c87b8ed51be6410c79b50f796ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4cee99d94551cfa4cb469792d11702320469b8ed50cb639dc66b8dc31ee249647b88b811cae335c61e8d771b9d49668c28d411a1a4b2c0058e4125c633ac92c9242990334dc76a865b1702335c6408dd1224e2f5c72b51279cae35b465986f7230a4b0c6d08c3d204e3fac6bb91271cea40dc7b890650ef64252996d32d1b1a461437b933b28aa39f49968d811a1a36348c28d8b1ebe10c426180351fba34a46998d531ece2df478091f91b663f8a996d32d17ae395a996d33b28aa39f476a865b1cee2e0466b8c81265a343461e918508621bdc2618fdd1a52422499d94551cfa3b5432d932d187a461437b92fea1133dc401a8de31b7607148c89089001619547208f64987b2e0472b8cb31ada473466b8dc3190a4b0c6d08c3d1e122ffc96e90a7237645a48de948513c2367261ece571b424b0c6598d6d19ae32046428f711e12373c5ff861f1c82396461991bb1eda30f493452dd922e17047f58fed112e3b62a42d48522d14cb65c08e572676515473e8ed50cb6335c9968b812676515473e8ed50cb639dc66b86f725ba1bdc97f52dd9ee24b2c0058e4125c633ac2909242a65b46146bb91271b9e3dc2893ce571b422e049618cb319ae32046e192cb1e12002c76f8bff224e45b46738c93265a46d26bbc3531dbe4b2a97fc5bb08624b4469992fe99cf32cc1a98ce722c95156308933497032e04a2a9032970340cc5848589170236cc6bb4b819b662e0453d92dca7f33aa486d4c6d98da46129f7cbaf1eae4fbaa2acf01195b2b7c2c48f2b17ee2df431893f69e572ef499f8fcd273310645be4c6d8b1231b29ebcc1f183a36240ae80e31c1e3a9482b54398df219dc8264c6d8dee4afc6364f5b97f22ef47ad8fcd16fa4f5ca1c533ba676461479b8b092732345c9088e24a7333cdc9cc92111c494cee99d8c431e564cec6218db101c64aba99dd1f11eee4c746c68b09270a2da468c90671b7e395c6d0933b20664b0c964ccb325914e666a684871fc63c8404c8e92a6772b7c8f88f0126762fdc8f88bbd15fa4e647dc533b96fa11349fb4ef79a3a3bda629ced51cc53bde2668ef6a587167472b539d961245cc6ed90331b0a3a9c9ce92c31b0e36347b78bcb18a54b0e9618e5698a7314c656933a98a74bf474952c3a2e6376c8198d851d4e4e7465b8c7716122d8c6d0859d1f824efc6e783530c3e26dc8b4911b1cea36fc0408fed1fd64b0c44b8d05287640ac62994751e3a3a448688f7a9b9f3f042ce8cb718ee40dc2ce8da11ada32dc63b877b05ca2ffc6cb880b1b9e3e4a7e0c80b11262ffa84acd9720b20a448db4ea7996e31dc6b58e551b2238bc3dc8e4d1c120d4c7538e570ef641949f68d9726322404858539d9a4e15d4584939d27023614a02917316c62eec7af90951daa343432d83a7179647cc3a68fc11cee24545488f7b19d6454c0a5872b03324e5ca2a50959cfa2f2c84a545591ba5152693cb7f1a4d42568f88e931a4f3ddc8f58c509b0b36146ed903322e62c248ac8f710cb63b546938dc9122a0e6c5488f8319d6454c0a582a9212a393491393f9273a39f48f88f7723d62f2c6288e92a7f345cc6c28d27122a3e0c8a99159152233ac1548ddb206637240a590951c9a489c1cd8f710cb63b547318b0916c64bec5e58e931cb639f470e93f91e3a314c8f94d279b0a3dc432d8ed51cc6376c819917316122d8c5dd928f179636b474991f31cb638746938b0916c62eec2ba8fc09a4f3c7466b8c5316f2395a6c2cb09177628545b18db31f812de600382391b4216746598ec122c9319e0b492a31cad4efe2ce8ccf0c3e4efa6edcb0922e6376c6338c9b16f236149378b630eea4a3c5e58e931bae349c9838f1e9a4f395c58e8e7c9b0b2eec3ba8bcb16c64a3c6d6926f1cc647cc7498e5b1c3a3c746c28de11612395c6d093b91cfa31c47178eb50f6e3fac693872b15be3dea5bccc67083216645be8f0116122eec3ba8dad17962d8c947917316f245cca098da11cad504e63384190b322df47808b0917761dd46d68ddb193636146f09173192637446d992dc96f3395c58e93b91ebe2de48f9513795fa4ae2649cc1f183a3fac64980070b8207bc89b8cd31dbe2dd4a099317036a316482b4c6797761dd472b8afd1c6637949248fcf1bae010456f8be718ce2eb48718bcf179a36cc60050e397762c246d68b63251e2f2c7498e5b1c3a45cc5ac8b571e02438c67f8b9d16122d8c9478b5917962d5c5c185df1e022df4866907122e6377c8d28d1d214a1ed483350a59a3a2d8c6908bbb1f8227e42ba8151214a0cbc88e883b20412e765be8b9d26f63ddc7498b0916b22d5c60f8c1d263a4bd46d08c1f183a3dec7b886d722d645b48b391b71eda316487a52f58cb63b547318e7d23e6311431092f4973b2e742ba8c1a99271be46494dad96c627e47e04b9d9e3a49bc7bd8f711cfa1b5c5ce5173a30a45cc8c28f331b5a3ac46e48915073628545488c772742285448a8b091e664d246f08513120e0b145118b1916fa3c045e88b7b16fe37b4a258ffb1cee3dec7b893bb1d214e867a393a11e8e2c245b18b7316122d8c7978e9b196e3d1c63b8b091e664d247fd8e7719d6052c35d82a924be0d4c4db824d1c9a3a7c7029121256640bc6ea9043179a3ddc5e58e9323de39f498f926e96e73dec7978ffaa7433dc47c191590cb6) (q (ReplayFast.packedGroup 6 0x39cc2298cf51cad3eb67598e90a68b37945be51519922028c5be8a2322a140e634f84e32562135c81c4cf599ea4d147e48cf51f5a39cc2298db323e23c045848f371c4a4b4468b8cd1230647c47e48e7308a63c0467a8f371c4a33449688fad18ea2e1462c8e9325223cbc5a480111c1243aca1d8f1d1fc23dc28c1d38516d241cc9b391831ba63a4467f8da914c22dd45e08f711e3a50ec685934721d54d161279344978331d42ac8c39178230927f0c6d720f143ae68594069f5b39cc22986651b6647c47808b091e6e48e4749938525223eb462c8c5518ae0d5471290eb1612345c91c8e9323e2114c780800d1d66151409193091dc63bdc6d087831fc22df467f894324762dd46838de10eb643948d9523b9e0648ea875ce911b5229848758c7528cd48e668c92a699eb3f2473984531e6e37cc9ce9378a523372422e84e319d633bc94889c5177a2fa467a8de50b322df2797cc3728cd3eb67398dc1029623046758d07019e27140488fad0c663f42755d39d26f13f2679b8df31f923aac6388f2f22b248e48958573240e3894989937911522ddc5fd8025280e3ad479b8df326f247c478084531b664b647499385186e316462a8f9d1b92117476b831525323e440918c6a97f73f247558f2f22b248e48958f371be6481c712931326f22ddc4548b091a2e15cc5b58c7123e23c042298e77289e0ff45fd8db325b2357474993851f223e0461b8c5918aa3c747ce8dc908ba43dc76b8725062a033c9c48dd7053607349b48d39225e50a29c4d40707d63ad43db8f17271236bc880907d151a23cc453814523c2394499c8d911b4633c47f04c6b8a8a31aa94ccda914c250a25bbc5730d2631c4a2152079e6e37cc903937906aa2ddc9c252399e6e37cc58492d31c4a48e494c835526f148e6584901727093cbe7e48c7123e23aac78084531cee2c2479b8f2f1c4a345c91c8f371f923cbc712932d1952310c9575239a25629ec91c8f1d24a20a349f688a9051a2c249698a7b1a2e1a4c6388453170a3a4c08d8f211e7634dc6d789431f8e3dfc3dc83eb18b243cc6e08aa3095a4b6c85a8fd31b7e41e29f6d38516d202648c1906720e64d9c7f18dbf0f4e374c7c88d371a9a513c6d48fc71976386c3dc8eb527da0d747e593e31da53cbe5848f371be649949bc8bcb1d262d8c7975299a5323c7a654d3851e6e37cc7e4932d26f247c47558f0108a62c24a028ca8a4a32c2468b8db11a423cdc6f9937924a22d8c9f490c7227e3a4a95ccbbd15fa4ae2989cb0927d24c4c7494eab9f923cdc6f98eab22b231c434992fb0ae6481c9bc8b77270a4a3c61b8dc92886519a947ceab1e6e37cc8ac920726f222a47e492fb0ae62c245b5869318e239dc749938506aa30dc71292d12886519c08d8f1d08ba138c62c8cef17f24a3c6df800d27a2394479593ff1bae1ee41f58e4d215637ec7fe8dd1113643cc6d78f3a9ffb13547fe8dc111824a4495d4b779e6e2ddc96c8f07049e3892947cbf9267e43dc3928b7ca40f2c245b59207142a4a3a97dcb0922b22dac79b8df322564d3424e8e2525f631c412793a6a5f74de45e5928fa51e3a4a69fd065206d3aae79b8df316123aac62193851a7e093c5e593789a7f310c9c28fc91cee3cdc6f98b091c4a4b4478e8d3f265a2f2c9bc4d3f98864e1404c8b091a32125c3498c711e6e37cc8958a7b17963f8c79d93791a6e34fc6a68daf051a30e47078e5126120fac7048c61002247b43b88f9c9d573f243498c711cee2c2479b91f11e0e488c61d8eab1e0e31c479b8df3274e4de444292fa9d57389496892af02363c7414688a9265a44ac53d93d11e7639446d793ff07d6382487980111b8238347ce8cad19de1dc422992911dad4aee95d8eaaa65b0a343498c712886309297dcb0916c64bea8dfcdb3004e4c3c8df8ed6a5a33cdc71292d11f023c1a932cc71049e4e9a91ccf371c4a35145848d171e42499491c4fc99f924cb46e893651a0a3cdc6a48fc9049e4d926a4ccd11c49341668294751612310c9c28d191e6e0a3c91c824f1c494d9679b8df326f22c247e48c4317964e12996cb091f92310c9c28b691e6e37cc996912b26ca3f24996912b1cee3cdc1278e251a923c74668943aa6cb4de469294091a094cb69968b091f92310c9c28b691cee4ebc79b93650cca15641278e25288a3f249968b0918864e1468c8b6920ce22246d99072a88b3104a228f371c4a2c2462193851a322da45c38bb924ca3514606919d1f1a144c64d91eb23c23b9481854459e3a50ec8749444a6cb3f24621938516123cdc6f98bcb26f1352679b8e2518864f2c9c250e9987219946df80111d3e2d2470387ab21d22edc6a4919926ca375c5da8fa11366052c645532da2b23f249968c43270a3cdc96c8e24a5a33cdc7128b0918864e1468c8b69170e35149328bb9181a3e345be532d9f923cdc6f9932d22b23f246218b09240e4e12996c24f26f13f2679b8df316123c1c7e493791b664be2a2ac01f16f93d9e3a6872b200d3f2691183551f9132b67808cad206537be74b8ced26163acc04a8f90a6173a5c676930b1bdd3f267838f371c4a3f246828f8128e93f2679b8cd11c4937e663a86650ab237e46124fcb9f96331c7e44b8197024cec6c48ce8a6774cec5844c0b9a82130c01a8cf31fba302c6948f6716f94cee99d8bd71cad) (ReplayFast.packedGroup 6 0x39d47f68feb112e3744683818f093a3f4a5e3d03315be2fe44118bc711323f327eacfd517d23f4a96bc61f25ae4b72673cda1192e39346738c6ca6ab2c248f88d3f26aa40cc7a78f011fae4b4ca0493f11cfa395c58e93991e6e368469f8f4f1eee3bf47808adf16d616ec4118f5b17f22e047198fcd072a2fb45e38b7d1bd63ef4a3a92b71ba23a4499892810f6d4d567eb8fc123e23f5ca048e7d1a7e4b4c9f89355194e31f472a8dc3244a31b63dc8eb50f6e42d46578da122d251c4911807d1fd5329e64b8e56a6ab395c8f88fd7281239f463e8e551a7e36847e08ce71c9a48927ebcb091a7e16ec8c284310dee12747ea4fd99fb213e47eb5195977a351c0939195038a3ee2656d3811a193e1e3bb8ef51b0e1dac6b88f869a7f3cdc70e8b811cae34fc6568cb3076a4d548c28ca71b060ac494183eb1dfe31b479b8d3f1cae32b41da8ca7250639341a983eb1dfe0ac46c19355230a32cc6388b81273e412c72b8d3f195a0ed465392831c9a4e7c1f58eff0562360c9aa91851772351c289917918923e446dd8cf91cd1412ea3a8e731d221444825835119f21dac9e7888f17fe37ac6f08f9f180e37247788eaea09746142888431209633cc6978de11a1240dc7bb82e5222e3bf2636d1591ee239cc78e8c6d177231c46dd91d7279d31b667c85131cd1475e6f08c4899f3377406e90151352341a653cf3726aa461469f8e57195a0ed45c08ca71c9a33e49cf91d71e6e3a4c82591790986144c63651d79d2239dca3a865b270238da67ccf37170238747b8865b1e3a4e0471b4ca79e6e2e049aa91851d2610c46568d3f18e238746538f3717024d548c28e93086234fc72b8cad076a31c437b8cf91bc2475c8bc8ebd19e6404c71b8e6306a2354c32d8f6f16fa39dc84b94511e023a446b291f899f33cdc9aa91850dee2e0474984311a7e395c65683b5196631c46e18e1d19f24d548c28d3f198e44a49c0851324163434a288f771cc64ea48fc51299e6e395c6d28b8126aa46147498d3f195a0ed46598dc31c3a51d47b791291c6e45ac26191b720961b9c7484cf997fe0b9481b861f212e3dbc8948e3722d2130c69c8fdc994f3dc432d8f1d1daa38dc73184c31c2249c42138035194e378c67c8f771a522e4c5bd8fdd1eea121c8f95097a702425c2898d0d19fe51447318f7523f13a4e79b8d471a8231b67b78e36a6ab4d5465651799aae14447144cad9e6e40cc69f8c711cae2e0470e8cad22f22f3c5e694751e3a31b47b88d91163a3a4c7174d3fa3e22e04a048e7d24de45e48f894091cfa2e049378bb926aa46146a385131b6646726d6c22317ee3ee29aacf3723e2395c6598b811c3a4b0c7e093551cae3f049618cb318ee36b469f92c3244d4d569aa91f11b42370c30f89b722d2446c73a8dbf281239f49378ed517724e0432d8d0d1cee3dc46c38ef501023fac7f68c4f1d22374444b8c07262e40ac6e991dd1dc63f2478053559b9e3dc432d8f1d1daa39f46a193549f934e0c9f4c13516f9488e63b8d3f8f723934704931906a634fa6d6cdad163a36449138f371ba636845c08dc31c3a1ee475a87b71d263dc478e91791f8232cc7f5947100fa45a2749ce4d06a61ee46d08cbb1b9e45a46568dbf01022f4474885ed1f2d36b679b8b1d170239dca3a91590cb64e0471b92831c9a0d4c6e79179a066326c56f8afd0b1238ca8b6c6771b1a31cc0da9191168239d43d19317215a310c6cf8feb1fda45b444b807d22f251647cd51798cee363463981b523222d0488d87a30c4245e26f9c4c319e5415e60e8c1f20ad332682291629f1b35145398f8c997b32ec7bb931f1efa3c245ff5045a08a398a88fcc8523fe44bc88f9061197a43028ffccbb23fe329466452119ede4a4a79bce5b23e141168228ed4a3e347c49088f369def003477b4f3796123cdc6f98dad270a3a4c6d6922302ba47c2749cbcb26f136b679b8df31b5a2e147498b091e6e4fa47124dada6f2038c8f84bc997921dd46d650f79b92374c33590f6a73316649cc51f1a3e23f2473984531e024a449688f371c4a33d47bb8df3273a4de48058c7528763c747bd8f7114f632b439e8f211a6e353498492b11cae4b0c65b8da11b9e409c30f9125136d50ee8058f371be63f247398453273a4de49488e2519ea47c4780943b1e6e4a446688e24a87750ec72b92431f06386c6778bbd15fa45d40088e09280e48849ff8dd7261239440518c0aa2eb47c47e48e7308a63c0472b8e1b19de30e465d828d18ea22a479b92911c4a3e746d98dc90ee237946758b7d22ea166444093ad186a02040918e909e432c2468b8fe31e42026474952439f9239cc2298e571e6e37cc9ce9379051a31d49488e2523e229ec6568cb31caa501c7268e0906a6004471f8ceb0a4219549218fd31b7e4eb2805d1f11f9239cc2298f0125224b4479b8e2519ea2c249698f7b1e3a402c8f88fc91ce6114c7808f372522389496c8e93023645449848df3273a4de49c28c371b2a3ddc6b58c7b1cae2c749a2922719de1ee47268cb325620d4c99f500b99a250ea99fd0b10ef640da9a2c691177a2bf49a28bf90d224cfa6b2cd651b4a1b9c940900b060a26840d39010a1d73e6c98c5291a5223f2473984531e6e37cc9ce835526f14a467e48e7308a63cdc6f99223273a093c9bc51839a0e03746794cf59f92))) (q (ReplayFast.packedGroup 6 0x334478a91f326f2349c78e8f7b10263cba5dbccb31b424b0c63b8fc1176e316c1729037136e39d47f58d371c91316e5db8cb31b424b0c63b8fc117fe316c6d092c31f8226dc73a8feb1a6e465a62dd03718b617047f58d371c9148461a98edf0c3e36846b68d951b1a4b2c62a91ba98b731dc98c8c5b18f93c5678a90b91a4e48425abd2391611465e2d5919696b300345ac8b57230e15146938bb91dc63e5c77b938317a204d48365187851e4b82656ccad24dd31f672b8cb31ada0b943bd8bff1b2e42c28e8d1d11b22368463e8cb32506461c96b81ab22d147466c88da118fa32cc7f591d1204e1edc33f936a98db3cdc6c891cd1a7e3dec636865b25064e0471b4bab975643de5fc8691113249245f28fcc975330249bc53a3979a2f4c9d14bab9e6e395c5de90331a5e2eac5d48bb321ee0ed470e8d3f17723c748908f7aa1ef32cc1da8eb51c9a38241a99037228241946d291b322ca36fc87b4d2f9f8240cc5de8fc120663784697531d9bc64c74a1c8f769bf32d64584515f96b22c226abcb57161134be6978be52491378e8c28de323e2355c73b865b1daa398c8af8c091a7e44ac8c29159273a3ccc9bc932d1cf9457e79b91f11aae39dc32d8ed51a7e44ac7e09033230a1d2c6f08f0122be37e48c2515fa2b2457c8c14d57a3e2355c7808fc1206646143a58de123062ebc5fb8b7d226a0e541a88ecf1e66034c2d185371eae41cc84e8c7b23e239cc7e090331e02460c5fb8b7d226a1df4683897d1d2237447998e571bf234fc7bd8f711fee3c046fc8f711a7e3dec7e090330e9637845d78bb517ee33fc5be8e5719aa336489a839518620d447678fdf1e661b5c06985a30a6e34347ab9073213a4d1c5468f5f23aa2f049bc4ff78dae39f46858ff698f72a3432d8ed51cc639f48ea8c7aa3073f048198de12431457e5da8bf719fe2df472b8cd518623ccc36b8e37268e39f26fccfc1206637845fc92189b53482c8ca8bf71aa130be6a58f3c9be74cb49bc4de39f8240cc6f08bf92431355e8c28de11f8240cc3a58d571d2239cc69f8bbd1bc63b5432d8f7b1be634fc76a865b1ef637847e090330e96355c7488e731df23f7c6178f332432395c6758691176a36a45308f71268e3d7c60483a702960aa49bc8c751bf2457c6e891829be734346f994211ba2028c3be8d071a523d7c6858d2f1ee20c2c7fb8fc12066378490c4d29981247e49ce924726f1378e8f891851cc630247998c7b1cf93fce2618ff31a52378a7fbcfc120661d2c6f08bb51cae3be4617913119d637241b28ff69a5f2fe43488fcca68f360c0128c7105624d1c9ee4c7b9e6e4e749bc8c7b051a3f0469f8e1d27ae1a4c7e5835d1d6a4ffc71d8db31a163dec32d8f1d1c2238da7efc775185d355e5e68bd11aae25f47ef8d2f20253f067e0918519ae4ac49378d471bc22ee46d9919ca56347c479b92b11cc630245bf8b7b19ae378469f8e1d273a4de46418f331cfa39545ae88a9280e450c7268e0923e60d4c00880a328a238fc7068ef128ea3c747518f70a5633cdc66b8de11a7e38747bb92b11922515478e8f7b27823cdc69f8cd71c3a37847bb92b1192231dc90994551e3a3dec7b88cb71d364c8430f91311cad4f065ff8cd519b2395c4908cb91ee21b5ca2c817b2782187c92f884107aa3b12a2ad1851a8e2ee46d9919ca42747c46f08cd71eee4ac46489213196e31dc8c28efd1a7e3b6c73b8f7b1d223a6c0bd9455230a25f46ab8d471c51515693794551a963a4c73e92830f7239341a98c211cae300c6f5545592fa355c7144edb9e6e387478e8d47177236cc8ce52139e6e461470e91591ee23a4478e8d5712fa351c7144c919e6e3ddc95891851e02335c70e8c9116fa484c76d94751e3a515469f8f7b1caa31dc8c28c9119fe2dd489087b92262395aa2ace911d662c22909cf77256246146488f0116fa335c8f88edb1e6649bc73e4d3f9a7e12749094d5b9b52356a909d21328aa3c045be8df126aa2f1c99d926f177204d46d98f269d0b2ee462894511d0a04d46a18f271ebe0a3c8f95455a42651549aa8ed50cb639dc6f88d3f256e3a446d18c0717fe305481992c3192a2f1c99d8d0f136e39d477a8ebc9be3484c7bb9355178e4cec8f5926e9a1f515460a90332586325469f8d0f05ca37c2a2acf0126aa2f1c99d926f230a515469f918526aa2f1c99d926f1a9e474c5dc8c49028a2ff28e9cf01230a4d545e3933b24de351c7428b7ca8ab071ca2a4c959e023ddc60a90331a7e3784958918519222df41a88e68a42730548198d3f161216ec9098c951f82474c8c24c959a7e2c249698bc716d616ec64a8f5d1ebe47e472b8c1520664d5476a865b1a4632dc5bf8b7b1cee47749098d3f16122f1c5b585bb192a2eac9aa933b24de351c6d9919ca3bb46146d091dd26f6020493d8e90a427378469f8b0925a62f1c5b585bb192a3d7472b8c1520664d5476a865b1a4632dc5bf8b7b267649bc73b92131faa3a446e88da901024dec2899184a6f74b0c9bd91d0982b47c49aa8bc7267649bc69f8adf17f2208c5c88c151f9a088c5be8f011e9e2c225e3ce5717022f1c8c293551a7e49bc21886f70a263f645f78cf2978f4d5469f8b8124de2f1c63e8b1d1b22370c69f8fc119ce49f46598da1192e4d5476a865b1cee39cc94192d722d236fc4bd9037136e) (q (ReplayFast.packedGroup 6 0x3b049bc824f274d33ee5dc8cfb051e34c479392f327d1499679b8edb230a196c76a8e631b8a387478e92c9181249947538c1123f13b6e79b8dc51c3a3c742898eda9cab3cdc6e28e1d1a7e375c72a8d0b1b7640cc7bd91850cb63c749518da91daa3ddc73191f924ca3022755cea1259130266048eaa9b8b37146c48c791ad6308c98e8c850f723ad40058f6d1a26313c5ba8d9f20464dd2611cdc51b7631e49125375986630fc8574dbb963a395a6e2cf371cae46146c48c79263a4b2469f8dc51bae0ed46858ca5206644ac7bd8e170cb636ec00587a31d6a4ea47e38e0f26ea308c72c8e911e4a33fa9bacd89230a371472b8c791bae0ed48198d3f1a163dec32d8dbb1612002c75a8fc726ea2d7c7078ed51cc6458c6fc917326f2496c9178d4d0132028c7f153e39b4a4f8a6ddcf37230a4c7479c91911c6e36ec6a08035257e3fca6e2d2c91cae32ec6c48c79263a32146b58dc51b1231e40058eb51c5d37168c89279082206d45ff8dc51b4a1ee47048c3f1866396482a504da59232ec98e8f091efa413465e52c9a3e234fc964903319d2443c7b88f7b1f06196c5fc8ed51cc639f485391f1221e33a469f8f711ef6196c76a8e7d1b123e0c98e8c731bea2f5c72b4df5a39a395c6d08b1d1bea3b7c03880071fd63fb444b8ed91a26002c3d18eb527f1429e8c2874b214e3c0495c8c0903764f5c9bc4f719ee22f5c72b4f71a21e4c746398f7119c6001c038920b230a36348a98df5239a395c6d08feb1fda1d6c76c8d131e32002a7b8d1f119d24b248198e7d1daa196c7b893a3268a3c029d1d1f1259240cc6748e7d1daa196c7b88bf91cee443c90591851b1a454c98e8b091cae2dac6d093a3192600343158e90a41747c467492c920661d2c9058d0b221e31cc8908f37221e362496490330e964c746398c851d6a38240059137232249e47b881b50b22418432d8c0716ea38e48608c57253e2df434d8c30a41739f476a865b1ee21a4495c510f9e6e4b24819910f17f23dc470e8f1d17ee2ef49058f37259240cc8878bf91ee2196c76a8e631c3a3c746048ddb18224de492391f8a4173c046668b7d026a36cc793510f9e6e4b248198e1d1a7e443c9649033177a482c87b8f6ea21f3e0c8ac8f710cb63c7476a8e63221e47c479b9195230a33a476a8e7d1cc64b248198ccd24e238dc628945128d21cac31591f316123a441478b6926cd51a69649033232a46146858d91250651a475a87b71d123bf46668de924c639ca887cf011812376c6089379248e47e2a34cccd177a51a47dc8f2b16fa0714887920f0d4a3c9a931d2c92066498c57e8be71b42403c99883351bd6341c09a81152139465696490330e964652905d1f1241633a476a8e7d259240cc95f8f371cae31c469792c92066387469f8d911b422c745d58f1d1ef62c2478c8dfd0f6e50f2905d2c920662ef457e9248a14f4b24819874b238a429c5be4ce9a5924ee48194edf9a5e3b7c7268c7119d23624a2d4ce99e6e4b248198e1d17563c72671cedf1c9a338a89bd2c920661d2c5de8691226d429e9648e1720654b268f88d3f18ee4b248c28f33214e3e0c7b88e9b0cb63b5473e8ce906a639348904ce9a3e23cdc8538f711c3a4b248c28e571e66196c76a8e7d19d23c747318d3f1f063a6c6598c771f8240dc7c982e509c6482c7bb85131e8e2ea2853d1f12592461472b8f3319663f0469f90a719d239f47af8ed50cb639dc7bd8e9b225a2c2430f91311f5944b67a6912d09c63bf46c28ba91eed44b68f88d3f2592461472b8f33214e33a473e8ed50cb63dec74d8c85196635b463b8fc1206e3d3417286bb0ef62ffc6f5912d1b4a43fc511935b22c933a66c48ce8a14f3cdc8f892c9230a395c7998c771c3a34fc85392c9230a144c9a850a79e3a49bca3a8f7b1cfa3a6c8908b091d3632cc3dc91311d663a42951c51328a14b2672b8f372592364c9618c771f82387469f8c971b4232cc5bc8edf25463f0465990a7258631dc3db85c11c823e4c81b8c7d09be3582951d2a318ce3744395912b1ef63e0ca388e9125ae4b2c78e8b5916114b268f890a7258631dc7e092c92632395c6598c6d1f36395c1728bff1b2e1dec6598d6d214e4b0c63b8fc1190e47c498c8e571966368496490a7258631dc7e08e091cea45ac8e88a6121d6187c7c988131fd634dc6c39197195a39f2643c9b720b2321a7cdd03706a63e6c7268cad23a239f497e8e471edd31b679b91f12592395c5eb92c31f82387469f8f7b0cb63c7476a8c6d1c8e39f282cc4e31f2543ae85690ea990f321c82c4f9b9b42187c4db8e41215a44c473a8f9b1dea46cc5ff5319992e395a964ce571b1a321485392c31bbe31dc7e08c971ada368465992c91e122ffc98c8fc12596380c5c05319a5ae46ec98c89e11ad12e0682b91f118e6461433b8b75170236340da8f6d23223ad43d193f91bfe46145ba8d8d1eda395c8b6918525864ee48194dff9cfa3b5432d8f7b22a645b472b50a7a14e395a760cd2723d651448f950a7a5863f046598c77214e40dc1728bff0ef644b2853ccb31b424b0c7e08d3f0c3e26dc73a8b092422429c76a8cad24de196c6c38e771ef63dc47f591311ba22d6474850a79e6e47c47e08c772422187c85389b71cea4b0c6d08cb322d23b041a98d851c9a48946ff8b851c3a34fc7318e7d176e) (ReplayFast.packedGroup 6 0x2f646398dd72322002c3d1912f1976420ca2c8ced189e3c2486e5333a66647c47398e770cb64f5c76a8e7ca66739cc7bb8dd71cee196c63993331fca3a6c9148621246a3b5473191631b662d5c9178d0117924de27f2d1f11ce645646398f771bae39dc32d8fe51bc248d476a8e7d1b1238bc3dc8eb51eda34e27f2ce731eee39dc32d8fe518e6375c0058eb521b64b727f2d1f11f0a3b5473e4fa18ae6052c2c28fa0a66739cc73b865b26663f9475a90da9a7339cc5bd93091bae2f5456f944f225632ec6ad86d728b23e448b48ed31a722fdc46b90929f7322bc03990149eef4cd473991f11cee196c7bb8fb927ae3b5473e4fb99ce6456474d8fb92451371600593331f0b362463c8f849f73378491a8bf915fa2ef47dc52299ce61a4c6c48c73161239dc32d92292666399475a937927ba2eec8958db31dc13a6e8f88e731cee196c76a8e7c9eef3ddc7508bd51d3639cc8f88dbd1cee196c6f0923515fa38cc76a8e631cfa37147398b7b0d26362491a8de118e6162477c912b1dae4f742b983eb18ba4e5a74dce9b1b1a513c79e92dc9b1b39cc5ec8bd51cee196c74d944f1b1a3a5c81986211d5540ce73990331b7a39dc32d939318e606d49378d8923223dec95f526fa3e239cc73b865b1daa39f29c9d3931daa398a819cafd1c6640cc7398c731cee196c6c4926f1ce606d46398d892322002c78c8589225549be9998e651e324de41d1912aa45339cc3498d8918e62c2473b865b036a18848c8800b1d6a3b549ee8e632256458c96992291a013dde73991f11cee196c9eb8ed51cf93cf66c492eaa5bb39cc8f88e770cb63b5473e4eaba6663aac7f24d8d9ce647c46398c1f183a39dc32d8ced1daa36346d08e7d1ef62c7479c919124f24b740da90aea06747c473e8e731cee196c76a4e9b9ce647c46398dbd1cee196c9848ed51b1a398c73e8f7b232206d46e2d33327263aae75a93a8a72739cc5bd8e770cb639949c9921c9ef731cc00587a31d6a4fe2739ce7316f7114c69fd1f11a7e2dec7bd865b1daa3aac8c28dc51e6639f25bdcb7b1d3640cc7559185177a3cf47bb80e324de351c0938db323393dde74d90331eee37146178f5f18112dee74d90331b8a3cf47bb8b7b16fe30bc7af92731e0205749378da9049e47ca780ce9b206637146178f5f1d3640cc6048f769b533a6c6084c2f9d5630bc8c24f779e7a3aac7bb8da924de3c0476a865b1cee46143a58de32592395c70b8cff16fa1a6c61891351a1a3ce43d193e30dce25f47484f3da3e23aac8c28dc51cfa352c79e4e9b9cae4b2474d817b196e3aac6f18c7725921b5c7be8e9b02f626dc74f8f3498ef31dc7c94f7da3e23a6c75591851b8a395c7be8d371a8e352c73e904d24dd3df68f88e571ba23a6c964817b196e3aac6f191851b8a3df472b92c90dae3a6c0bd8cb71d56378c8c2823b1fba34e48b4861f1f262ecc8cc4fdd9d56461411d8dd11fba2fc48d74f7d9cfa3b5432d8e771efa4b2472b86d71d3605ec65b8eab1bc634e48b4861f18ee3e4a7bece290a262c647be926f17a22f345848f4d2896187c6ad8e909efb3c047559185259233fc5be8f7d038e49ba755d1f11e6e34fc7558e1d1f823c747bd92c922a6395c667861f1b8a49bc73e8dcf277240ca7e0d2c91f8240cc65b931d1b1a4b0c7848c73190a395c64b8d6d1b42373c9088bff1a26390461f8c331eda49a27e0d1f11b8a34fc7e08f7b0cb63b549dc8e7c9f833f048a9931d17aa473472b8da11a253f068a992c9199e395a689c7a31b1a3ce468992dc9d573aac6e28f5f1a862efc7244eab9d5640cc96192c9196e3f0469f8b09256a47ac3de8f77184a4efc6418f6b248e187c8fc8d1711523d543328fe32256048c7488d5b1cad4efe95a91eb18123dda95acc251b6647c475590331f8237149648d3f233a4ad45d9865b1ef64efc72b4c25a3e23aac8198fc11b8a4b2469f8d431cfa3b5432d8f7b18ee4efc72b4eab9cae47c47558dd71b8a01047af8d3f1cfa3b5432d8f7b184a3c046668f772592349c67d8ec123aa1cac9ce8e4526f130969648ccf16923092755d1f11b8a4b2469f8eab1cfa3d7c76a865b1ef6454c5c88f011cae333c5a48c25981231d46124b9195fa47c46de8dc51722333469f8eab1cfa3b5432d8f7b259236b47dc8e3316fa2ed46e48e570dae3a140cc8f789d0b37147424eab9a863cf26d4d1850e9636a26e2cdc51d5649bc7318d311e0234fc9328f7b1cee395463892c9224215cc3dc8e4d09aa0d4c7539033177a3cac9cc8dc90e1233ac0a58fa10dae395a5e4cbc916113cae9648bf719fe516472b5399a7323cac5f28fce9d5734fc9328f7b1caa3aac9c093e91cc634349418e4d06a63a9c81992c91db651448af8d571d4a0fac1588e771b8a4e742b9932d26f243345e78bd323ca1d349cb8ceb0e121f449748fa91b56370482852e9a5d23e92866d4511a4e2ee47808cfb219a41bc78a91570e9a3bcc9cb8ceb0e121f446f28b7d026a42849748e80a143220485053e99a4e34fc9328f7b25924fa472683531db63a9c8198d311e0233ec8ea939d1be54fa669f92651ef6395463891209a6334fc9328f7b25924cb46044ea7a5923f049a04edb9bc24d0464d52659e6e371470e8f1d24ca3ddc8f58f011db6461432d8ed51cc6349c63892c9273a3a9c8198cfb23aa)))) (q (q (ReplayFast.packedGroup 6 0x42bc6209159170e37a482c8dc316123ddca3a8bb921ed4aae5848c41269a456460e8c1f24421ee48578b872666196c76a94751cc64aac12791f2a74f33b476a8e7d274e501c3dc90af18960a344548dd7265a3d546f6912a989745645848cc91eee51d46258bb920e22e1c6e190f6a0e34d349558d00a1ef4aac87b9071228e3fba620d2211c12004460e8c1f0f7242bc1f5828d0d263102659d0592666196c6598f7720b24b846069159183a307c6eb92270f7242bc24b8de916124ccc32d8d931a4132ce76a8e7d18e23ddca3a9309289e33b46eb8b09196631c4984944f1ada33b46eb8b09197650e465d8c711eee51d46768c1f183a4ccc32d91210dae1ee41f58e4d22d242bca2c8eff06a635d46b890b72682019c74b918524e238dc21a9394a87344ac6f6943913ee4ea46618e09228240dc3bd90651b4a4252659d1591d7232cc3498c71183e30742b991210f720fac85784970ad63f449274cb3a75244ac7268ded07ee0d4c6594eb999923ddca3a8eb91e524de2a1cccc91eee51d475c933526f1303660e8c1f1bae489c3dc90af1d6a1edc7268b092666196c606908328ea50e482f4c0da25630346d18f911a3a0f8478f8b6920cd3036a3a8bb92666196c76a8cc91f0a398c99a944f26f23cfc85c922f16d230347c68b7c9bdb2b7c74b52e1a666196c76a8e7ca0b34ccc32d905925c237b48ef8c4b1daa125c73e8de917ae40c2970d3330cb64b845ea93330cb6399475593330cb62f447bb856b092e2c24999865b1daa51d46648e7d18e21a4c4fb93a9249e333c3dc8eb51c9a44ac4858ecb26f2411468a8b0916d24ea47268b1d273e4d9c7c84d15a89e3aa41a9905f1a2a03246778ed7199a22b43e88e3297a3364c8ac4e6596123ddc999865b1cca2c247bb8bd116124ccc32d8ed528ea332473e8ccf22564cd49bc90b9279641125e8cd2122b14b8676a92e11cf937a63498d911bd22f445e7944f1b422c7491383eb1d6a1edc7f68feb1bba225c6e88d3f1cf6411c6d78dc1031e43cc2b9912aa0b34ccc32d90591eee3a947699221183a307c3dc824f215d3b4e9108e0900220fac60e8c1f0f7242bc1468693161231048ac94751da62c2460e8c1f24421ee48578b871c9a0d4c63a93330cb6261c61c903918a63182769d34d19924aac680505999da3b5473e93a720b22f5c8185059a612513c7bb94751612332467690592612513c7bb947517721a4c6768c751da6386c8958e9715fa36b49fb91e0a0b3456482c8c75004a44847268353187141669a692ab1a014e9e63a824f274d40e663a9039195e4162630d2ab182247ca61ccc391d2e4f1c82c4c39977243da620cc7511524ccc32d8c4118723e746d98c5d18c21dc48f694751c2238da752d3330cb63b5473e52e199da4b845eb9030a5c31a4c60e8c1f25c24ea43dc90af1d4a125c9368e4d06a60fdc1f589f71eee51d46388ced2612513c8b18ea11fa244ac7918e97266e32ca8b1d309289e3ddca3a8bb90d26307460f92e127521ee48578ea5092e49b46e0856b1c9a0d4c75a890b13ee363c63893330cb63b54731916319da2c248ac8ed3225636c49bc922f16d23e4c1da8e9715fa36b49fb91e09f274c24a278cbb1ab64d9c7c84cb399663e4c81b86bb1f7d3f466e0856b16124e5c4608ed71a7e4aac4b589c50c0241147e888c726f136c689591591b622d8c86893731a4a3e4476b8f0f25c6401c74b8dd11f294b865848f7728ea3ae49bc93330cb63b54731916316123ddc99a5017a5a6405c6804eb997724ccc32d8ed51cc6458c79f90b9245e3e345b48c0d23c13b4e984944f19da15cc36b80251c761ee4726945909aa0d4c7698fa126823b5c74b87611b59364e2b58d931daa39f44fb93a91d6a242c3db92c11d722c2478f8db325c13ae67c881691d714b066c9872b130e4b029b3c28f26cd3b2e8958d931b622d8c8688d251f223c3c0b490069ccb39949498ecb266a4de2690cb6b1a424ccc7bb93af28ea33245dc8f2926f2411479f90b9181a35147c68a732122423c70892e1239645c469a4f2996d63ca46808d450cd24c0a99ad40516c634946804f859b4232ec9cf91691f2236fc78f8d1d16d2419a667c6931b2231c44c393dd0f723934667905f287331c43498d9127ba0fac24b8ee9086a4e0471b4f77a666196c7bb8ed523be312ca1c8f851cfa362c99a4f8598f237147c28eb527f21e8a924d2bf249133267398cc8a08b39cc822922e9bdf2dec6f74d259ce6349479b4f1f9ce63c7c73b865b1daa398c6219385245e396c9bc91f7271a39c29a6ce732699461679b8ed3230a088c8e74d3f9a7e3dfa765cf371ce63b2aa3ace7328ea3cda72fcb7b1cbd4dbe5bd936ea6fb4df48f84df99bf2496a8e5cdf923953e465bd8f90a3c739cc8f151599ce64562838cdf91ed241c2999ce731ced39f673e91f0a3bf39cc8ef4ed796f63b5a895ce73225538de71b8f369eef3ddc9998d8b9ce639dc32d8d8b243a05746c5521d85a63b547318cd12439362e6c590571c0639cc79b8e770cb648d48e34da39b4630a26c5cb091b1639cc5c38e770cb6334476a8e630c4247cc6d992389b1739cc79b8e770cb648d46c581b5225d362e82b8e03238f3ce48e35235808248d2897ce7322b239dc32d8cd1225e34dc6c58f991daa4de47319163217144be73986112256) (q (ReplayFast.packedGroup 6 0x384480e8e37143e1d347658cbe9937326ca3a4d47a8ea36cc64d92a0a327464c6a38d3b19da3d9c71b5193a8ea36cc8c94e97a8ea3a5c44c8c50a81f31c4a0785f51c761ee41f58e4d20be0d4ca2c932119a5501658493330cb6501476a8e62a80b2e14a3a93330cb64a4ca0290b923e650cc9bc5405a8ea2e14a028d669b7b36f4a3ad4751e66397c8ed872316122dac62191db2666196c9498cd11daa389485c8e631d2a038c6464e5fa3b6310c7998cd122b2038c39191e31cbd3ccea3a8f3322564ccc32d8ed51cfa476c6c48c452666196c76a8e6318e62c245ec8bd5261233b470b90b523b62c246228ced1c2e36246398f3d21b62fe4a2d8ca519464b4c7268def236a4c2aa2dd1db188a2c24a2d8def237a4c2a86dd1db1e7a2c246228ced1c2e362463993330cb64a4c8ac90db1ba641743dc87a31f8e46446f08f131a9a37e28c8d1db1b2a30ec639919124f216448ff50dba3b6365465d872318763cf46c480e31ad631cc58493330cb64a4c86d87b91d6a42c46ad800b0b223e448c890d11bc24de46a690b8a16b513c85a8cef0f721e8c98f90db25a6464493c915918b2315c2c8911ea6134c2481852d3970a2c249698b6b2666196c9498fc7275237e48f98bbb055e38aa6e9d1db19da374c5388f910a220f849c54e178862385c77e869b238a0d4476793ef22694c268ed93090862311479e8e9715fa38ca984d1db1b1231145ea9309289e4bac74b8ded15fa38ce2c492bf1c653cce79993330cb63b54a3a8e7d1bbe2c245ec8e4f0f723ad40059079216a3cf40128f391bc248649858cb922613ce68ed8d951ad6362479c927918aa46ec6d28c4ea0f3476c72787b922b242d436b8c5920f13cce79993330cb62f6476a94751cfa31e42fa912107d63cf478b4f33a3b64ccc32d8ed528ea3ccc73e8bbd1d2e31146764f33a3b63ccc999865b1daa51d473e8c4519da3a5c57e92489e67476c8ac93330cb62f6476a94751cfa393c3dc90b50dae316483c4c439886476a5c2cb8523b536566ca91dba3b63ccc7bb540f8bea285c70c940ea3b730148ed4e1b803e071c77e4df7851a37dc70d8e011c1930167bb851317723ddc6a38db323393bf66028efca3b751d48ed93330cb63b546648e631cfa2c2460f8c1d27ae1a4c9ee87b907d642bc31090171b6631748958573272e3b5c987929d26f2345c953922ea37b32e46d291bc9c0342d45a44d4d9a9a1bdc74b8efd086238047148deb1aa63542a2dcd8918f21ee43d1945a9e733ce415893eb001544c68988eb31f212fe66f08bf91bbe3cf474b8efd2616331c9308e6897f32fe45de8823154a3f3290ccbf924314f766c493dca3b751d48ed8de12666196c76a8cc91b66398c73e8dc527ae3ad4727912b1a32388c9bc8b091776340c9eb8f7725f23a5431091f31a9a406a8edd1db2666196c76a94751992398c73e90ad22564f5c7bb8fe3215a44ac6d98d189fc7388c9bc8f13922a3c4a68ccb091a323ddc7f18bcb253b4f5c9bc929d0c4242e27f1cd4d1fc542b63498c7322b2307c60e85731c9e1ee41f58e4d2152381c85690af1cc206d424b8c5d1dd24e5c78b8c8b19761b5c0128d5b28b2468c831824919ba4c6a8edcdb323b5406e917901b23e5476e5848f772666196c76a94751992398c73e8dc527ae1a4c75a91db1c9e4ea4895905917764de46fc8f3f1a9a3f8a82ccb091eee41646a68df91796340282ccb091eee41645848d191fc62f2c6fc5059a45e340480dd3791a2e406a7f1c4871fc53dde7bb8eeb20b13dde7bb9474a0b3416492793351d7222a4349828d1eee3eaca3a8ced183e30746f093330cb63a849388e371b064ffc3dc83eb1bf642bc77f90f1073a10d495e8ce1202a4e548798e97255a32d465891b11ae235bc99b8cd9216a230454e8a21201251c2927d0591bc23ddc999865b22b2493c912828d11523104a3a92711c6e4ffc75a8e0906ba00447e552259eee4894676947517723c6c6eb93371d2e2bf46d691e11b6632ca78dd2252666196c6f08f7728ea49c471b8d8317723c6c3498c71183e307471787b907d642bc77f839d086a405466d8deb026a36cc793524fa666196c76a8e7c9d731a4c7bb8fab28ea2c2460f8c1d1bc24ccc32d92711d7238dc6c789f727521d343dc83eb1d6a42bc77f90f11216125c1ce924f26c6405466d8cb124ad338666d8ce120293eaea3a8fab051a364460f8c1d0d2648843dc83eb1d6a42bc4858eff2666196c76a8e631bc249c471b839d086a3ca480a92bd1f72336c74b8efd1bd604d46d38bb9170e2dc460b919a9f573eaca3a52bda57a3b5c40e90f302963c8c8954fab983a307c6c88cc927ba1ee48578eb512160fac77f86931bc24ccc32d8fab13ee15ac79492711c6d3eae5848de11f553ca61ce901513ae4d8a7d5d3330cb63b547318cc91e523eaa7dcc80b1126313a9eec69318e22c249d493dd202e44aa99ad3330cb63b5473e4fcb9c1a3f2a912cb091bc24ccc7bb865b28ea489476a8cc91d52398c3dc93a9266948966f08f77266651d49388c7122b2307c60e865b244a1ee48578c71244a0fac77f8e4d0f7236445848e37073a10d47dc90b521063e1299ad3351f573eac9bc4cb3826a247c793505997aa41646eb8c1f183a4ccc32d8cb3274e32cc7bb8ea5255632cc4548f771d4a307460f92210f72) (ReplayFast.packedGroup 4 0x398c1468693115231d461b8c1128ea476c5dc93330cb63b544c68e9706324e0c6288cbf26fa37841138c59278e488a608d1f3269a510c7ce84e318213ad675a87b707d63bfc11393f31f0e334a6decb8528ea36f49c0912b17723a84a0293330cb63b547318e7d27523b849bc91d51d6a1edc72687b91612351ca3a898d1772314418c85f11bc20ec465f8b7d1d522de46d1944f1aba3e42770cb091b663b829c0cb85280a36f4999865b1daa398c73e93a91d6a242c3db938128ea4ccc32d8d8f1c6e36cc7085381a6f24754a3a898d03322ee4999865b2702314418c8e371bc232fc3a692c099db386c6764d8fa3b64ea475a890b1b1e06646b1874d200e2dec8df4dbd970a4564a0293330cb63b547318e7d1b7a36548ed9475275239341a98d6b18e21ee41f5869313ee47b48ed9475131a4ea475a890b0d2627dc6c78bb91ac64ccc32d940f23263a5a8f6d1ed1a8e32dc71a877b25c651d46f08e1b206e3aa467652e39b664a828f6cd9523b651d44c68bb92666196c74b938118a20c6471a8e371bc232fc2c883ab0e9a4b8c8f64dbda3aa4de4a3a8dbd27523ad448587b91c9a27dc5dc8b092666196c9498b63203a476c5848b6309aa381c854915918764dbc78289c11f2234748338dbf17b2417c65d802513663e84645501d9b66))) (q (ReplayFast.packedGroup 2 0x3a8675091db170a51d46088b092666196c76a8e63051a1a4c4548c75186e2ee46a291db28ea2ee4999865b131a34dc70787b91b66316465f8e111e4e3aa471b8de11936488c75a8cae9a8b47cc6a2934d28863e746d984e31936467269bd4751a6e36446768b9698233a848ed8b8528ea2c24999865b1daa) (q (ReplayFast.packedGroup 1 0x350e6de8d4328e936f66de93330cb639f48ed83551b7939f673e9475170a4ccc32d88a91daa398c75091591bee326c6d992e7254247ca73eced51cf9) (ReplayFast.packedGroup 0 0xd431b7a39246de8bbf28e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40100000000040080060000008000040482000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40100000000040080060000008000040482000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,34,47,58,66,97,103,106,114,135,161,162,175,186,224,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b67,b80,b81,b87,b93,b112,b117]) rfl
