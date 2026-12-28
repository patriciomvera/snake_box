import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 851768033450251791294591041560)) (leaf 69827243532351)) (.fork (leaf 4358513) (leaf 4522487))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 109410601984131)) (leaf 4309293)) (.fork (leaf 56908557) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 124806046703747)) (leaf 56892171)) (.fork (leaf 1143928535577249675705230868558) (leaf 120406925860891))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 112705109794829)) (.fork (leaf 68726792233005) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 56875785)) (leaf 436126442177)) (.fork (leaf 4530727) (leaf 64328208916533))) (.fork (.fork (leaf 39034206347267) (leaf 4522391)) (.fork (leaf 455456154355) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 110512261243017)) (leaf 4456865)) (.fork (leaf 52212482138) (leaf 4243755))) (.fork (.fork (leaf 53565813) (leaf 47245819920)) (.fork (leaf 54876693) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136904835915945)) (leaf 46843117578)) (.fork (leaf 44535388905489) (leaf 134702322573365))) (.fork (.fork (leaf 54696447) (leaf 812149115899509319876720771140)) (.fork (leaf 4506001) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4506057)) (leaf 123709890928845)) (.fork (leaf 57613155) (leaf 4473271))) (.fork (.fork (leaf 4407791) (leaf 4235779)) (.fork (leaf 4407703) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440501)) (leaf 931005867666333555936184696888)) (.fork (leaf 61029808365639) (leaf 95119232573485))) (.fork (.fork (leaf 128108608430249) (leaf 55024167)) (.fork (leaf 54532587) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 7129)) (leaf 136903762026697)) (.fork (leaf 100617059360903) (leaf 112706183602245))) (.fork (.fork (leaf 58384665) (leaf 141303956119745)) (.fork (leaf 52822711) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53331750395921)) (leaf 4530727)) (.fork (leaf 461496689413) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 470893077275) (leaf 841863304062557166928214392852)) (leaf 121510062301261)) (.fork (leaf 4497955) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4456841)) (leaf 1153833264669796396540917596242)) (.fork (leaf 53823291506) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481186525208)) (.fork (leaf 4407759) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1049843277800703140339202981928)) (leaf 461765157637)) (.fork (leaf 1247920940039705221736103870584) (leaf 4342033))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 38655893521)) (.fork (leaf 106114751783085) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 56515293)) (leaf 455590388467)) (.fork (leaf 18143888236565) (leaf 116008879808643))) (.fork (.fork (leaf 4374801) (leaf 70927023825007)) (.fork (leaf 124808194449539) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4571571)) (leaf 4522491)) (.fork (leaf 4587981) (leaf 55530236715013))) (.fork (.fork (leaf 56630687899719) (leaf 62128917192781)) (.fork (leaf 101716973658265) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 737863646672391243276268879882)) (leaf 70926889394241)) (.fork (leaf 464449839883) (leaf 38521659407))) (.fork (.fork (leaf 44964896879) (leaf 68725987057741)) (.fork (leaf 66528440279095) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4473303)) (leaf 653)) (.fork (leaf 4374789) (leaf 84122371432583))) (.fork (.fork (leaf 123708011454609) (leaf 61029808365607)) (.fork (leaf 434515632827) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 657)) (leaf 792339655980340863884071403552)) (.fork (leaf 112711552868493) (leaf 679))) (.fork (.fork (leaf 4473317) (leaf 4227345)) (.fork (leaf 45501833335) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 461630923525)) (leaf 1084509830362490931464203714614)) (.fork (leaf 62125695672361) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4489665)) (leaf 41877512257)) (.fork (leaf 46734143692805) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 693292363247137775041065943048)) (leaf 4456953)) (.fork (leaf 4235779) (leaf 5014111))) (.fork (.fork (leaf 95111044505613) (leaf 141304358969537)) (.fork (leaf 124801482793059) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 55040553)) (leaf 141304224555201)) (.fork (leaf 127008828317795) (leaf 89619526868995))) (.fork (.fork (leaf 119311441764505) (leaf 69826975162423)) (.fork (leaf 970605443289509498214958530568) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 99517815234611)) (leaf 846815668756404478836625424406)) (.fork (leaf 121509793800269) (leaf 65428391780451))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384695)) (.fork (leaf 128104447402121) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 649)) (leaf 114912724066449)) (.fork (leaf 457201197817) (leaf 466194883345))) (.fork (.fork (leaf 4374829) (leaf 673482905652448238364382052360)) (.fork (leaf 1223161534459014884902752075886) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 47380054034)) (leaf 4456943)) (.fork (leaf 4432411) (leaf 66528440148023))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 43085619283)) (.fork (leaf 4505993) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4260209)) (leaf 70927023743073)) (.fork (leaf 53008689) (leaf 24740957921293))) (.fork (.fork (leaf 43756789853) (leaf 172)) (.fork (leaf 55401045) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 85218258296859)) (leaf 139104127393965)) (.fork (leaf 85214097530891) (leaf 136905775325399))) (.fork (.fork (leaf 4292909) (leaf 62129856897103)) (.fork (leaf 66526426865737) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 105015105904783)) (leaf 955748349207967563039883952259)) (.fork (leaf 70927023349823) (leaf 442032743119))) (.fork (.fork (leaf 107213323526147) (leaf 1064700371882249584611865968782)) (.fork (leaf 4555177) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332555702301)) (leaf 4555235)) (.fork (leaf 128106594902153) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 134702591025205) (leaf 124805778268291)) (.fork (leaf 4301323) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 97318389293101)) (leaf 1188499817268446144018875940960)) (.fork (leaf 140204578660475) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 476933612333) (leaf 1109271653573446052925511303232)) (.fork (leaf 56531679) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 54499815)) (leaf 53582199)) (.fork (leaf 53331750035473) (leaf 4407687))) (.fork (.fork (leaf 4489697) (leaf 42414448713)) (.fork (leaf 98416693764227) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4563499)) (leaf 131407277777123)) (.fork (leaf 4473267) (leaf 139105066262651))) (.fork (.fork (leaf 42145980485) (leaf 70927023808625)) (.fork (leaf 1059748007188411278803332268172) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 70927023824991)) (leaf 69823350956087)) (.fork (leaf 123709085556881) (leaf 4407707))) (.fork (.fork (leaf 135805190037703) (leaf 4440451)) (.fork (leaf 4587977) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 106115557138605)) (leaf 134705544077493)) (.fork (leaf 68727060930605) (leaf 57252663))) (.fork (.fork (leaf 55530505183301) (leaf 139103053717709)) (.fork (leaf 1064700371365736244199323451438) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 473711993635)) (leaf 4301323)) (.fork (leaf 99517816021045) (leaf 136905775440055))) (.fork (.fork (leaf 623) (leaf 54483429)) (.fork (leaf 4538785) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136903762043093)) (leaf 127008023060679)) (.fork (leaf 1064685864255900868649226977326) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 56924943)) (leaf 4506085)) (.fork (leaf 4424129) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4268551)) (leaf 42336097181701)) (.fork (leaf 124805644050563) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 122) (leaf 1064700371882245078263190896686)) (.fork (leaf 1010224360840251973481320841240) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 46734412161093)) (leaf 39035280089091)) (.fork (leaf 464852542219) (leaf 97318524526737))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 43488321625)) (.fork (leaf 35737953558581) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 66528305913909)) (leaf 74225826193411)) (.fork (leaf 110511187435657) (leaf 226))) (.fork (.fork (leaf 123709622493337) (leaf 4374825)) (.fork (leaf 137997233119347) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 457335431929)) (leaf 4588001)) (.fork (leaf 58203051) (leaf 134702322065461))) (.fork (.fork (leaf 58384681) (leaf 123709622067353)) (.fork (leaf 593) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 464584073995)) (leaf 911196409186092209084383756336)) (.fork (leaf 99509359501333) (leaf 29140078338053))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1005262323854377006304043515926)) (.fork (leaf 4456887) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 53025075)) (leaf 58383297)) (.fork (leaf 14844279480323) (leaf 4440549))) (.fork (.fork (leaf 106115288719541) (leaf 1247920940039705221737177612408)) (.fork (leaf 72019286728707) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 53332287348761)) (leaf 4227357)) (.fork (leaf 53332287348809) (leaf 4342021))) (.fork (.fork (leaf 130303739125805) (leaf 80823165411331)) (.fork (leaf 57088803) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127005338443943)) (leaf 53332555767885)) (.fork (leaf 106115691372719) (leaf 44025258081))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4473257)) (leaf 57269049)) (.fork (leaf 58384761) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 641) (leaf 476665144109))) (.fork (.fork (leaf 4506083) (leaf 681)) (.fork (leaf 99517413531813) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 72018481422339)) (leaf 140200686117039)) (.fork (leaf 58384725) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4587983) (leaf 4538755)) (.fork (leaf 80823433846787) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1105924)) (leaf 31339772813337)) (.fork (leaf 4260169) (leaf 134702322327605))) (.fork (.fork (leaf 7194383321030331514884) (leaf 128108608643239)) (.fork (leaf 44535388905541) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 99509359386645)) (leaf 4358525)) (.fork (leaf 106113677861009) (leaf 4424081))) (.fork (.fork (leaf 55450203) (leaf 476799378221)) (.fork (leaf 141302345244833) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 58384705)) (leaf 136901614280857)) (.fork (leaf 4325697) (leaf 4505987))) (.fork (.fork (leaf 4440533) (leaf 99513654485043)) (.fork (leaf 68725718556749) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1208304440598833875863278780520)) (leaf 111610833232003)) (.fork (leaf 141304358969569) (leaf 53328528777233))) (.fork (.fork (leaf 4538779) (leaf 452771472107)) (.fork (leaf 114912724033613) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 53975463)) (leaf 54680061)) (.fork (leaf 1030033819615609698666218127392) (leaf 54155709))) (.fork (.fork (leaf 42334217707533) (leaf 133)) (.fork (leaf 1143928535060736335292688089166) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4260159)) (leaf 35737953542169)) (.fork (leaf 4473321) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4456849)) (leaf 110510650499207)) (.fork (leaf 55073325) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 643)) (leaf 250)) (.fork (leaf 693292364427837485998026178580) (leaf 4456911))) (.fork (.fork (leaf 4571585) (leaf 62129722466349)) (.fork (leaf 787387293610801321311109234718) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 137996964618331)) (leaf 66527500640329)) (.fork (leaf 4292907) (leaf 139104127590573))) (.fork (.fork (leaf 56367819) (leaf 123705863905425)) (.fork (leaf 68727329169461) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 51129505521691)) (leaf 69827243728959)) (.fork (leaf 4506031) (leaf 48933972287557))) (.fork (.fork (leaf 130307497500845) (leaf 141304224768245)) (.fork (leaf 98) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 139104664461493)) (leaf 72022507970563)) (.fork (leaf 53795217) (leaf 4456897))) (.fork (.fork (leaf 119311307448517) (leaf 54335955)) (.fork (leaf 70926889525345) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 125909316690019)) (leaf 53332287332425)) (.fork (leaf 4456905) (leaf 4440499))) (.fork (.fork (leaf 136901614280873) (leaf 53746059)) (.fork (leaf 29140078370853) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1064700371882249584611597336622)) (leaf 55958169)) (.fork (leaf 112707257344069) (leaf 41743278143))) (.fork (.fork (leaf 65427854778423) (leaf 4538835)) (.fork (leaf 615) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 106115288703129)) (leaf 125909315919971)) (.fork (leaf 136901614297269) (leaf 62129722662957))) (.fork (.fork (leaf 51407077454) (leaf 4571545)) (.fork (leaf 56171187) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4342041)) (leaf 136904835801289)) (.fork (leaf 444985893593) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 4227393) (leaf 35737416605713)) (.fork (leaf 4555201) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4465183)) (leaf 452368769771)) (.fork (leaf 123709890896077) (leaf 54628696190))) (.fork (.fork (leaf 138003407790235) (leaf 66528440164439)) (.fork (leaf 62129453998121) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 125908377215173)) (leaf 445254361817)) (.fork (leaf 70926889607261) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 70927023808577) (leaf 127008828055651)) (.fork (leaf 792339658304644129070137081888) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 931005867666333557036501762104)) (leaf 106114751766697)) (.fork (leaf 931005867408065628105368862776) (leaf 53328528793617))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53401953)) (.fork (leaf 139103322218701) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 70926084202601)) (leaf 629)) (.fork (leaf 99509896388629) (leaf 4456873))) (.fork (.fork (leaf 435992208065) (leaf 15976151900248694787)) (.fork (leaf 66527500755017) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 118207768879239)) (leaf 53331750412365)) (.fork (leaf 4588027) (leaf 114909770817673))) (.fork (.fork (leaf 31339772813353) (leaf 56711925)) (.fork (leaf 464718308107) (leaf 127008828350631))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 46173003905)) (leaf 4596271)) (.fork (leaf 45636067449) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 450892194535) (leaf 18143888220177)) (.fork (leaf 141304358772929) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 585)) (leaf 58384669)) (.fork (leaf 101716972740661) (leaf 4465183))) (.fork (.fork (leaf 53205321) (leaf 931005867666333557036501631032)) (.fork (leaf 4440573) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 62126769446957)) (leaf 693292364427837485998026178568)) (.fork (leaf 21441483431939) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 112705378295877)) (leaf 4268551)) (.fork (leaf 30238247673863) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 58039191)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136905775308983) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 58384741) (leaf 467805692693)) (.fork (leaf 812149115899509316028228730888) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1109271653573455062323789299776)) (leaf 822024830477183337389646970892)) (.fork (leaf 4440475) (leaf 470624609051))) (.fork (.fork (leaf 4407727) (leaf 55827081)) (.fork (leaf 635) (leaf 4374847)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 437468783299)) (leaf 473980461859)) (.fork (leaf 631) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 4210987) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4538775)) (leaf 4260161)) (.fork (leaf 100617059377319) (leaf 39192829977))) (.fork (.fork (leaf 4260137) (leaf 4506089)) (.fork (leaf 101716973494325) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 120406926254107)) (leaf 91819355463811)) (.fork (leaf 4522497) (leaf 43354087511))) (.fork (.fork (leaf 57056031) (leaf 693292364427729395758477246472)) (.fork (leaf 457066963705) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 5021876)) (leaf 62128917192777)) (.fork (leaf 50601672770) (leaf 4243757))) (.fork (.fork (leaf 4571543) (leaf 4309291)) (.fork (leaf 732911281978543928618877485064) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 105015105872015)) (leaf 89620063739907)) (.fork (leaf 58399683) (leaf 467671458581))) (.fork (.fork (leaf 72022507954179) (leaf 136903762043081)) (.fork (leaf 911196408632676376074215096368) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1242968575382764907675556167798)) (leaf 106114751766673)) (.fork (leaf 673482905652448238364382035976) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4555257)) (leaf 4391281)) (.fork (leaf 4424105) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53762445)) (leaf 4325755)) (.fork (leaf 1005271995260933923337441165334) (leaf 125906229502117))) (.fork (.fork (leaf 55531042021381) (leaf 460288582399)) (.fork (leaf 53331750395977) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 58384737)) (leaf 673482905652376172523805573128)) (.fork (leaf 1049843277800734667185862017064) (leaf 734096635537178628))) (.fork (.fork (leaf 54352341) (leaf 99513654550581)) (.fork (leaf 123709622493385) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4260113)) (leaf 1084509830362490931463398277174)) (.fork (leaf 69826572574823) (leaf 452637237995))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 66528037642343)) (.fork (leaf 57731273482279) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 577)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905641205941) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4588005) (leaf 96218610196615)) (.fork (leaf 665) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 137997098901595)) (leaf 56138415)) (.fork (leaf 29138736029701) (leaf 99513654517813))) (.fork (.fork (leaf 56628540137479) (leaf 4555265)) (.fork (leaf 57645927) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 812149115899509319876720754696)) (leaf 4456927)) (.fork (leaf 66526426865689) (leaf 53188935))) (.fork (.fork (leaf 99513654485029) (leaf 117110136316053)) (.fork (leaf 35736342732817) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 33538661785629)) (leaf 4522465)) (.fork (leaf 53959077) (leaf 96216999387271))) (.fork (.fork (leaf 453979579121) (leaf 140200551833775)) (.fork (leaf 443509318355) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 673482905652448238364382052364)) (leaf 639)) (.fork (leaf 123709622509781) (leaf 4407751))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 55531042086981)) (leaf 767577834835439091427274276886)) (.fork (leaf 123709085196433) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 66528037642313)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4489725) (leaf 54319569))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456919)) (.fork (leaf 5014110) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4358443)) (leaf 123709622509769)) (.fork (leaf 990414902064898750246514917392) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 16079800114231795843) (leaf 136905641074869)) (.fork (leaf 437603017411) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 89619258433539)) (leaf 4473301)) (.fork (leaf 68727597867061) (leaf 50467438656))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 72022508003331)) (.fork (leaf 58384717) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 85221748859011)) (leaf 58384685)) (.fork (leaf 647) (leaf 47830433718279))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4211007)) (.fork (leaf 4432411) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4374849)) (leaf 4227333)) (.fork (leaf 4374813) (leaf 139104933028021))) (.fork (.fork (leaf 70926889525313) (leaf 66524279119913)) (.fork (leaf 53778831) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 112707257475149)) (leaf 85214231765019)) (.fork (leaf 911196409186092210184164016208) (leaf 4555189))) (.fork (.fork (leaf 94018647187587) (leaf 742796666782183246296282071052)) (.fork (leaf 24740152582149) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 136904835899561)) (leaf 463241732871)) (.fork (leaf 16079734143533146123) (leaf 70926084087873))) (.fork (.fork (leaf 4243837) (leaf 4276553)) (.fork (leaf 123710025179351) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70927023808609)) (leaf 4325661)) (.fork (leaf 113811198697607) (leaf 56627600613383))) (.fork (.fork (leaf 141304358510783) (leaf 141304224751809)) (.fork (leaf 140204713140347) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 99509896421429)) (leaf 4571537)) (.fork (leaf 439213826761) (leaf 66527500509225))) (.fork (.fork (leaf 40132468775) (leaf 475322802985)) (.fork (leaf 141304358985975) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 48934106112023)) (leaf 985462536780692576485103419406)) (.fork (leaf 95115071037453) (leaf 4260217))) (.fork (.fork (leaf 48934106603593) (leaf 48185458718)) (.fork (leaf 80814775779332) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 732911281978543932467369508872)) (leaf 470758843163)) (.fork (leaf 1188499817268455153417153937504) (leaf 432904823479))) (.fork (.fork (leaf 54663675) (leaf 110512261177481)) (.fork (leaf 55253571) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 34636696870927)) (leaf 454248047345)) (.fork (leaf 575) (leaf 4522489))) (.fork (.fork (leaf 110511187370119) (leaf 1124119076506712518494186946630)) (.fork (leaf 4424149) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 62129454243913)) (leaf 54122937)) (.fork (leaf 137997098901619) (leaf 47782756376))) (.fork (.fork (leaf 55614063) (leaf 4473289)) (.fork (leaf 1015176725534081272640691126410) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4366867)) (leaf 99513654485013)) (.fork (leaf 56187573) (leaf 12645390409731))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53002939)) (.fork (leaf 66526426767385) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 103916265447477)) (leaf 141303956300009)) (.fork (leaf 583) (leaf 4571565))) (.fork (.fork (leaf 92918464454791) (leaf 114912858316945)) (.fork (leaf 58006419) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 16084304263614980227)) (leaf 62129454227497)) (.fork (leaf 141304224751841) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 455724622579) (leaf 47832447000599)) (leaf 55433817)) (.fork (leaf 48856629288) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4555261)) (leaf 55056939)) (.fork (leaf 58022805) (leaf 56335047))) (.fork (.fork (leaf 4571561) (leaf 66526963769417)) (.fork (leaf 139100905971885) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 990414902064898750246649167888)) (leaf 4456879)) (.fork (leaf 99515801968661) (leaf 136904298930389))) (.fork (.fork (leaf 62125695672337) (leaf 85221614641283)) (.fork (leaf 123710025162959) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4276569)) (leaf 4440493)) (.fork (leaf 437334549187) (leaf 124808731320451))) (.fork (.fork (leaf 107211712913411) (leaf 141303956185305)) (.fork (leaf 1247920940039705215139034103928) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4571575)) (leaf 4276521)) (.fork (leaf 141304358985951) (leaf 91818415939715))) (.fork (.fork (leaf 4489723) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 4456871)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 29139004465157)) (leaf 112707257376845)) (.fork (leaf 136904298930329) (leaf 4538829))) (.fork (.fork (leaf 66526426882073) (leaf 55777923)) (.fork (leaf 645) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 35736342732825)) (leaf 4399639)) (.fork (leaf 1079557465668652625655670014100) (leaf 55417431))) (.fork (.fork (leaf 70925010280529) (leaf 58384727)) (.fork (leaf 940910596906454227163330347068) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 70926889590881)) (leaf 1129071441495734758279361364040)) (.fork (leaf 70927023611969) (leaf 48933972287513))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 18143888236557)) (.fork (leaf 4309253) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 58219437)) (leaf 136904298930377)) (.fork (leaf 124802288099427) (leaf 35738221977645))) (.fork (.fork (leaf 136903762026649) (leaf 39033669476355)) (.fork (leaf 130) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 57629541)) (leaf 61029942616163)) (.fork (leaf 31339638497305) (leaf 141304358985967))) (.fork (.fork (leaf 4538769) (leaf 62128917192783)) (.fork (leaf 58186665) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 97318390292525)) (leaf 124802288115811)) (.fork (leaf 44) (leaf 4456929))) (.fork (.fork (leaf 62127843418129) (leaf 4489627)) (.fork (leaf 1129071441495703231432567619656) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1188490447982663666200514658400)) (leaf 970605442699177659059233914888)) (.fork (leaf 4538777) (leaf 69825498701903))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 100615582834823)) (.fork (leaf 134705812644067) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 141303956119769)) (leaf 51944013910)) (.fork (leaf 57662313) (leaf 451160662759))) (.fork (.fork (leaf 42334217805837) (leaf 141304358985919)) (.fork (leaf 473846227747) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1158785629363652716749034913876)) (leaf 671)) (.fork (leaf 4358441) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 66527500754985) (leaf 136903761928345)) (.fork (leaf 99509627953173) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1010224360840251973481320742936)) (leaf 53942691)) (.fork (leaf 4407767) (leaf 4334095))) (.fork (.fork (leaf 48453926946) (leaf 5021748)) (.fork (leaf 4309361) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 1030033818471898054197563752480)) (leaf 732911280207620468745741565960)) (.fork (leaf 473577759523) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4571573) (leaf 1188499817268455153417690808416)) (.fork (leaf 136905775440087) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 445120127705)) (leaf 439079592649)) (.fork (leaf 1010214688548219814063071363096) (leaf 55990941))) (.fork (.fork (.fork (leaf 53598585) (leaf 140204577906811)) (leaf 435857973953)) (.fork (leaf 935920755438411884356153589818) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 66524279119897)) (leaf 95115071070253)) (.fork (leaf 127007083520135) (leaf 62127843418185))) (.fork (.fork (leaf 4391269) (leaf 1208304440598833875863278518376)) (.fork (leaf 54303183) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1247920940039705221737177874552)) (leaf 4473241)) (.fork (leaf 137997233119323) (leaf 463107498759))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 68725718491165)) (.fork (leaf 57449295) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1129071441495734758279226654792)) (leaf 57731273269289)) (.fork (leaf 76425118900227) (leaf 128108474425541))) (.fork (.fork (leaf 56548065) (leaf 1158778375661147563935220793428)) (.fork (leaf 95111849811981) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 123708011454617)) (leaf 130304007577645)) (.fork (leaf 55528894341157) (leaf 4243813))) (.fork (.fork (leaf 51809779796) (leaf 4506063)) (.fork (leaf 4506055) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 54843921)) (leaf 1163737994057491022557568221270)) (.fork (leaf 120406926319643) (leaf 51132995575837))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 61028197523471)) (.fork (leaf 4506061) (leaf 4489633))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53332287234073)) (leaf 101717107974313)) (.fork (leaf 57105189) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 139104664330421) (leaf 125907840344261)) (.fork (leaf 767577834835439090877182820374) (leaf 70926084202577)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 871577492225609516479219892256)) (leaf 46440415236)) (.fork (leaf 655) (leaf 460154348287))) (.fork (.fork (leaf 47834058006599) (leaf 56498907)) (.fork (leaf 4260193) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 15971647750865510403)) (leaf 4407743)) (.fork (leaf 4489679) (leaf 57826173))) (.fork (.fork (leaf 4563499) (leaf 119311441764553)) (.fork (leaf 55530505150469) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 18144022454287)) (leaf 599)) (.fork (leaf 69827109511271) (leaf 55810695))) (.fork (.fork (leaf 112706183635021) (leaf 4522493)) (.fork (leaf 54494462076) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 23641312026627)) (leaf 114912858317001)) (.fork (leaf 117111747322053) (leaf 58384657))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 990414902064898750246649135120)) (.fork (leaf 4424161) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 127005338427527)) (leaf 1267728283084220674327277207680)) (.fork (leaf 62127843385361) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4276601) (leaf 66528306044981)) (.fork (leaf 965653078595662189055595044870) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4522395)) (leaf 110512261111943)) (.fork (leaf 1168683104938148213610415063128) (leaf 58384765))) (.fork (.fork (leaf 57285435) (leaf 136904835915977)) (.fork (leaf 52883652708) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 633)) (leaf 140204444672231)) (.fork (leaf 1158785629363652716749034520660) (leaf 54893079))) (.fork (.fork (leaf 140202833862871) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 443777786579)) (leaf 4571547)) (.fork (leaf 443643552467) (leaf 26941055115281))) (.fork (.fork (leaf 4374827) (leaf 4227441)) (.fork (leaf 35737416605737) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 138003542139035)) (leaf 72018749874179)) (.fork (leaf 4522457) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 53330676293661) (leaf 62128917192721)) (.fork (leaf 4587989) (leaf 21442020302851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4e2fa84d6962317d41a44b0f8bea106418b4b0d8c8229ea585c34d14f52c260208a7a960f231453d4b058bbe29ea581c2cb14f52c0653d802904ad25f64be8a7a95ff29ec30b825695fb223c53d4afb8b5629ea57cc29714f52bde3868a7a95eb103453d4af3821629ea578c7c514f52bbe26a8a7a95db06f453d4aeb868a29ea574ca790c4a29ea573ca7905fa29ea572ca7b08f629e2571ca7b02e629e2570ca7b106a29e256fca7b0aa629e256eca7b047a29e256dca7b0d6629e256cca79076e29ea56bca7b015e29e256aca7b113629e2569ca7b0b6a29e2568ca7b054a29e2567ca7b119229e2566ca7b045e095a565ca7b0d4a095a4afc95f14f52b2653d824714f12b1e1df8a7a958b02e453d4ac3914e29ea560c5bf14f52afe1598a7a957b1c6c53d4abb8bea069255cca7914f616541db847b04fa1aa42fe4ab7950a043a55ac7071312098a559c00f15630c442274a6d94da29a4470802f09860a1c148822502b218145394a7d8dd629ec4be897914f92ab6549876514ed2abe3dd85bd09022aac26d83b3155e29a44708a6d146208940ac8a9d0c0a0b0453983bd05220c042618237022204fc5564aaf850e0cdc4c38290955b160c5504aab946214545514aa984561a8c5108a250f452a9e519867901c62a82552c51514662a8e3718aa193060cfa54fc91d1246249c4948652953b29a447089af135608940ac860514e12a6e44984d911852a660fe8a94952f20cc2a8824a952b219454a891712321f64210807307c12a56533879701be1b6c03987d9123e1082546ca8d129216b43b2855a952716b4546c1c115231ce40fe8865151e2a4448c891f15192a4654882690ce61ce416381fd115201cc4e684209523037c1f0879714ce245c3ec89c5138e1084454857b058e19ca547c91b12422a3646a8a670fb22a2e36d879695130a1c19b83b2950f2474491865302ed2a161d582f301de1a2c46c84f50182212406c878a950725242ad4a81923a248c46a8a670fb2014c3cb86db14ff0dc42104a7d83fe015253cc86314f129ee2bb8a798d120e2a53bc9490ab529d61cf89a70d3929ce4d489ad14e30e7c529869c94df261c1484a6d910629ae40b8a6991c20b8a533c5f509dd29963aa848c94c714dc2464a61844e123252fc697091929761cd848c94b717342464a5983ce123252bc48d04b2061252ac48d0f0a0612529c48d06360612528c4e90ad1293e0e68568949b19342b44a4b8f7a1b12524c1b90d89291e01c86c4948b17543624a438e661b12520c4390d8928fe36786c4947b0f5c3624a3b81aa1b1251cc6330d8928de362855d079928d63628249079928ce36280bf079928c636288ad079928be362871f079928b6246819d019528ae2468327019528a624680130195289e24688ff0195289636286c7062d288e36283d1062d288636280d3062d287e3628787062d287643c85689437104c2b44a198f9a15a250bc4dd0ad12856322856894270d442b44a11808a15a2507c3390ad128362b4803304ad282e2b4842f04ad28262b487e504ad281e2b481e504ad28162b4866104ad280e2b4885704ad280618b80910d8927fe18b88810d8927f618b85990d8927ee18b82850d8927e61dd80ca93ef032c451878293eb032c157878293e7032c368831693e3032c1ec831693df032c06b831693db032c3c7831693d70bc42b449e9862e11d406549e7862e05ac06549e5862e20ac06549e3862e151c06549e18f2a0c5a4efc4a3062d2776480831693b7189c18b49d98ed60c5a4ebc317023200024eac3170fa600024e9c31709c600024e8c317038e00024e7c3170c9200024e6c31706aa00024e5c317009200024e4c317119600024e3c3170bca00024e2c317059e00024e1c4010309270607e8184937f13340c249bd917206124ddc5d1030926e612e8184936f0614487848c936b061431c848c93670c3c0c249b1830a213424649af830a093c24649ad830a0f1424649ab830a22cc24649a9830a0aec24649a7830a1c9424649a58702095a4d1c08104ad26862c68256933f09e412b499d8dda095a4cdc067079926662b883cc932f09841e649958d920f324c9c3d3079926463c483cc931f125c1e6498d879a1f5c362498b879a13b43624989879a1d043624987879a115c3624985879a085c3624983879a0e243624981830a044c3c1497f830a070c3c1497d91e6095a4bdc14704ad25e6401825692ef147412b49758412095a4b9c67f04ad25c61bf825692df095c031856892db095c42c856892d715ac12b496984ae096c2b4496784ae0f3c2b4496584ae123c2b4496384ae06242b4496184ae030c2b4495f875a095a4aec83b0f05256e059878292b3227c3c14957919a1e0a4aac5e70f05254e168878292a31e0c34080ca929f1e0c47480ca929b1e0c17480ca92971e0c3ac80ca92931e0c23580ca928f04dc12b49458fe2095a4a1c1f504ad25063348256927f0dac12b493d8002217c3c1493b800209943c14939888a000249bc141000124d63ff80009267145c000493184060002497c67b000124b600087b3062d24ae00084c5062d24a60008031062d249e00085cb062d24960008729062d248e000842d062d248600087e3062d247e00084ff062d247600081e3062d246e0008365062d24660008061062d245e0008855062d) (q (ReplayFast.packedGroup 6 0x321e00e856f119d31965af8a1d08920f746324bef82c22fba611c7bb09b6308c1d94c178782305c1834c858656027a611ca571845320e58b87d10b21308e61189a713521a741488b8517f30cdc112828698871c6462188409847308c5fc4c818fa2301a63fcb0b122131f61fd83970a6a1d4453a4c7b8d0e03b263cc289000e26ca63bc79d090131d650f8a210c9531ce62a83b309b61eea539c22514d22e145394c5d8ade3172550ca3317d62a82638cb6f122131be23e818c98db10ec3654c6b9556120262dc5d318b531a65bf869098cf149c37781ec983f307c3dd4c6588b22edc2ac4c638f161b4c2434c6181320e7c534859a94df0d3c44b88f914dd317e02b833511ad31765a1860d17b9316e29c8bd097df0a3c0254c4189960c440534c43954e1eec62189a71352315462083b30582136c5f74c59954a1202621c71910822a9c232898718862e2c1608bef954a2fba620ca570d3a0a443dd87510c860e5c6204c5787f61a743a8839698ab11941128287066e0a42623c3e5188e1452629cb8b0a2a0f9418085bd077a1204160879d188619e25f3c49d17cd2f960be8be494db29b400a4aad843a2ab260acc1504892fae5f5858294ef16ec18881d894e311945384c3b98761ec2600c89711f20a425dfc1bb0a0e0f6c18686bf0e420d8422e8bbf180209fc33384d909a2098c5d98b9514ed31461318c4f89a2199a5ddcb3f14a22d243da8bbb0516313618884ca989710440014c4996f2184c4de81ae988f0a443dd8337183d2fde5fb8c06988b2e0c26f4c4394aa0e7c14887bb0a6a190c620c3fb11f2225a61fc75f074530f622886ee98771a743a88694987302d461bc11f06312fde5b68bf6977f2efc5564c35862216ea611c9ad14aa295c1cf869d18461eea619c465072e14d43a88a7298630fec538c3970a6a1d445384c2f8482167a5eecb1b17b930b6188887097172e2c1484c2b97160a42614c27f0c312fe65fc8290984f11441f64bc18dfa195a605c60f18152f1e5568bc715222f0435d4c2584822282611cb8509b614d41d983fb0c3d30863218678983f0ecc26d4bbd977a212260ecb3f0f692f065478bc1060d2a3e58c8a8e98370cac13b4c1984fe048402d852c982f048402d880e94f72d6c53d4a79914a234253dc36f0cde29ec08a8a78982b2414536c26f17d704fc5f58a6d046d301e04e875f180e1ea2609c60f0d3d2ffe5ff852c9823183c1ac8c0f8a4e0fb2606caa30ee600da605c22900d1302619b8a6b0131301e293880907da04bc3078b270452097c0344c0588fa17b2593c8b7164e173a601c6bf0e413006449847707e6203c5ffc05b0f160484369848707812ff61e0812100b52fee195814297f329541cf8a898f7629a454484da977f2efc10e4bf793e62894515818a97eb038c4204bf390922fc634580c109ea23625f7c48111492fb6371848097d704443dd4be986560c125eec06b119e2f743324be78ac22f9645781db0bf20e3c5564be391aa1f625f0c12f00d220241d187a90ebd2f7e23e81869327236c4c984f697bb1bf41564bdb963206025ecc9ed13e227cc594872d0cd6047c07d4bd7842a2f563c581910da61dea5e9c9b506cd2f463cc896504d52f3e58d8a3314620c1431682a9113a1c542638b0f13c6279c5074bcd8916276c1294959829e25641094bcb951a0fcc34588d909ea030442480d90f152f265ca88a8978f224c23b83f3178b1a2c3c588d901b213d442480c0978727142104bc1843a2efe46c84f5018221245dec0d90f152e765ce891497772dbc12f87d1162e04aa5dcc319176205ea5dbc31d023e1f6a547cb390efd29fe4928a7f151d2ed6299877e9767272c4e88a94976320e40cb4baf93d629441ee82b90e1d2eb6188891497571bf444a4ba986560e425d3c83906392e9623e849a97470ab45d0c6fd03692e7e2dd8b9d8622003a5cdc91517330c444844a7793aa27444548925151e10841b88a770ff218645cb85dc953725244a5855b1152186454d4b97912613625cac8c303f92ab625d8aac972727244e78a94954714545514b91873e0a445348b8f850e0cda5c6cb850d392e2e1128287066e0ecc26d87ba97130fec29a839e970f06ec04e875f0f521a1c46888a50902145455583e506020ef41ac852707da183c34f81071312098a5c2c8e10c0929a6534815894d729ac0494a938eca2a4a548c7cb15212e0e045887c9703165413e4b7f8de20fc25bec4b703612dee199802696f323c430a4b7785de1d8a5bac47102d12dce414854496e308ac3514b6f874e028a5b6c88d0b512dae14a870a96d3102c0844b67868600f25b2c8bf0bb12d8e161873496c310f409c4b5f8fe614225aec1f90cd92d6e1b6806e96b303743c84b57893e066a5aac32500212d4e47e862296a30bec3b44b4f906615425a6c23b0d612d2e23c8a78969305bc53c4b47905a29e25a2c54b14f12d0e1198a7896831aac53c4b3f94f20e1c2b44a1d943a29e259ec4b514f12cee0d68a7896730cc453c4b37804629e259ac8ed14f12cce3088a7896630bb453c4b2f8ec229e2596c46f14f12cae0b28a789653099c53c4b2794f21b5453d4b2594f2066453d4b2394f20c8c53d4b2194f223ec53d4b1f94f2188453d4b1d94f20be453d4b1b94f21a4c2b44b1994f20e542b44b178ae629e258ac5f50f91) (ReplayFast.packedGroup 6 0x314e4c38c52998b33141ad4cd9943a2cd46154cd792be2be446d4c2f825e20243d44c93936a288c50f8baf192630bc1d74aa5882214ba60ccb5f00aa08642784b85962e2e1254dcb5b0e112e565ad840895032fcc333878b037613442838a81172a1b4c0fe848715360f0460c8176976b2c645ac81fb17692e665cc877c95432a8418085bd077a12041608c2315492f0e4848be386221a8248fcb6901e1245e2bd826907c2245c48f891917c5245e5e1891699231afc390836119212a1e010827b14d30534623c1cf182b305405b8301188e0a1c53483e5150e14525f3cbe70f15332e18083bc97e71e2c5f98a9894cf17bc0438ab5896632be23685a7189f313c1b48cae955704d4491c92315562e2c55a4a8797160b02491cc231555313e01d86670682313a5e5cbcb0cce13444ea892304c52f2e5e589d302ed313e6278bcb150d313e658826298ab187c62a83fa972b2ecc131891d11aa2e5454a492d925a313c533492d93a22e541314a679796273c0bb4a8b9516299a493c929021e0eac179827f150d24a64948923923a248c493835a972b24744918052998f331c5ca892d12322a12663c925198a22a2542c8d515292a0654f89d704c532c64eb8cb0998b331454080cb100e0c5a540ca810f061d740654a818002207c18b4cc5998a2a04000853d062d2a063c182eb01953316065814b062d24a64938929198a2a02543c92712522a1a538cb8104a129fe5d981fd13aa27442ee88c30ff229fc4544a8d951a275c1f98176954f2c1c139846098872dec43a4c2b96be15625c2cb6f144a287c08b8b450e59333637985331955311e4c38c4699572d6458c8b4f19561de2661c57506192e2e4d889af13562e2a549cb5b0fe92a0e4f289e70a312f1e5a9820e970f262c5658adb170d26465c08461132217f25dfc9cb11aa247413184d10cce2d4c4e48177177e2f1c3fb8306953303bc4fb8a99139205dc1f98a9315052a6654d8a989547275c54f82631546041c4d589af0d3e330c5528ccd0d3a2e144c38c2a9987330c3074be581b22f92535cb8115ca2b6446e4ca5917632924bfc685164621da555c989155526064c0897f134212142214a6f9186143a65bc7df196e199437e856f055a27725c3c77715b2063c55d846704e132fe442866312d5255621383990e3a255402a4cd180ee330627c842698e72d6c2854cc5998a1fe266aca13142228544b68a57136e1eec66a8a1118e6330418389cf13a631cc509812519a21b2c52b894f05821eec54f8a0113fa25b43c58cbf01b202745f2875f0f521a1c4688b8709b629bc1d9899314d62b9c57d8aed013206442f980f308120e9444e824313f133564c3894f19aa0a441608c4311a21a1c3d4875f013a2a7c6578cbf06d21b2c5538643112e23e41fd81ab14e13346508896d19820c1c579899298e7295c63989d7153e098c33384d1013a1d7c3d4868711a2284c66887ef0d9622942408ccd035628544e989cf13922a545428cc719961702639c94f058133366668aa4950b043c1d582f301de33442838a1314221e2c54286d30fde121c36583c10242016c407830715e625b40928992999b261c6464cd593ae2a7c13189c9139e2a544e9894f188633546668aa5130e31ca666c48118863334468871d0d0e0e643d484270ebe02744eb8a9f04c613443338cbf19821b2c1838af31325335646885c10d0e331c3d4810f0ebe027426886671509334e38c88d09997284c508896d116a1e040ab8ccd0902261c5528c8d133e332a668c9d7153e098c5518107135626c434f8c8d0c1e2a946614ccd94ae275c54f8263129e0b0445288d10d0e1ea43af809d09a232fc33386cb198233341834ccf8d0e1ea2539c95f03b929ae535859b066e29cc1484ccd95fe2bcc1b98054999703844c784a4981330241484cc988062b642d14ca996b232a2663c03f088204f453f8cc5869622a2555c51507ca0c0405b81cf029a09ec01085430f7e1c1c34f82630c1e2aac661c3ed0902149c2de8358970f22945c384810fde2a945e58176922f037c1f087970fb2245c5334b8b971630ce6468b8c9547275c5198a9f1542098c18081070d3e183c1f6852706b216f41de84810582308c5514c5598663152660caad11b213d4060884901b21e2a65fc1bb0fde2f2c0bb89d7195e098c65ec4d103e532ee4c58b591596236c09188850f3e18bc55d8ae50eed2ff65fe852c93bb2d9446789dd09cd264e5ac895f132532e65ac895f036e2bec0ee4cb7963615bc0354cb5933e0cb40704b8f943a2d7c3ba4a9d93622a745c78290996706ec2834cb1979605da553c9d7153e2a9c131884106820ac42d385ef08da021c2594a9b93ea2a6a53ac05d15b61d22534ca5714aa08945348b8514e92fce06c8bf2995f2f9c3c54cad88220c82655cb9d0efd32a639b8a8e994f0f1c592884e994b1a3c1f14ca396321dfc5ce8a9697d32fa41c84b9f992a2e7c54b4bb1863a2ec454b4ca196a603fa64fcb6f144a287c59388d717832f040da4c9d8fde1b2a64dc2250b3532660b0874f10a1325e50e855902361dd264aca1f1442072a649cb3f07ba29443da4c9182a621fa647cb5f143a1dd419a848298230c443be4ab5858230540e7814d04f600842a187bf156a1a7c5578c10991b294c544c39f15120a42645c3f31526156a644cab11211))) (q (ReplayFast.packedGroup 6 0x5fc4584e5792c221ec42588b09cab12544188d109ca725842d083c3116133b656685030c5e33b2728c9610a061b044584e4f936a1bf41fe8c1c9c9b1bf43568d109c972b340c18cec9c93258412688b09c8f26d407c8c1c9c8b26d41458c1c9c8726d404a8c1c9c8326d42cf8c1c954f2bf455349818d1e25144c04bb994322d6459d89eb16322d3c2ed84290f4e2ee41294c9996322d6421f8c98977726d42bc8bba9c7f27bc5a882929c7b27bc5a881049c7727bc5a885a49c732d8c510815e9c6f2d8c51086989c6b257c5ac83629c67257c5ac86589c63257c5ac88da96ef2ddc51480a49c5f2d740464e2d96ba0e32715caff16be1952714caff16be0152713caff16be0d72712c95f16b2236a711c95f16b213da710caff16be075a70fcb7f102538764fe8b570cb92db65b68a2b0921386e5108b630a7538665af8a1d0905385e5af8a1d108538565ae81d29c272df41944e11969a279422d4e0f96322d643bf4bdb96b22f6a706cb1916b221425e6cb5916322f32705cb591632094a704cb591632122a5b3ca2316ce28b435b4e0780a610843ec85dd1975338e4c5811f0fda338a702c98b082214146714e0393160c440f88ce29c03262c37e866519c537fe4c5813319c52aae3c58191155615d431b4be58f162f940c84cc38f162aac6614c03860e300c1b0845c955b0c1c55680c109e930a60bb8c290ab5322e6458176992332440bb4dfd82ee09fc1794dfb82ee0fcc23b4bf997f20a425f3c29105ee0a82665c33f006e1b8c3b94beb867e0b045f58cca995f0cfc01b8beb0c512fb65f6833e97eb2fd419f4a6d858200dc53683bc988f0b041f28cca94f329e41604a6794ce0ac41604c3d825e07b46238c3c956b2ad4108812e984f04bc6238c2694d329a42c981ec98f707b463d8cae950f098c0348a87104a041a65ec2630d9632f45f34c1384c6304c0834df98ab603bc30c4df78056156a61dcc3b073d326e64d8098982b305427584369beb193c21b4c3f80d230fc6274c2198421eea6f9c7bb008601ea6f8c03707ca18a2491c0370f3a1dca636c92318d925ae33b850112d52aee33b83e7157537be33b83769bdb19dc3914deb89f2039455d4de989f2077a6f3c4f9118d379627c85ea94b3047c3958a589473047c24c8a389bc7047c2d94de1823e244a6efc411032a28e2507c41101ee283a587c4110d6a2c3a6eec4110a45376e208876c9bb310441974dd788220b326eac4110751374e20883ae96530c440368b289ba30c440588b0e9b9f0c441064dcd817a04a44b54cdb817a0aac66d4dcb817a09c455d4dc9817a22aa6e3c0bd0b89371605e81d09b8721ec3f4896a97a721ec21a8bd29b8321ec1004dbf90f6170a6dec87b056d36ee24a81f7165136e624a86fb141d27e624a847f13f136de24a81629b6b12544134db386561ae44fc492b86561b644954db1865606826d7c32b019d36b6195860a9b570cac20f4da986560e826d3c5a10a55369628181eb17a5368e28187d519b53686281879f1575367e35d822d0535367635d83ab081d2a4635d8893152129be45485c1069604f248bc8a90b8229bc48b4d9b8dfa1f9c52c4d998dfa003451c4d978dfa21845944d958dfa131c5074d938dfa090c4fc4d918dfa16e45874d8f8e5e2f4a6c6c63f17a526ce06889b29b17124c4d94d8983d225aa6c3c42b12d5361620d8cda9b071c5c66d4d8189ca336a6bfc4fd19b535f63728aba9af712ac55d4d7980be2aea6bbc12714b135d615e8a589ae710c452c4d718f1a28e26b7c17513f135b62ab89f89ad720fc4fc4d6980e224aa6b3c555161d35960d188409ac71d7c04e4b5381de0bca5b7c3ab021d2ab646c8aac951711045454cbb8ff22a2e1b88a8a973f2d945cf4b87970e32ea632cb7918c9335e5ac8cd6993f2de464f4c8796ca321a5eccb6f17b131765b2898b149e3172553cb81154d25665a7895898bf2de462f4c8396a6320a63fcb6f18fd35865b884c89abf2de402b4d5d96f20b6a5b4cb690501356e5b483f49ab32da437b4d5796a622226aacb73047d354e5aa861c9aa32d3c4234d4f969e157a6a6cb4f0ef1352e5bd858e9a932dcc4004d4796e605126a2cb550059350e5b8801896b72d6c3e14d4196b6134a69fcb530dfd34f65c084609a772dbc2194d3997021b0a69bcb6f0e5934d65b782be9a672de42fb4d3196f21d12697cb53070934b65a980849a572de422c4d2996f2235a693cb710f4534965b884ae9a472dc40744d2196e206a268fcb6506ad34765b288ce9a372d940e54d1996ca012a68bcb530b2134565b284e6925724ac1ef4d1397022372688ca010155343e5c085649a1b2e040634d0b96aa23da684cb5505e9341e5bc88ee9a0b2d4c07f4d0396a60a32680cb8105b933fe5b2808299fb2d941c14cfb96ca21ca67ccb830f9d33de5bc861299eb2de40124cf3969e084a678cb650a4133be5b2868299db262c3bb4ceb969e202a674cb4f08a5339e5a7852899cb2d3c0a74ce3963601aa670cb650c95337e5a7817a98332bfc60c4c2b943a30aa66ec9731325336e4be81c894e72d645394c7596ca31d264acb651929325e5af8c9698b70b4c62d4a8f96b22a3a53ecb5f14f92c9e5b78b26994f2e04653497f96a625fa55dcacb15752f4e5808bd294eb2e0453a4cc996a63322654ca191951) (q (ReplayFast.packedGroup 6 0x3ca46014f359e3a30ba799c08f19bd31066208b269e63358c6678b6b105e0cd44a78a79144e28a46af84f31d9e088461f4f2f955e0d646078b6b16e627544e8882f1ad63b3c1108c0a9e5b1d5c795c1ab1dc93ca65798e249e4f3b1c4d8898718023b5c4bb8f190cbe3c445fe8efe97172e2c6118a789e4b275c6618c909e47358c53c8cce9e073bfc4eb8cc319223b1c4d88f03130e30045fe8f110cbe25246fb8b6f1dae25ec78c4ce988d20cb43d28e6699cf339c4b18ce89a47348c71e4f119d8e26c462a8e5d183e318c63585070376358c6678a791e43295452b8c7c9e3325046794f03930e275c7818c1f198632446118aaf06b22e2c53f8f1917223bfc5fe8c630a0e06ec6b18ccf14f23c847818b8b18463c6477f8bfd18c6141c0dd8d63199e29e44eb8cc3192229fc78d8f111e062e2c6118c1f1e322e445fc8c8d171a3bfc5fe8c630a0e06ec6b18ccf14f23b6c557835918aa214c45a8f1d185e033467a89c312f2389a790ca65046a05c477a8ed101ce3c746174f1f93420f8a78ecb7313aa28944e88a1f0af22c9c4fc83fe9e37307c5fc8c8d171a315445a8af512f23062774c9d513a2288c50f8baf1ba635aa78ccf03183e2fe46118b8b134e2e3478b8f1317fa3bfa789c9d719863244557835916e629fc4ea89d118c62994283823502e206ec6b78ef51ac637846678a791da2039c472807d185e37d46048b450f5a2cdc2c48a709e2f25e460f8c55116a3c5c5ba8f131c522b6c4d28d8c9e2f307c6118b8b1e2e0c2c78c8c55116a358c6678a791da212c47148adb15b23ba278cc1bb0a0e318c5fe8efe9e2f307c5fc89a7171a275c6618c9118aa22d46118aaf06b22dcc53f89d5144a274450f8f171e32315445a84b11c522b647774f199da2153477f8db31dea2ff419d835f15ea318c5938e290a0e2e0c0dd8d5f1ac606fc6678c2f0ea637d278bcc23171629e46678d630376141c6318bfd1dfd3c562a78f0a9e27307c7528bf89e233b44784c54d1de93c0e76389b114fe275c635898718023c0c665854d02e2253c77f8bfd198629946488ef518c62bd428381bb1ac6333c53c8a5514ae31f445a89791e113c3e1da8b0b1b193c3657a897918313c2676389b11e123002785cabd128e35fa784ce2918322e340d58b889e0f26946c64eeb916a3b9c7758e271c56258c554cad91afd3c16714897118c6305a781cf030376358c6678c6b1d8e26c44c38c01129e29e452a8a571e0a31f26dbc9d7199e31ac2de8359129e29e46618c9114aa28a476389b1130e30045b98a7f144a287c4e58ef501ce239403e8c2f1bea318459383ff067636dc60d8d2315520a0c71d4f0593ae3c0c0dd8d63199e31ac4a78a791986324477e8ec71362261c6008a7f1dda31b411a8ef5157a3bba776c8b514ae29547738eec9e07141c77e4f019dee2e4277fca7f172e275c77d4efd94fe2e5c4eb8c6317fa3bee4a48c289df3318464d8ef7934e2e3277acd9d1de725246fb4ef192ea1292777c947113235fa776ceeb1c4e38ac4b18ad9113235fa775cee710a622d44a388991afe33d45728ad9138638a45c689651d622e22774c0ad1afe25a46c64ee789620b9c772cb8d17113b8e4d084a49dc3306c19d4ba39746346a76fcc391c153b7623284b105ce30c276dcc6b183e12c4173898718662fe276ccbfd1bf93b5e4ea8bb313962a2e537891b124224945454ed580163a0a769cabf1d892e665098b370f5a16245388b991d593b465188e789d9f30946ea8a21143e272c64a8d1505322c52659cbfd1ac632cc6314ecd956a3b2e4a78a78999714547638a3119953b264ba839d09493b1e4a78a669d8b12146bc49b1946226c2761c98317d93b061118e089d7f293c0328e049a4728945108d229d7b2be471a4ebb89421d1c6af4eb9958234fa75bc987191a145275acb8b0a293ace4ba897914ca305a758c5b109623632757cb3b1c113ab622a8e189d5720547044a6598da318a52fca5f14ca3572688cacf062208e46884ea98b7a260c5f58bed18461452753c29f17193a963ab81ab18653a8e0fd87f71b3a245a61fcc3f199e16f453c83591502303c6054be1952e2e747054c4f989e002c2428be09d4330046104e9f95ea341274ece5300f232fa74dc9a11b0d3a665088e9796762f3274ac94919153a4e7458a909d23285459d8bb49d1f2dbc4a48df69d1b246c49088d51c0d3a2e4a48c2894cf334c5338ccf1d13358c5404e878f72392a742cbbd15592c365868e4a9d0725145638d78954316f45508b8b18b13a060478d509cff28044fe80f3172939f61968d8c98fb119463e4e7b946639e64c18cae9cef2d4c73acbbd17e1398e4e48cc71cc6246c4908e069ce728cc28a8ccb9306332a738ca33136330844c18bf49a4f1c046934e5d9cba26c46004e6f94fe398c6cc4e6d939a2e42735c9ed13de2f1a734c9af1356399e64d8c61139b294c5c64e6393a6398a48bc917139a17042ee813c939b271c4e68a949ccb2a8c2838c629cc72f245c94e619666383a72fcb331422088c10a8e0f17362e3a72ec9af135611946184bdd93162d945ee4ca394322d646514cb7949e262c65b4cbb80a610843ec88a9069632ea545c05308421f642e0803f151532964d08ca497df10fc5b28bee9cb7258433b8563116130764da811f110e307272cc961017a) (ReplayFast.packedGroup 6 0x2eee6358c1f130e315479f8f031722358c6118aaf06b2303c4298bf914fe275c6fe8eef11322b1455e8f47185e36742c38bbb181538ae42988991c5633d26adcd5b17d230aa76ccd6318aa28945b985870f4230bc6038b750af22e444cf8ed89867239c40d8c329b3f2aa46cf4f47989233dc5c688e719193d165a08e4e95532e146174edb9e7e31ac60f8c55116a3b6c7134f399bee2dba781c5b1134a239c76c4f3f98d6307c62a88b5130e2fe47688f3f1e523cf46048f0314ca2ff477f4f3d9e7a2fe276ccb031b193cfe7688c6b18462abc1ac8c1f18aa3cfc5628ed91e7231ac60f8c55130e191c6048f4317222d246494f39985e358c0dd850718c62ff477f4ed998d6307c62a865f1db231ac60f8c55158a251c79f8ed118462abc1ac89871e7230bc3238c09156a3d0c5c88a5115513d0e4d0854f1e3b2c0c78e4f3f9e7e358c0dd850718c62ff477f4f41974a109276ccd630376141c76c8f199dae25ec0ab8f189e7f31ac60f8c55158a251c7688c23155e0d644ea8a2513a2287c79c8c2f164e27e41ff4f3d84ea081c7804aa99692390a5e0cbc1164d2b164a38ac49e4f1a3c7934d15960e26841da8f1d8c12363263fc84518fd3c6e4228cfa9e1b025c2524f3b8e260b145cf4f299e522fe255acc6b184627544e889f89767284c6154f2986fa11247804f31928608846794f2798d6307c62a878101c2263c2524f0392f23c0a79acb3318553c4e0dd8c9c9d133a2477f8bfd1d8e26c44c38c011e5e3c4c79a8efd02e2332c7888f27157a3bba4b2cc630a0e06ec6b18ccf14f2295452b8ee49d3f2dac2fd8d070dae319a784cc630a0e06ec6b18ccf14f2295452b8eca9e6b3b1c4d88eff17fa261c6008f1103c23cd47848abd1d3d3c267448eff17fa3cbc7898f0912ca332a4e1c0ad133e36324b2ceff17fa3b1c4d8898718023c4445a8eef15b229f2774c42919bd3c56234832d18653a266358c1f18aa261c6118f131d122af478a8eef17223ba47684e899dfe2ff46358c1f18aa22d47898f091e4e3b445328eef15b229f263dcc7b18ce3a22715c8b51dde2b9456c8e291c5625944e18eb19d6230ca793cf2514fe08d477a4ecb88d20cb47724c7b9d9631ea767cc8f1a152b1656286af1afd3c4e4a48f131e4a3b1c4d88a7f172e275c6fb8c2916de2ff476b898718023cbc7888ecf1292275c53f8b9718522ff476389b1130e300478881e11e4a37dc5b78ed71e263cd47938f3104422ff44c38f2f1022332c76389b118023c442928f290376141c6314f319dea2af474f4ecf9dfa3b3c4088ccb105e3bd40cf8f0a9d9f25244eb8a7f172e30a45fe8ec71362261c6008f110cbe25ec78c4f29929e16f41ac8d63199e29e45138a291e5131c620a8c709dfb31b477e4f2f97163cbc6314f139e263b3c0ab8ed69d9f25247928df716dd36de55e8eee9e273c4c4a48f251dae37dc5b74f1398d6307c62a865f12f63c6276fce1917363b0263acedf18e92f0e7058c3919c135065e18d4099672afc78bc9451d893c0e57b8c191c522e3400d8c8c9e6b261c79a8f031e2e32ca79acec71362300477f8bfd1e223cd47898f031e2e253c7928a7f1ac6333c77e8a79171631b45138ccb046a36dc78a8ef49e6b06ec2838c629e273c0c78b894f1e4a29fc63589871846307c5578bf906b232cc7688eff17fa318c7898a650a0e2e3411a81bb134e3bd46b18b9101ce3cd2659c17114ca2ff477f4f03930e3c0c6598ecf1e622ff44a4894b1e4a27545d98df716de29bc55a81bb0a0e318a798cf0313ae37f45b78f309e5f333c7978506956b358c6678b8b1022332a798c94b176627540ab8a6e9d9f32cc76389b118023c5c4a4894b129e3c0c5b58b731e4a32c453f89d5144a287c5d98eff1bee2ff45b78f1114de25047678f3118da3bf2767c1bb1502327453c882f1dea2af46bf8b75044230fc76787b7164e1abc55a4f2f9ac606ea659c94912963c0c6598c6b18463c5c4a48f031e4a3bfc5fe8c6314ca141c0dd8df71e5e3cea659ced11e4a27545d98df716de20445374f3b96de3b5a78bc9871e2e06ec2838eff18c62ff278bc94f1e2e3c0c79d8cb31996059c76389b11802358c6678a7914aa295c63e88b51dde2b644bc8e2899673c5c5c58ccf19663bfa79dcf171e763b1c4d88c01129e3c2477f8bfd1e22318c45a85070376358c6678a7914aa295c7868b8d1e2a2e2278bcf3b18d6308c60f8f1718aa3c6c5c88eff17fa318c28381bb1e123b447778d63155e0d645628f1d185d3c267928f0914fd3cee79d8d151e062aa40dd85071dfe318c5fe4ed993ae2dbc6318ed8955316f41ac8ec7136230044a4894b129e2dcc79289d51766358c6678a79144e28a452a8a571bee31f45b78a6f04423ca4665816701422aa2794c94116d628940cf8aa91afe2e0c5628d5f1782301a68acf3b1716333c6b181bb0a0e318c5fe8efe9e6f302c0dd4aa9916a25dc4a08aa91c513cee79d8c6b12923c9479b8c23155e0d646078c1f18aa0494661894912963c0c5b58b731e4a28844ea89d1143e2ecc77f8df71ad62dbc6128a6f12ee0b7c6058d1b1a2a23045bd8f289e6f37dc79b4f3b8376141c6318bfd1dfd3ce65ba84a11afe2b146174f37983e315445a8bf9129629fc4ea8bb316de36745378abd15ea25dc4a08d7f1c5230644dc8c329e53)))) (q (q (ReplayFast.packedGroup 6 0x3bf459a8a231e7e1f7c5fe8ec71362261c6008f110f0225ec5098965170603844c784a492cb2cd478c8b5513aa2744615862d18de109474f8d929ab7356c4a18f190dba332c60f8c550cbe25ec0ab89589ab730a45fe8f2f0cea332a741c00b1d05288e5fe8ec71362261c6008f110f02197c0ab897b1342250c78c8b551442288c45d8ce51d8a0f8c2528b4d03aa2df45c187c118f6284c3a38d5a944b3c646358987183e2fe462a8781144a25945128c6b183e308c4c38f1916aa3c9453f8b9713ae27544e88f4d144a31ac0ab897b1286307c62a865f12b13d366fb8c291b3a2ff46b78373174e29947948a1319b1259676882d9134225ec78a80e1131e1292512cf251dae2dbc4a48df69e172bec6044c95908a12b467d4e898e06268e4d18e4a9e33261c78c4bbb884a357255ac7371c15385e6378e42961b268c5864f199e32385c77f8bfd1e5e2ad42988cca990730146414ab59d8e26c46008eff17fa3c440928f191986385c5b58ab51776286c7448f2514fe1a3c3d58f3f18f6325477a8f0b1e32385c3d58c7b0d1e3cfc5b58ab51776286c74485db144a00246568964944b3c6470b8eff17fa3b1c4d8868f1e7e2ad45dd8a1b16662dac2ed8c750f4e3a243d58c7b192a30047888c2b171e325c5c184491df228940478f4c9e173c2c6014f4d995a353a785caf912ea264a64ac2c50e2632541dc8ba512cb023c6a74bb1943633641628bb09c2f3b1c4d88c011c2e3c445fe8efe992716c458188e71b49385e5dd8f191d8e26c46008e1714fe3c944a78eff17fa27ac6618f091342324c3c08853156a286c74488991dde25947858cf7159231ec77a8b73011e2cd47a68d1715663542649cf191dfe2ff44a78e1717763b1c4d88c010bf631ec4b2cf091342214c44c8eef19ea2b9436b8e7d12c92ebe57c8975073a389276dcb2b1db5385e78c8eff17fa3cbc6658cc30f022ad45dd8a1b1d8e26c46008e891e4a29fc5118a1f13d60ae44d08e17001218b46378cad1ba6109454b8baf19262e0c2f0837d1e9a3be477a8e3b1e7e176c7784c9385723a244ea89d11d3e364a70bceff1d8e26c45dd82b913d6253c6618a7f1e4a1e040928ab5143630047448e17170617841be84491df2324c5fe8f1919860c543c08ab514363a2459a8b8f042a318c555850715e206ec6b18ccf14f2289c5148f4d152e24340078ba5174230d42128f4b1a36317c5838f3f16e6222c69e4c939dea2bf46498ab514363a246568c4b1bba354454b8d43156a286c7448a3514622ccc2ed8b8f1886238c7044d439e9e300a649ca25171e2ccc7784e1797fa3c646618ab51776286c76389b118023a2470b8c2b08aa2c945998b371926300c77c8975012e129429c860912c938ee57e831503c2222c1bd8d3d15ca34125bbcd2b16ee3572778cef11805289630084f300fe150453f8f251dea2bf477f8bfd062a078455a8f190b7a28844ea8a35144a27444e582151ad62aac71d8e1f144e28a45408d4318be358c5b98ccf1bea241c55c8d029e9f25d404b8e249e9b0b1439b8f3f1d92300a7a5c5bd06b2289450f8ccf185e29e40e28a27164d3bc604b8ef09e932bec34d8e24955301f46824eb1958612146cfcabb1b092fa6234832d18f131ee2de835918f52eee5dd8ef302ae3b5a60ec37d089231f25ddcec7136230045dd8f1117fa3bfa789c60917212eee32f8ef31dae25ec4a18cf29de73c947798b6e993f327c6174e2b95ae2b546c34cb196163692655c73719553a7e5138a291ab92ad64c38ab49caf395c6e14f4799b6022276cc3ef19ed30ce4d28d8e956b3b1c4d88c01156a3c445fe8efe9b7f36fc6c14ab5956a3b1c4d88c011e323bf445a89791dfe067c3cd8bfd129e35fc6198ad91c512ad676389b118022ad476389b118023b643c08f191dfa25e44d0894f186603844c784a49db32ff477f4ab59e222ff477f4c3383561d5c4b24d1b9442287c68d4b9d973a383a5bbc3eb16ed30c623281ab0eae30c264fc353193d270e23289791c5230640d58c30991b288450f87df1a371c4c68d4f3f929e30fa76dc215171d3c666358c1f130e3c6476d8f0118123cfc62a878117f214c47818c8d18b62e32780cbf90b12146c7804edb9e7e14c476d8a6517fa3bfa78ccf3f0a623cfc6358c1f18aa214c6118aaf06b2261c5fc8a23143e3c644f589c318123c0c6198c8d17222e345288eff17fa318c55a850704620ffc0dd8d631db23d1c74f8b750e1d270e78c89c3143631ac6118e8913aa274459b8c2b1b2618b24e1cf3f18d6307c62a898717f2270c6048c3319622ff47158a64996331ac4c38c1f17f23cfc4e18c09186631546588bbb1c563c4a4e1cf3f18d6308c5578359130e307c5fc8c55196229fc4eb8f151db6327453281bb17fa358c6fe8eef11322b147858ae5185e36744e18b45170a2e4407d8a510af2307278ccf3f18d6307c62a88530cbe308c5578359130e2fe478a8f1917fa318c55a850707fe06ec6b18be918d6307c62a865f1e322ff463185070376358c55a83ff1e7e308c55783591e4a23d46cf8c6b183e315432f894312f633ca6cfced711322b147858d9e97d330247818ed917223d1c5288b75082a2fa278cc9d71bfa2dbc78c4edb934231ac4c38f3f183e2fe478a8c550f0222d44bc8edb1c52038456d89c11d612fa67218b49185d) (q (ReplayFast.packedGroup 6 0x27ac3798d4d032e2e9c66c8b83129e333c53c89231e8230fc1c98fa89b0b32744b88af31b0a2524645889903fe30ec6df8b589b0b248c15c8d4f1a5230fc0e28df7185d2fd67a58d63199e3dc47d34f059e72333c6b18f4a9db33a345424f759f5a3e842a6823516aa19c44a48c8b17e2253c5338d65158616f41ac8c0f123a304c28389451e96318c5de8d63193a333c50a86f314f229544918df311322f9c6d18c3b08462d6460b8b390a662ed45ce8c4b187e1cfc1c98f751db12d665ac8af31e093b666d18ed89f5b253c53385bd06b2303c48e8c130a0e25246458ac312fa3e847d68f7114f23d2c5e28c63144e28a45158a2d14aa2ff463e8c011d2630844f58a150de62fd42de8359181e2474609850718c61bcc50a89eb129e2b0c4be89451596246403a88991b0a368c6c08e5b15760fbc605850d0852337c5d289a10a622fa44b58cf712ea3e5460b4bf592460ae45fa82b90de628544f5891b16aa05c464e8f8f15ea27ac5618359181e25c46de8f771aae34146fa8b5116e63ac4605850d1a4e30b466f4f8f982e07ec2998d5319be2c845968635121a003c5fd8dab17562eb470a8bdb1f1e21b45208a071cde28fc3874bf59aa2065c5d28de3084a3a7c6948837188a1bcc15c8a1513d635444868bab128a2b2c48c8f59182e26844ba8bf50e1e2d8472b4fad999e358c7a54eb1958625f44a28acb123212147588deb10d639246c44fab93421a3c7644fa9934225d41ce8ec919a238927a0c6f313d628543388d4d032e378c0078c3515622e9452a842919f227862db8c5d12fe35c44f0853f1a31353e3388713018a34a47a08d4e985b30b40074fa7929e29e44fa89f71f3f3a3454a4b8799be3e4e0078ba5175a2f6c0b08f9295772afc4a28aba9f2b2dcc4728f950e0237d26decaf9103a36f44c94bf5928a25bc5278bf5063e101c5c34f8f8de628544f58b1903f614cc102844717f6365431a87fd19bd30ee17384b1187535f64d0853101c13e9629884a49f471bcc66f4d4f8de6353a7d0cfa1129a16f41ac8c0f123a304c2838f4b1ee2245c7d18ac31596251c4a6897d1f4a12146f58d7d1c9226844bd8dc29f4b253c6b18ccf14f227dc4fa89490b7a0d64607891d1826141c7b88e8d152a318c5158a29144e2f146458ac3128e302c09d8fa516aa0dcc33a8c9d12462cd45098c890e261f7c7ce8f8f09e610940918c25193230144bd8c171f3e2bb44f08e2516f634627d2c97b1b3d3e8e2838c631ee22ff44a689171d2615f44bd8d9e9f433d2c6b18f39199d3e3e7c78fa1185e320e64183fe9f433e3c6d08c2f16c21f445934f9f82761c4c4bf4d9f9586251c6cf8cf311a636843708da29b3f2b0c4a3819f1206367a7cec7df1f371c4c4178d289f331c4c6944c819ac630bc6078c8118153e5e57c89929f2b0ee468c8bef1f2700746b84c99989632645e6801d1bbd395e72b8d7c9f23047415a8e5312d53e3e4a2800b158e368255dc485157535de5d68d769f1b24746288d029f13197c4a38d7f0ee233ca597cb2f1f113e2e00d8ee49f13175c5e34f87957e25142be8d790dc235fa7c2cb33179925063a58675128233ca7c1cb39105e28dc6154f8197ae1c4c6478bb718bd3dfe1628a1517ae3d4a763c9e11a3d32265098a9917e22f545eb8edb1912242458e8be31d8d3df656e8da09c7f2f545eb8da9190a38fa51bca3713fa28cc0048c6f189637742128e0912a7254c74f4f7b94a2365275cc6e71d713de657e8f769ecf27f46258f5d1ecd3dde682885b1aad248e52b8a5518fa334e66989231842261c6004f7596e6333c1ac82e5095a37d461788bd162e34b27b9c5331c1d3ce666185bd06b2303c4a78a7913ea27dc5428e8d12923dc42838c131252324479c4e8d9d1a24945e44f71972e25246318bfd18513d6650a8f589edf14cc7ae4d69887e321c5f78e6e978b253c53c8bc51531354e0fd86f313d628545da8ccd175a003c3d78cdf0572354a767cecf171d393635e85fb1c9a35a27b6cb3f1ed729445074b9d93d610a42ed8b9d19bd3da657783031aad3d9e4fe89c9189637545898e609ebb2ccc7ae4ed791be3b5a7b2cc55183d3d8e5ef8dfe9ec31dbc41e8cfe9ebb3d747304f5f9c1e3d7614c8e089eb710a459985db194538fe5ca8a9b013638fa7acc1fb166633327abc9491e962ef47318bf11bf22e5a7aac9eb0572153454b4f5393d608d455c8cad166a00245c74f519712006c64d4ab988522a5a726ca471c2539de527856f19c539d673a8e631cee367273ace7515213d2e4a481bb0a0e318c5fe892718a23d2a763c5d71d8d32265098b35042a175c5c78c89178d2b3e5678e4c9a072e5c73ace751bf5350e50887f70a662a3a68dc7f7151d3d2e5e28c8a9de32b1c559c3091af132ee46a8cba9e9b2c5c0e28d1692cb33040284a2382ba315a763c2e11535254e2f08c429ab7293c7004ef387ba390a6fbcac71bed34c6698829d1a653b5e147892a9bef0c246d08123132532ae59c8caa9e4b19c450a8b3919993a367468bc8922f3a3448b4a25944a3c6479289491bee2dbc2be8ed69e371b9c78d4a259e3229fc5cb89d7144a3bcc76b8d5b144a3bcc76b8f191e4a29fc5cb89d712a63bcc76b89431d8e26c477f8bfd130e3004788897b02ae197c4ac49539bee30a46ce89a102ae252c4a6895306e6) (ReplayFast.packedGroup 6 0x22d47954f83923235fc5de8bf09e5725e460c8f2b1c51301e5b980e7180d3c8e3478c311f5135fe7318d7f172d3a166938919153e305c7428a991e4631427abca9f18a23d5a597cd2717fa1bd448c8b2f1ac6333c53c8a991e42305c7318ef515f204944ba8992965f246454f8c511ead35fe4a48df897eb253c5fa4e6f92e63e5a7d6caed1f592fd66938bfd0dea2fd448c89cf13922a545518a9f13a63c84747865f024a1e0454589431dae39bc6bf8c511ac62cbc4bd8ccf14f22a644a18b8b144e299c0ab8a13145216f41ac8ce519e624c43e0867518ce39cc3a389a11f06284c59a8bf11546141c4fe8f9b1f0213cc6258f5f182e2bb47114f83987e22ec71984a5182e2e0c7c14b2f993a25dc1b9815719e535fe5e28ccf1ac63d5a737c91917ea349c5fe86f51dae273c4e48a9513a63a3c5458f2103c2398c5518a9f1dea39bc6288d63199e29e454c8bf11afe25cc60b8b2f1cc63bd44e789c9152a274c7478a8b1546141c5098f67166603d40048ecf17ae15f455e8f68965f25dc64e4e6f92322a7c7378b2f13a6273c737896d12e63a147b38d6b177a2fc454c4b2f92ee32f46b18bc5199d35fe4a1865f1afd3b5e4a5894d0ca539be4a1865f1aff15f455e8d7f033e33ca693c9191546141c6314f219232299c7388a9f130e30047908a79199e358c6288f569f5b1d9c7114bf59232299c7388aa30a0e273c4e48a951cc6274c5fa8fad1ac6333c5e28a79130e295452b8c0118fa318c5fe86f51d1e3bd45458d271ac6333c53c8a671ce22e2c4c38c0114aa295c63e8e83145628a451389450b7a0d646078ac31af23b143708c0b190235fc5d086750cae39ba693cc9d1f1325dc4a28ac306e63e22737cf9d1ce53eb648c8a9f18a23d5a7c4cf891af12fd648c8a671ce22a8c28389cf13922a544e98bf51ac6333c53c898714aa295c6008c6318fa2ff437a8e8f1f0e2a2a5fac919153e31447ab49199232295c5fa894f14f13e9e50c86f30a663e4c6a64f71977a2ab26a0cedb165635025facccf1ac63d2a782cb471c013ce63068d0c9ad330946b4491992323ce46678d631e953d4e50d8f52923316f41ac8c0f123a304c283894512323c142e48bf5178a3dc46288fa71f5a39bc48b867113d6349c54c8bf118c628543798ed71e4a353460b800f032e2ac45d38b2f1f5a24645fa85bd06b2303c48e8c130a0e3dc47d38e6f122e19c47828bc518a2349c54c8c630de627ac50a8ed71a9a065c5d3800f186a2ac44868ba10c6a2ea45d28f25182e29545168a2b1452289c6b1878116ca10a46a78d59190227847a08c6719b232744b88ac503fe334c77c89a10f5603ac7864b2f98163b145648ad115b22cbc5ea8dab12e2327459a8b8f178e2d745a888bd18e605b46fa4dab928a3b1456c812513253b5e2de8359181e2474609850717ea3dc448c8e6f122e3e9c7828bc518a23eb46938a9918c61bcc50a8a2b144e27ac3388d63046a327476b85bd06b2303c48e8c1317ea2f147d685071ee22464737891716aa3e9c7828c511a4e1bcc50a8a2b144e27ac3388b650852337c4868ba1158a320276bced7182e2ce42998bb50c7a0c4c5d68c3717422fec6428dab1b5a36c40078cdf0bf60dd469d8b55158934ee6178b17164e34ec00f8149163e24ac7268e3910da29245ad8e149daf04944b88af31325349e4a78a789cdf24745fa8bc518a216f41ac8c0f128a3c147378f050b7a0d64607891d1826141c5fa8bc518a23eb46938ed71ee23e9c76387f71456289c59c8e83190539be6058ac31d893566080821b08be3562763c94f14f13b5e7b88fa7128a04942de8359181e253c53c8a2714562a646318c1712e63a0c76b8d63185e2d9409d825f0fa2320464187b707fe2b9c6128c051c4a25fc5bd8ec69daf302c5618ec49a4f251432f85bd06b2303c5aa8d271dae39bc5088b390a0e3dc47d387f70a66383c31e8ba11456289c5aa85bd06b22d945628c809daf302c110897b19e5349e4a78a789cdf2d54283894f14f22a646318c1712e6367a7d6cbf50b7a0d64607891d1826141c7b88fa7178a31447828fad13d639bc78285bd06b2303c48e8c1317ea2f146288fad13d6141c7b88fa71a4e28640fd8c6317fa3a4c379853319662e1c6054e6f9cde28640fd8c6317fa3a4c3798533196635347c98c0a9cdf27ac7b88fa7128a246c0f085bd06b2303c4a78a79144e28ac5168a9918c62ff460b8e93142a1bcc57c8abf19663a0c6bc8c0b16c214342148ab90c6a24345d58ba10e1e301c5278b731cde34fc5a88ed6970f10a45c34d2796aa141c7b88fa703c216f41ac8c0f129e29e45138a2914562a646318bfd182e3a4c57c8abf19663a0c6ab8f771a0a302c5a88df516e6349c7708c069f5b24642838f71122e318c5fe8f871d253e2e77c8af71c5230647c54c8396ca358c6178c8319013e861ff8c051a593dd62708b451a692fd66678d631e953c1678285bd06b2303c48e8c130a0e2fd44c38f751f4227ac7d686711292322c5f8894f14ce35942de8359181e24746098507158625147a58c63177a358c6678a150de63c9453c8d4d182e289c5148a55174a37cc2128be71b0a19c44f58a150de635340078ab1129e333c53c8a29144e16f41ac8c0f123a304c2838945166a322457689231a9e3d3461f8c2f12ea37da491ca150ce2))) (q (ReplayFast.packedGroup 6 0x2ebc77589b114ae2954611898718023be47ce87810a2a2c8c5d586570d4e378c52b8a551452289c6af8c5f18892c8e5918df09dd71c3c2b78eeb136224646118515130e30045ce8df11342174c7ce878113122fcc54c8c5b0a720b4c34786df150e25e44ba8507193a318c0b88f59182d3bae5c68f43171132066c88a950cae3a347738bfd18c6141c6098c2713623994611898718023e7418a85150ba62ebc6408c230a2a28a45138b830f4a39ca640caa7173a3bd46f8854d14192e767ce878114ae2954591c5311e06316c7724e739abe37c2742cb89130b14e45c64baf9362308c4c38c011f3a1e0428a8a5714aa2dac15c8c5b1be22e347818b889d93267446a8c23131231645aa81ff00ea3a4c5fe8c6314ca141c5438f591d9127666a889d9152d290e5388a431a1928365148a27057234a263bcf9d024a308c62c8a9917fa305c7498af918813b266618f9d0f02308c62c84631d92300c790ccb31d2531064ba8e24947f260c51f49a382f2268a51fcc23123214545f68a3f1456289c0328a4f1882349a51fc9b11232308c28a8a3f1be22fb45a5898718023e743c0898918b22a6452b8a551456289c4fb89f516d601942fd8b270f6e3b2c5878ebf16f626845e88b59094a0b4c5348975171a304c5c485071e06318c7908c169d4f3a9c5c44a3f85722464611851517da28fc0328b4b18ee308c62c8a2b1452289c4fb89f5164e1edc5d08cad161e381432b8a0b141a34a462f86f319be2d542a681fb171528fe48c8c230a2a2fb45158a27147628fc59387b71ba6349e5168a2713d61c3a5c5c9b11846261c6008f9d024a262462c8bf31716349c64e8a65150e2ff45d78e929a4f3e7445a8a5714aa2bcc7954b8b99863e7445a8c2318b22a6452b8a55182e300c5328e9315ea3caa63bc9191846145452b8a55145628a45138c77171603144c18bed10ba2c9c3db80fb174230946f1865713ba317c6938d5e98ef10a46618e651232308c28a8df118ee3e740f0898918b2295c52a8a2b144e27dc4fa89850a1a246461185151be22e8c42e898317d926166c88a95161e359c31e84891d1a1edc5938b6110ba2fb451c8a15130a3a147738bfd18c639cc2838ef918262d147ba8c0f16462b2458b8eab1a723bd460183f700ea2be47bb8c149ce73a1c7ce4ee7972e308c62c8efa9f3b26c452b8a5518fa261c6004e87933a2c147434e8594ae29545bd853f1df22c144ce8e4a974726c418a8781184631645408d6314ae29545158a27164e2e8c3db8101051e1c046128ddf13ba261c5bd860d18023be43d28b5918ce305430380a914e92d662cb8bf58bd22f42693c60d18892e2e6118c591456289c4fb89f5161e1edc12f8b26974728ac5138ba3164d249659b85e11855331e5a186471d7e18ec6864ead94263ab248bccc7122d381e5cb892717e237ea610cc47183e14524d8ca67136224646108c7699233a3c732c6f517fa39946618c9094cf253c53349219242246c46a89251c0d39c660f8c5993ae316448c4ed9925a2f2c76c4f218a2a31dc5f68987149e30846008c9b168623ac7b18e989447380c7224d199c021222750ce03014d26164c28ea0924f31b45de8c63193a2ff44938c129a3f347c3f58d189233253c48c4bbb962e365a5d2cba517752f164a38ac31d89246648c8aa3178a288c64e8a9f18a2358c6678a791e4204945338e711716261c6008d2717ea27f45ac8bf513d624645518bc51446327454f8c511ac6333c53c8f2114ce39c45c589871802295c52a8a2b144e349c4fe85bd06b22d9416284291d0a10a416289eb116a39c44c38c011532295c52a8f9d1dce39cc7cc84f3195a285455c4e859d0a286459c8ca919462e7431e8b550a9a2e847398c81082a3bac25e808f18cd2d6661f8b591d0a28646548737175a003c7aa8e73072607fc7764b5995e625c44c94ee79546141c77381ff16b13e665148a271f313e76738898718022a8c2838b550a9a2d647738e729447349c59a8bf5143608d450e8919153e2f146288d631e4227ec4fe89ff13d6288c5fa89eb1436349c11a8a1d12322a7c5e28c511ac6333c53c8f210f02299c5c58a29144e27ec4fe89ff058a3d6c2148ab91d0a2ec44868ba517063654212896f1f3a39cc4ba80351f49288e5118c3f143608d43c08125199e29e454c8bf11546141c4fe89ff134225d434780351f56264c1f18b8315da2df466c8bd70012375c33e4a239d0a32a439b8ca30c7a1ff46ca4f0f934a3c3a5e2c919178a333c6b18f569ea311947a88c9b14a6288a624cc9b160e2e247a883b518652c2e5858c329e8f2af44a3839310de22647a38c48965f0e4c4378cc9126e33fa693cd2717fa1bd448c8e631dea2fd4597891914ce2a7c2de83591e423e0c6288d63199e2e2c53c8f9b13d622d40f08e71130e30045158a2715463e045b28d7f17e228645518507140227f44e48b331eba3d6c31e831316aa05c45d08e731c7e2bbc6038cc91a0a0c0c55f8ed69f0332744338af514ae29547954f9b987e295c52a8aa31f3632cc76b8e71130e300452b8a55062a03240f08a1916663e045aa80751ce60ae451b8c2b1706178477c868f11762bf41bd8cff1a7a24dc5728d3e9f032ccc73889871802295c52a8a191b6e39cc0b882b9146e30ac5c185e11c763be27cdcc9d10ce2bd473889871802) (q (ReplayFast.packedGroup 6 0x32e64c48c131f3a32e47ce8c2318b232cc7418e93038a309a65cca8706a628fe76a8c269d4f3e7418a8a5714aa3a9a666cd071f3a049454c8bfd182e3b9c57d8cdd122d3a9e4c88a7516063a9a5ddcb4b17752e2e4fb8ee7124227d45e48a8516e63e740f08c2318b2145420b85b71be23a4c55f8af900ea3412683c9b11532341c5c58c1712ea333451f8b73130e30047ce8315024a295c52a8cb91362308c48c8a991a0e2e2c60b8975199a261c6008f9d0f02145452b8a5518ee37c47658ba51362295452b8c231232261c600851518ee37c47658a991a0e2e2c60b89751f3a1e041698d7c974b2e345c4899f0a62129265ccef9173a32e45c6899b1712182453a4c77971633346838a3f054e31da5c5c9b11232308c28a8b8b1be227dc6838bfd1dce24844fa8bc9152a07ec50c8a85130e30047ce88b5131231645f98a5714aa28a451389eb05721bcc5d28533170e337c0078197195a2eb46f184f3176a39845478c451aba2b9c7498b551e5632cc7764b8b936227dc6838bfd1dce24844fa8bc9152a07ec5428a3f16e6308c4c38c011f3a262462c8bf3128a2e2c5aa81ff13d63d647928fa7193a3a4c7698a86999b26c44fb8d0717fa3b9c49089f517922a5451f8b73184624644c38c010a2a2a6452b8a5513d6174c77c8ccd1362295c52a89871802174c5d28ef8999b37c450a8035182e07ec59d8ccd16aa2e2e2988a5514ae3b2c7ce8853113233da5d2ca15057227ac4fb8d0717fa3b9c49089f517922a5451f8417054e20dc5d28b5502e22e2c59d8d529f4b05c46154d079362308c48c89871312318c2838c13147e2dcc6008f9d0f02032428a8a5714aa27ac6838fa5184e260c5f68a4f1d422d8c5438ec91df22da44c48c630a0e2d8c3478a8696d32da44d88c23130e300428a8a5714aa27d45c18ecb1e5a37c45328a1d143605c45d28bcf12492da65e88997108a33c2764cf9d062a295c52a8d1517122e345cec539053e29d25b1c9b11d422464611851513062fb45278d07130e262463185071826303c51f8b7318023e7418a8a5714aa15bc69380a716c63be45ce8df108963b2460a4b63883a2d0c7014ea193622464611851513062fb45278d07130e318c2838c011312295c52a8b7b0ba622ec77c8a87168615bc7504a2d8206392a683c9b1184624644c3898918c6141c6098c011f3a1e0428a8a5714aa17ec15c842914d237c45438ecb175722ec5ac4fa59362308c48c89871312318c2838c13181e28fc5b98c011f3a0c5428a8a5714aa3e944d889871802295c52a8bab1362308c48c898714aa295c6008ecb1a0e262463185071826303c51f8b731f3a032462c89f713ea13844028a87182a118c5168dd111aa22ec098848519e128b67ce87810192308c28a8a2d1452029c10f8d27149e2fb40bc810317a233c45be8b6303de2da45344bab973a3be27d2cdf10c8e0d4c1058ef9150e30544458ec9815229d4742c6091d092e764d88987173a3002683c9b113d6308c48c89871312318c2838c13181e28fc5b98c011f3a1e0442980c918b2145452b8a55145a28a44fb89f516c201940968bed150e267474381031df2392c3238117100a2c246f88c1517123b2c2318b8d17a233c406d8b7d009a2d8c6838a691d922da46e8821e9d433a846934ba59452289c5d289d89eab309c6054eed950e327267acb391c1531c6563800b18e132067ce8a5714aa206c7818ee498e32c1c3d08c70947f28fc61189190a2a32044f5898317da33d47768c271eaa28fc7768c271f3a3a0c46a4f559362293c6118919130e30047ce87811312316452b8a55145a289c4fb89f51b222a546e886571d1a029c7398ee70e1e3c3c5fe856f1712318c5c6850705a62a1c45d868f17a12ebe4ba80350dbd3bb677689b11902308c48c89871802145454c8bf114ae29545c18ecb1e5a37c44938a1b175d3bb65408c811232308c28a898317da28fc67a89f71312304c2838c6317fa3b9c49089f517922a547768c0b0d1e24646118c81130614545f68a3f1312304c7aa89f70a0e318c5fe8ee7124227d45e48a851d063e727aac9a113ee141c6318bfd1dce24844fa8bc9152a2d0c7ce878115322fc45408f5513ee2624609850718c62ff4773892113ea2f2454a8cf515022a643798fa5006a22ec5d58c169f4b27dc4c48c130a0e318c5fe8ee7124227d45e48a950de628547ce87811502358c54c8bf1145a28a45ac8bd1094a30f45be897912ea247c4938c1702aa2cdc5ef8bb49eab37c47aa84a512da25e449385e1175d3bb62868c5c9eab2dec45d8cb718152eae5dc8c0a964725e42524cf5936227ac6118919130e30047ce87810a2a2a046b18a5714aa2dac15c84290bf637c47658cf5181622ec5ac8bd1187a0b4c7878ee499eb26c452a8a57130e30047658f9d0f02262454c8c2714d22d6401a88bb150e141c6318c17167627dc5fe8ee7124227d45e48a9503f6286452a8a571d963e744298f0f082a2e245c68ccd0dae2d5467a4eeb8bb6382a739c9b11846261c600851514ae29545148a2717063b2c7394a05940a1462796ca5714aa3cb25d7ca29144e05c44928bb71a6532064d88a5714aa308c48c898718023be451f898918b227dc4fa8c81136227ac52b8a55184624644c38c011df23e7428a8a2d144e2ebc46a8f9d063e3a1a5d7cbed149e) (ReplayFast.packedGroup 6 0x309c5d1813b1d262bf43fd8aa89487330c4fb8c7718063b9c49089f517922a1454a8c2313122a6460b8c630a0e304c5c38f9d18b22afc5638e93184e04ec42e8ba29cdf26c46618a9918ee305c5c08d0718063b9c48b8b87130e30047378a4313ee3b9c49089f517922b0c5424a43998627dc63b8c031dce24844fa8bc9150a341c48b893f1f3a35e45b08cc313ee31dc6018ee7124227d45e48a8513122a6460b8c630a0e304c5c38f9d1456289c32b8ba1164e3a0c6134e6f9f3a22d452b8a551452289c62f8e6e9eab330c4fb8c7718063b9c49089f517922a146838917127e3e744a08ac31af12e9619e8ba50b0e3a9a4a0ccc313ee31dc6018ee7124227d45e48485150939be6948a6516aa25dc7c54c779362261c6008a5714aa31dc5c38f9d024a39bc4ba89411f3a3d545218b830f0226641368bae928300d47194e6f9cca2e1c6838f9d024a27dc4fa8a8519ba3a3473789f513ee2a147468ee717fa318c2838c2318b223546c886571a0e33744b989191f3a049432f89890a2a28a45138941136227d44fb8c2318b223546c886571a0e33744b98919130e30047ce87810a2a295c52a80351342055c2528e731d961f7c6f84941950e133c4a08e251be22bcc53285e11a6539be7378ef498ef3be44ba8c76976b085470c4f55928a3d547ce8ad91af13d564ba8f9d024a264a7d0cb3d1456289c58b8fa11ee9290e01a8a43167a3d545da8d07122e24fc4b989f7123627d45e48a95184624647ce81250cbe262428a8a9917e22fcc5408a2b144e3c847198ad915da2bcc5ab8d7916c232e46668b3d13122a046b18a9917e204ec79c8c2318b228ac5138de09e73309c6178c13124e0d642838bd50bae3ce40028db5180a34b458e821515353ce64a88f391d5133365438c0b0a0e32746138bd5164e2c5c2eb83ff180a34bc5aa882f19e617fc6f84f779456289c5648ac71a6a309a51ccf9d184614545a28b43184e2fb456381931af1290e7aa8a431a0e245c7ce81251cdd290e5da8d07122e24fc7ce8c23131231645158a271d262ff4631850718262a1c01a8f2115ce2b646bc8b611972309c6f0cb45164e03ec6f08d0d1486183451c4d199a3234325dacd07122e24fc7ce84cf1e422b647624f5593123b9c5fe8c630a0e3d5473289891dce2ff463185071826303c1ac8f9d024a2ed44ba8f76976b3bd459e8975006a2e2c5da8b3d12a2333409d8c5d1d512ed65558aed1c493d5654384cf1f3a1e0409289751ab738cc4cc8ca4971726c46118919130e30047ce87810a2a295c52a8b6b17162d0c3068d0d09121fac6ad4b8b97da26742528ecb0fbe37c27bbcaf91f3a04944c94d33905e34ca771cf9d0f0217fc7714ccd93ee27d46118c591b2212246b38ccd14723ce65a18f38999b1be429f8ca6970f26c44c38c0114ae29545c38ef9199a3ddc7328ad91a0e24647ce865f1846262428a8af917162ff4631850718263d5477a82a7022e16dc6f88c27150e2ed466e897312813d564c48c131a0e3e744fb89f512422f2448b8a85127e35e465c8c2709c212145434b8b9a0e24647ce8c2318b22a044fb89f51dce2e2c74989211792245c08b8a85127e3a0c7628f549eef26c46618a5714aa261c6008b871df22a6460b8c0318c6141c4fb8ee7124227d45e48a85184626246098f9d18b23ddc7498a3f13ee3b9c49089f517922a1476a8f9c947f309c2708cb3150d3dde4fb8ee7124227d45e48a851312304c7ce81171d06309a5dace831f3932e67418f9c999b26c452b8a55130e30045c38ef9199a32e47328d07176a33744c48f211dce2ff4631850718263e747418c2709c2045c5438cb31de932e64d88cc3199a295c52a8c231232261c6008b871df22dcc6838f9d0192262428a8a9913ee27d460b8c0318c63b9c28389211792245c6098a85197237c44088f77150e138451f4bb59f3a04944b98e249e433e74092891712e638927bbc48519f533366618d07199a26c452b8a55184624644c38c01170e3be428a8f771be2105c6838989099e2a1c2838c6317fa3b9c7908916999b300c7738f21122d3dde4d88cc31cca295c52a898718022e1c77c8d071f3a07844c48f771e42330c7ce8125180625cc4c94f77922e3b9c5fe8c0318c6141c6098c0f19ba133c54384e10b6e178c6138ef5182a2b1c03a8f7699bb32444fb89f511aa2a2c5424f21936227dc773892113ea2f245428a5714aa308c4c38c01170e3be47ce898918b22a647908f9d024a3372790cc1718c6141c6098e83184e138408b8f21150d2e1e6618d07192227dc4fa8b871986341c48c8f9d04aa308c4c48c590a2a3334631850718262ed456c8afb15fa300c7498ee7122e24fc7788df118e2309c3e88ec5150d2ed64d88cc3184626245b98ccd18c6141c6098c0f1a0e24644c38c011f3a078462c8515176a26c46118b73199a318c2838919130e30047ce8315024a14540db8ea7190237c46808f9d128a26246098ae5160e3b146138353150d3406680899b1c692ed66018ee7122e32e45da8df115ca2c1c6408c271d4e0cf454387d10a3e3a4c60a87fb1eed2ed64d88c2316e624644c38c011f3a0c5428a8cb91be232044c84b8791aa2a147468a8b1dce300c4b98c76974b295c52a881b11ce3b9263bcafb1f3a04944c94ef1927e26246098f9d0e2607145438ef1184d))))) (q (q (q (ReplayFast.packedGroup 6 0x10946568c6f1aa2238c5c78efd1e5a2c8a78ec9b11a0e22ec4c38c011e322d545128f9d0192295c52a8a0d1d3e2dcc41b8cfb1df23e743c08a5714aa268448186e118b62e3478e8b8897c3341c5128a191e322d545f049cb9cca341c63d8a2514323c645aa8a7f1396295c52a8a2916f201d40ff8ef51dfa2ce439b89eb04462a5c31a800f032e36a460d8ab1175a2e9c6f18e0b19b233e42e384fb1a4625fa63dca671362341c77f8bfd1846261c6008c6b144a28c47ce878112a20ae42fd8429181a31ec61f8f091755341e6838bc10a0e318c5fe8ee7122e2fcc48d8c9d12ee0dcc4fb892113ea2f246cf8a849237246c5b58a991666285c4fb8bc10a0e318c5fe8ee7124227d45e48a951a0e245c611891918b214547c38b550afa19d47498df10fee29bc0048c4b0a66383a7c3c91b13ee2f042838c6317fa3b9c49089f517922a14683891716d624fc7ce865f12f633ca48dcd071782141c6318bfd1dce245c4fb892113ea2f245428c231f3a316448d8f871d25246e54c89f71782141c6318bfd1dce24844fa8bc9152a1fdc50b8d07122e308c48c851512362f042838c6317fa3b9c6838157122d246e48d8b550cea37c44bd8a6f00122e9c62587db19ea3a7c5bd8b8317dd29be4d88d071782141c6318bfd1dce245c4bd8a99142e261c6008a5714aa249479a8ef91706174c5f7491b93ee2f042838c6317fa3b9c49089f517922a146838917127e3e7432f897b19e53246417892499bb15bc7004bc1936239946838bc119ba25144fb8c9113ea246c5378a95122e308c4c48c1315322c6448c898718023e7428a8a5714aa3a0c6138a391df23b144d88e6514ae29546118919130e300451c8ef91312304c7ce8d07178233747418c27122e303c0f0851514560d4c3e8851f1be23bd460a8075157e3de2515ce65153227dc64889f51a0e2f0466e891b14de2a544c48c131f3a3a0c6138945122e28ac5138ac9184624644c48c131f3a341c5e08cdd1d06309c54c85151456289c5b0831f164e2fb43db801d16963afa564cd79157e3bd459c8ac91532308c62c8a1119312b263db825f164d3b16543848519663b1477a8ae515922b4456c8b390fee2e947448bed169630147bb4ba59362308c4c38c010a2a07145d28df094172d2c75f4a399cca308c4c48c131f3a341c5e08cdd1d06309c4a289f7192227d448d8a6f152a245c54c891918b214545158a27167628e45058e651676251458c8f9d1456289c4fa8cb31d8a3bd45648ad10fee045c6028d3494172a1c27087a714161e9c270843f167628ac5138b171f423dd44ef8e0d0f6d282e77a8abf1af22d8418f8b2717da1edc64c8a0b1c0938366258e0c980b1edc1ff8c4b180a34b44ef85d71a3639545048dba97832f044bd89b1184624644c385151be2295452b8c011d963b8c7ce8781131e35f25e0c97b153227d46118c5913ee2f046e889891f3a197c77888d51a8a2a1c21f8bad170e25045fe8a29144e31dc7c58c871abd351649f82df19e53e2e4d88a991422261c6008f9d116a295c52a8f6f082e3e2c5324bc1936226245e08a8703b21ebc4c38b871532341c6008a5714aa28a451381570fbe357c74f8713082e351477c8b330ba626c44c38c0114ae29545148a2717de3a1477c84171716357a5e0cef11f3a197c16f894319e53a1652b8a551d092e1e4bd8b831f3a1e040ab89a117de263c0704ef1936225045fe8a991846261c6008c5914ae29544fb89f516aa3bc45aa8c771312304c7ce8a2b1452289c5c38a871d06309c1a9825f178234a2778c8d51b2218b41b98a65142e249479a8ef9170625ec2e9815717df3e743c089a10949321e4fa8c2318b227dc2798b0f184a195c54c8c8717de36625c3cbc51f3931de49f898918263e743c080c90cbe2dac3ef8747150e29a445d897b19ca268424283e30b5e33ba4a0c9411232308c28a8c7713ee3b9c49089f517922a144c48f9d170e1f7c5e28a86970f27dc773892113ea2f245428c2318b215f47498b551f3a26245c389f7124227d45e48a85152a2a647788f9909e635a432b4b87978a2a1a4a0c15712f627dc773892113ea2f24542893f1f3a197c6794c778cea37c254cccc31a0e24644c48a9918ee305c6018c631dce141c48b897b12822e1c6618c7718063b9c4fb892113ea2f245428bc51f392e1e5438b6b13ee3b9c49089f517922a1449f8f9d0cbe308c28a8cf30cea1f7c6f84f55976e24924a0ccc313ee31dc6018ee7124227d45e48a851a0e245c49f8a99182e318c2838f9d131225046618989153231dc60b8c630a0e304c607835913ee300c773892113ea2f245428d07122e24fc7ce89511d523d545b0885d1af22b1c6134f55998626c452b8a551232261c6008f551df2262454c8c77182e318c2838c13181e0d644a88b871806341c77389171d5218344fb892113ea2f24542893f14722a544ee8e77016925065438941158635e27aaccc3136231dc6018ee71a0e245c4c38c011eaa2dac4fb8ee7124227d45e48a85127e3e743c0865f14ae29544bd8c5b19e62e345c489571cdf267c78e4f5599862464611851513062fb44c48a9918ee305c63185071eaa2a1c7378df1148627dc6018ee7124227d45e48a851a0e245c49f8a9518262e1c7ce81e118b235e45b08ba313ee3b9c49089f517922a147418f9c9747) (q (ReplayFast.packedGroup 6 0x3c542148f0b0bf63d943c08b6b155e0d6454689a1094a25d460b8c630a0e06ec6b18b5918cd35766ae8d0716d6254452a8adb15f62be477e8f65024a1e044ba84291e1638cc4d0899907c53bf677e84cf08523cfa77ecefd19962dac7324ccb9996261c6008a1b1e322d5453f89d708ca39747888c9b17fa37f46ce84291e7e31d466c862d17422e1476689a10ffa144464a84151e8a1cf40278b8917d22f4a665c2b9199529566838a5512a2341c4a78a570fba25d44c38b6b1f520ae45f4893a94ab10a479f4d5d9a0e35745468a55182e25c4579893b0572341a52acd5d14aa0ae4768493b99963d9409289929a0f341c77f4a55929e29e46678d630376141c6314d079a0e25445af8a5517f924f649e893b1b0d341e4a88a151a0e3c8c78c8b55144228d450f8a3113d62ae45cf800f186a373c670841d1a95341e7858d07130e26844ba8f65024a38cc3c08f9d0d1e26641f14d0798d63cfc683868f1cc9341e4c38c011e222ff477f4e6592ea04947198781134226641f14f9d92ea3d940928e2515f229fc4eb8d03183e2abc1ac8c0f181606ec2838c9d18c6286c7ce8bfd1bfa39946ce4f23942a3c8a785caaf06b2303c54688bb181606ec2838c63006a305a791cf2312a132561c98c949abb07fc78c4f239e4635741628aaf06b2303c7858d07181606ec2838c6317fa3bfa732ca7f13ae340c7b281251e322d545338c9d19b218b44ea89d11b25341e2678eff18d62ff47b281251e322d544ea89d114ce299466c8d930c593c2e6ae82c51e7e261c6008f0b1e222ff477f4c219a0e30826bbcd071aed3a3e7328e8e9d53293c7544ecd9a0e3b3277ace651de929b668385bd14da3ad46f84beb9a0e2faa72ece5d136127e668389f89ad7341c6b54db39a0e36ca661ccc3180535b66838d6c94b3341c52c4d739a0e35ca6bacd071ae9366e6838d9a9adf341c6b74d939a0e364a623cd07188d300660089b094f3341c53c4aaf9a0e2aba785c975099e0494719878113323292533caf312e23892791cf2314ce357416289511a0e29fc4eb8d031eca1e0445a8c1f17062abc1ac8c0f1f563cfc605898703763c2c64e8f3d15e629f47684f2793423c9a791c9b114ce3574162898718d630044a88efd1e7e2bcc4b884cf1c4a04947914a679aba0b144a78a67187e2542533cc6b12a23cfc63acb8318ea269c4cf8a670f023eaa533c9b114ce25d4267898718022e0c518846518ae0df42c48c0d1936118c7a48cd1094931d64d88975130e30045c18c75136e30944d8898718022e0c28d8c7d0f023eaa612cfab0f0201dc2328cc11e92326a63ac9b11a0e300463c87dd1e92399c2c4851b02a13d3e57d8f4e987f307c4c38f9d9e023c2a6aecd5d024a25444ba89931cca29fc57c8ef49abb26c44c38c011e222ff477f4a559362261c6008f11024a3bf45798a569e173c2c4d4c61f18aa04947a78c09135226b47334a5792a200d462049519986300c77f4c2390ce3c62683ccc31a0e3c645aa8eff184631ac5128a21143e254452b8a551aba2dac7ce8b7b0d1e14c401a8c3f1996300c2ed8ce1143231d405a8c2516762ccc6f184f3188a3a7a7ceccc31cca341c53f8f9d1dea289477f8cd7180628646ae8b6b1e322d546118c6b12a21a3c2988c3f199627ac79d4f9d9362330c6838a251dfe335c6018a191aba2dac6118c6b0b7a0d644c38c011e322d547ce83151502358c4a88a5714aa28a4513807519963e6477e8b330d1e30fc2ed8c750f4e3be47428aa7193d3e6668388671e31335e7328d0714fe3e740928cd71aba2dac6118d071e322d546358a2512a21a3c2988c3f19960b147cc8a771919335e77a897519ad2c364858b0c9abb26c46618a671a0e28c46118d5d181a3bfc63d8c0317fa261c6008c6b1f3a1e044a88975134200d478484a49abb26c46618d071dfe31ec601898718023c645aa8a251f3a1e0452b8a551452289c6ae8cc31a0e3bfc63d8c0315e625c47ce81251325357677e8a1b12ea268401a82b9094a2e0c7428d5d1eaa3be263dc9b11846341c4c38c01144a3e743c08c7b13423cb47328d0718f6289450c8b191e322d5453f807503fe3bd477e8ca916721cdc50e89eb0c7a312c6558ca300121ff44e58b8e9e5b332c15c8f2d1a0e289450c8f1916aa28d45188b331eb600245d38c4b1bba1f6c7048f5d12a53d6e4d88e651666341c5128a191dfe2ff4611898718023c645aa8c6b14fe254452b8a551f4a249476d8b831df22aac57889eb19463d6c39b8c3f1dea22ec1bd8ea69e5b3bf4796897901c2263c25249cb9032365263dcc7b1362341c4c38c0114ae295459d8b331df23bf474289cb17c2341c5128c231e3207fc66582b913d628645aa8c6b143e3e743c08951195a374c54b8d2712f2176c4b784a5111630fa5f0c2a31889272e4d88d07144a308c78c81ff19960ae44f58a19130e30045aa8c6b1f3a1e044a88e9f09e625e479689a1195a129454b88bb0bb630fa63dc9b118f6341c61189cb19963bfc5fe822315562f844d88d07144a27ac50c8c2318d616f41ac898718023c645aa8a3514623e7418a8a811ac6295c52a8b7b07922a5c0078cad1b9e13cc5068e9f16e620dc5c18ef918862bc469e8353160e30ba5f0ca2513d6261c4d08a1918023c645aa8c6b1f3a1e044a88be10bb630fc45d8f1d09e6) (ReplayFast.packedGroup 6 0x372a582c68f18b601dc6f48cc1129a15fc729851310d2315460f85871be214e44d089ad067a26246818359181e304c2838e711f3e358c5828c6b1692351c57f8af712f232bc4a38dcc960b0cf44ba8afb1c61351e6818359181e249c6a34a0f93ce278c5074b7198aa26246818359181e304c2838c6317fa39c45b84b49983a31544c48d0306b2303c609850718c62ff460f8e7106f60fa46178b490f262c145f68a4d1c9e18b479a8b71905e3a4a582cb0502f233b2657cae3053e344a6aecd0306b2303c59b8b3b124e2ab2619cc5518653e4e6ae8f929e9735747a54f579aba3d5a703cd5d1c0d249e6ae89269f1b35747c64c999aba32625b6cd5d13e62db248cccaf123137c66f889189cf739ec48c4c139aba304a6b8cd5d1ae136666ae8d989bbf35746ef4d679aba359a5f6cbed12312c3e6ae8b0e950f35745434d919aba3642628cd5d18a132f66ae8cbc9a8f2fc46bf496794a2393a60ec987183a30024c8cacf1b2d30ce3068ec29dbb10fc5ed4c4990ba3802782ca510ade3c1265bc417196d2c2e48c8a13143a315460f8987180211945748b031612326c5f68f71149e3ab45e7cb1b179d37b66f686de9ee3261c60085890a3631f266eca4f168633724dfcc5511d63b0a5e7c62d179e3d464f689f11b2d37b66f480769e2b293c5a58dfe9387357462a8e711312340c1ac8c0f1826141c6318bfd1d25362662a8d81803a3b0a6d1cd5d1312340c1ac8c0f1826141c6318bfd15153e7e6ae8c551ce224b45e58ed91f1a3e7a533cccf14cd3bbe56181ff1ddd340e62a8e5d18412e4e3ee81231ca632fa745ce8b15212fae4c38c00930b294c4c38ec317f226146044e439706294c29f860d1d86261c5fc8b8d08d239e46ae8b4114a20f747208e431bbe273c4e989f89cf339e448c4a9d953a260c5f54a8b922e3bec74789c99392274c5458b9297ff2ffc77d4ed99aba26246288d031db13b0e7618918935b26b44db8f9198fa30026c1ce2713822bfc6c182b5084625346f789a101c2067c3cd8f9115c2368a6c1c9c115fe30644a689a115b2251c6c18e530afe36246c04d83928e268456c8ad71b8637346c185131b13067c0704e499c923622667caff024a048c660871d130e30044a68e49199e25e44d089c315ae251c65f4ccf999e2dec66081251e2a261c600807712f230c44d082d30dbd333e6ae8919024a315460f81ff1be2219c660894d1c92261c6008f15136e31f472e8c2106b2303c4c48c130a0e318c6678e711bda1f8438e846502462bfc6fd8f5119362bdc4a389791342388465f89bf15c6174c6894dfb9d1a2d04528820707ba3d1431e874d0912343c68682a70e762a446fd8c171d563b046344f159e2a04944c38e5d0fba31e46008a791bda1f84660807708ca371c7b88b0b1ea2326c6248af716063b746198b75033e26444b3844d1a2626545e849679232049462a8e5d18420d646b18c2f183e26444b38c0f1bda1f840238c0b1a8e097c5b8859d1a262dec3dc8bed149e2d2c671856d01f62fda4c8cded0fc226424b3cded0fc22dcc4c84b0b9aba049462a89871cba1f7463c89a518420d6460789891826141c6318c011b8e2d7c58580791862259a585c12518aa39c46678f151d1a2c2c54a496792ce2efe56d8d8e961724647b88d63024a31544c38e5d0fba31e44d28cc1129a39246008c57183e30841ac8dc702462bfc4bc8c31197e2c2c5718acd185e3b745f68df111d609d46634a95999e305c6bf4e8d967a2cec5488c171bf53dc66ae812518aa3c546678e71125a2f2c4c48c511a0639d47b88e8d14222a542998bbf1b2618f278ac867024a330438e8af5130e270c6004edd934a04944c38c011b8e3b742d88d8e999f25344b88cc11c92048c57f895f1342251c65f4ec3983e3b0a53cca5318ae30024d7c9ab1e0631546104ee5935626bc7724fa38a1a3e8a734cc091cd230824aac919145e2fb45f58a9d183d258e2b78e0492cf259c4b189549a83284c10a8d40956b2ce450c8ab49977331465d4acf93e22b3a688c9f11a212d9e4f48b66983f307c28a4cc990de3322740ca151d012eee58d8bba957327ac55c4bb1846a2ec27d2ca1b1f492e762e98b9c9dff0e746204f53858a3d4a7b7ca111edd3d9e50b8f669d5728447554e9595f2264a73ec99f1cf939fe5988e7e96170ed45854f35942e3cd27aeca171eb93b6e5098eda9cc3285c7304d7f9afe3a5277dcefb172d2a6e4f789f115352a264c38c4715121452635c94918c6305c64549199aba2462760ca11165a3b0263fc3b518fd35764c38d5d18d63bfc4a78bfd14f2333c6b181bb0a0e318a6aecd5d17fa3bfa53fc68f094935766ae8a7f1e2a27544e88f2f155e3c546ae8a11183e3c645aa89d513a23ca479a8d930c592abe5328979155e230464689f9077129fe78a8d5d142229fc60f8f1916aa27544e88eff17fa35bc77a8ba718463c9a78acf151da23c2c78a8ed11dfe2ff46ae8a111e322d544ea89d1167228946b68d6f1b2607fc4f58737175a2e9c4868a651a9a32a44718b8e9e173c6453f80751de93c567978bfd1dfd3c9e5328f291e693cde57b8e2099eb230467a4aaf955e0d646078c6314ca141c7938f369abb35745124d0782ae1292752c4a11a553c9e4c38c6b183e2fe47528f269abb35744c38c6b183e2fe468382b91da2))) (q (ReplayFast.packedGroup 6 0x27044fd4cd595fe25b450a8e7118aa22d432f8b5316de27244a1837319aa2b5c57589a102ae26a4715893d19d6360c7138e5112ba2faa66aca1516a62dbc4e4837312da39c462a88b517f2306466a8b8c934f249c64e8ab7142227244d08aad02ae00d41f184a5137627ee66a8b8c942b2ddc5508359181e39c46bf8bf1124e2a8c2838bf913d628544fd8b91134e2e344e789d31ada2f8c73f8bd515d63d5c6b189f9084a393c6eb8c55116a27f44ff89a912f2391c7878e2116aa07fc6178b5d1cf6128433e82b914bd30067728c0094f3261c53c4ef99df23002618cc3118013cf64c38f3c99d333a46004f01930e3c02794c9871e512e464c38b9098c331846004b89971230025fcc98717f1315e62b8c009b17261c6c549b3930e26ca63cc98718f1399e7338c009937326c6004c09930e30224fdce4f13f627fc7b64b779c9e274c4fd89cf13fe28745bb8a1b1b2635bc31689cd13d63dac52c4b7796ee393c6258a331546141c7388c6317fa31543c089fd14263bcc7b38eaf105e2dec73d8a8b1342055c736897b09493bce4c38b7716aa28cc7388f01166e2a8c2838c6317fa315432f89d3139e2a2c6c98d7f0c5a305c7798973141e39ea736c9871ce22fe4234832d1cd92dde4c38a331ce23c0459b89d3139e2ecc6c9862c96cf39c462a865f12b136de03a8db69bb72d0452883dd1c81393e4e989cf1ad526a64c38e7117f206ac3ab8e6c9c8f39c462a88b515420d646078aa30a0e2f544938aeb0356391a4e6c987146639c47808b049743146c5098e189cff28cc2f98e7e9e272cac5da498595ee25dc71449e995fa0dec69e4f078a9e2c0c7834a33930e39c46048a3313d2261478949e9930e39c460489e9130e174c7388c550f022fe44d084a50dbe067c5d049e9930e39c46048aa30a0e318c5fe897b13d2273473d8a8b13a6273c4d48e4f1b2618b24f4c97915420d64607892717e235fa4e6c9871ce231543c08bf91e0614c45c88c5b1399393e4c38e711e523e925d0ce6f1722294c1698b8c9ba726545e849a996662cdc5738e711546141c6318d7f1352305a779c9d3139e3ab46b789f914b229445a08ef298bf2c1459b8909182229725f5c80d1c5d30064c38c009f23261c7c84c8b9292322a507c943102233ca688c9e713ca081268ecbdf07723472538c0651c01256e4ad8e289c8b2cf408b8d0c9c8f25e4714495b92b63882697cd2d021a34ba5daca1317693b7e10a8ede9733285c79a8e0b0bb6342a69cc2351a713ade51d8bce98a7311c6298eb718b62e326afcb3101e6343a6cac9e713c636524e8cc0f06b227446af8e69153a2d0c5cc8c0f06b22a7452789d11abe39a459b8bf71686287458d8a9507ba12247208e471c8a29c41418d11165227b45074b9997323bda734c9871cd22faa6afcc0f06b227444d58d5f1dee06fc62f8c0f06b2357c5c084a1184e253c4ea4c5f981e0d6454e8a4f0ade1f7c62f84f3084a195c6e98ba11c9e309c5a589f313f227a44f1870e9c9f2e044a789d49abf26ac4e88d5f181e0d6454e89ab142611245268b47068e0f7472786570fbe2a745268449168e39046ed8b671ba6393c2548473088e1c9c02c8e451c8e294c50e8b1b131a2ddc0b88a0f138e27b44f88e1116522cac59980bb1c3a2934529856f0e1e384c5024d5f87ba11246078359153a29345a38e4f0cae1f7c6af49ab9356303c1ac8aa5189a303c1ac8a9d13a22d1c52684491a6e112454e8a4d168e294c5c08a1d163626346ec83dd152a391c722858b0e9a36bc5078b6d138e27b44f789f116522cac70f8d251a420d1c70d4d3787ba3902552c94f15113aee4e289c71ad531366078359153a2c6c4e88b4b189a26ac607835914a6253c5444c4d9dee293422487931c82391c7228c4d00ca27cc507ca1d1426283c6d949ab943a303c1ac8a9d1636261c4e88d03062a1e044d589b51606308477b8f29037e3aec68a8d029d77309c5a586091cde174c0cf806517a22fd45be899514d2344c3a38ebb15ce13cc2128bd9154a247c4fc49f393e627b469b49d1981e0d64681873b0416309c4a789871842302468a8c0f06b22dcc4a78c471d6e340c18a8ef7130e26d44a78c2118a630245ce8b8c93ab261c6818c2115123454604491f93d2279448f4a95968e0f747274d5b92ea133c3c081251ab52fde10382751ded338e231846917a13bde5f589871dca30845448ef717f12a7654e8ec29db7183454e8ec29df7315473889891a060d646078c130a0e318c5fe8efa989f0cf467d4c938b62239c03e807519ed368655f8945090a36824d2c9a5192539d65a18ec299630ed46584bcd8012312c5a18b37143a26fc50b8bcd179d2f965a38bce997b2c0c6d24e4395ce340c1ac8c0f18aa39c44c48aed15f2390c6058c511db23e7c65e8be51cea2dc42eb82a7189e0b5c5d38eda989f251456c8ae71a060d646978b17189e3682721cb411706390c20b8d0d1a8e00146378b71142630aa5cdcc551312340c1ac8c0f1826141c6318bfd1ce23a2c6a38c6b1b463dc44df8f3517362ad269cca1b185529766868a5d1a71333e6678af3006a38c263ec987180209d41038c7c96932d0c7614eab96763aaa582cb371d592fd63048bf494d729ac5ce868f0fc237bc62d4a6b8d1e14e419e829f18b601dc2898de914d62c1446a8945090a) (q (ReplayFast.packedGroup 6 0x235454589eb02e20ae454b8d5113ca36cc4f689ef13e234bc5888b1916922ca2697c2a71a5d379e73889891afe2fc45de8c511ac630c46818359181e304c2838c6314262cdc5c08c55183e37bc5e38df11ba61a3c5fe8dfd16de252c4a6894312f6379c65d8c6512fa31544bd89431312340c1ac8c0f1826141c6318d7f18622cdc6f78dd30d1e22ec4d08c1f129a17c43288e531b82370c78f895f159a26ec60b8bed18ae293c5e68eac98cb339467987c116aa319c2be8bb30e8e3a2c5d382a70fb6319469887c71f21379e4bd89431bde2f1c34788bb1342253456584851bca25f47244de59bca379c6f58cfb19de2b1c55f87051a9130c66f78c311a8d2f1e2328469065a372e53c8b889bdf37bc6a38e711bde372c4ba8465178e29ac64d8d5d135a2d045288b3f12da374c50389bf161233b46e5896d178e11945358c9b1bde31544ba8d5d12f6281c4df8c1f1aaa312c77d8e0b122e1cdc0b889c31e8e37c26aac465178e29ac64d8dd31b9625ec4ba89ad1bde357450389bf168229445b289891a060d646078c130a0e318c5fe800905fe18ec6ed8e411a1e34342bc86e9151634e46aa4ced976600246378bcf18963aac6b84b09937e27144e38e97189635aa503ce711312340c1ac8c0f1826141c6354bc79ce2372c4ba89891a060d646078c130a0e2f1c5038b3318d5281e6f78d46978f37bc6a38e711b9625d44c48d0306b2303c609850718d639c46e98dcb18ae3ab40048dd718de119453c8b8918aa25b434788bb1342307c5e38a07149e2fb46b88179161233b44348bd116fa115440a867c978f39c458c8a1d08ca29e45c48c571b9625ec4b68989001218b44848c4b1b2a2ac46458bf1177a31446b18bc71ce225ec4b6868f1312340c1ac8c0f1826141c6318bfd1bfa252c23288d51f0a3dcc24289bf1d46313c64d4bc7961e2f1c58589ed13e2365c78d88bb1b4239c462a89a108ca29e45c48cb1143a315c6818359183e235476c8b0f1ac627b44f88c2f1616365c6d28b4b0dc233b45f64f1b8d1e22ec681835908ca0b5432d8f1b185e2d144f48c9a978f39c44c48d0306b2303c609850718c62ff458789c3151627b44f782350e6e2f1a627cda106f60b546274dcb9ce237bc6e98c550d1e22ec4d089891a060d646078c130a0e307c4a68e5d094a15fc4348e531b962a8c7388c55134222ec34784a51b96144c6e28def1ba626246818359181e304c2838c1f08ca26b45358a51193626dc7a38df118d6351c1ee8f451df618b45998c1d1e6a3e945aa8f31122d26de7388def08ca29ac64d8c55134222ec34784a51b9635744d68a51136e374c4c48d0306b2303c609850718c6307c6fd89a111761a3c252894d0afe394c2898cdb08ca29ac64d8def16aa19d45cd4cdb92fa251c44c8cdb15c237326fdcdf107ba37ec7a289bf0c5a2ab44938b7117652a8e62b8c79160232c455188d51db231ac6a38d63142e2ccc50e8c2f16163ab46d286e119da2fb45278b4b179d372e73880771bca33044a6857f1ca621a434788bb134226246818359181e304c2838c6317fa37f45b7894b12be372c65d8e3115aa38cc65f89390b0233ba7a3c0751e8d2a8e4d08acb128a32fa6f7ce7118aa1a3c45d89a11312340c1ac8c0f1826141c6318c1f1cba11945af8979094a15fc43485131bde2a8c6e48a331b16268445d868f12f212942898dc900ee37a42bf8da71cba29ac57b8f3718f2256c7178b030762344a6c5cc9b137e362c4a68e5312f22bfc4d089470a9e37345718da49b172e246c58a531b06219c5508dfb1be13a7674e8da49ba7315434788bb1342307c2328b831ba637c463e8c9b14d629e45c48a9f12f21294434854f19792a7e62a8c1f1ba637c460e8d469ba72e0c34788bb134211946e98a6b19363dc455084a512f2351a6e9cb8308ca29e45c48dd31ee216c44d089891a060d646078c13153e21a42898da51b922b6c53e8c9d177a2fc46bf4a9f8d1e22ec4d084a512f2351a550caa112f2351a550c5131b92351c0ff8d82954725d46678d469b9701dc6608513128a121477f8ad91b9528ce73889891a060d646078c130a0e31aa6e9c68f1176119464d8587134a196c4348dd314e93e8e4f58fa29efb129c4818945159625340918f7d17253b762998edc9a2f307c5e8878118a925c62c48eac9743312c004863d16822e8410a8990977339c450c8b3b0f4e2ee470589e51b2218f2579caf312e2264a559cc4b1eb932866378c2b16aa328249fcac7127e2aca69ccb351a71341e4bd89a11a0d26161b989849c9f393c4f68d169c9f39c46568b0f134f278c4f28d4c939339c45268dde942b307c6f849678592259a4d4cc130a0d2dde5298b909ce339c462a8781024a2ddc4d089a912f2285401a8af30dbe26645394a15942a27245bb8979135226844d38e4f189628cc55185071ce2318c62a878115420d646078a9f13fa2dbc55b8b5318a2305c59d8eaf1ebe2dec53f8c0a939327245bb8979135226844d38e4f1bae39c462a87810cbe27f44ff894302ae03845be8379169a0dcc6754b77942a2ddc5518c9d156e27240ab897b12862a841ac8c0f124e2fc47318b9716ce37e24d3ca1516ee39c462a878115420d646078bf9154625b44d3896d1546141c7388c6318aa1e0445a8bf919aa284460b89a1135200d457986df1c42) (ReplayFast.packedGroup 6 0x315c5394e5d9cba260262dcf9f18b526fe4df8a7a92c7258c6b04d579b96355a719cc571c6538a64968e289c4f24b47134e2598ae3892711cc571c4534fe6e58d3e9a7b39d469e4a93937e2a4a53ace7514e9344e73a8d129a0b372c6824cff98aa33fa67ecc5519f933ee62a8cfa99e73e7c0704cf79f3e12925e5cbcb19ed37be6f78cf299e331546784cef98aa33ba5e8cf9f17a137067cf86de9b8b3e7c1f14ce79bde339a672cdef19c93b665268a9c93933e9448b4be5801227245f249bb9f3e12944dd83e29d37183466e4f899f12340a6b1cd631e952bfe6818aff12f23a6a60fced9183d3d2e7388f4a9387302460f4da398aa1214678497d9cea29d46898b7315d22f7274ecf9f18a525666f7897b02ae256265acbc51a05280e4368a030b093e367cf88bb13062464671832d1d863b665fc8b7796ee2e32516ca4f0c7a38045a389d497ff39c45ff4b958df22e524cecd03133a18c45164d479682343a5e3c9eb0de60ae466f4e75862a340a7cfc7811a052f2e4298d0292c7159c6814c7d84aa340a72ec3cb1a0531560648d02925b22d468149bf8b92340a62bc1251a05372e0f08d029bdf197c681c4651a060d646078def1b96326c62b89bf125a31547618e5d08ca372c64d841718fa315c4df8962925b302c4968bcb1f3e3a646258d6a98fb11946e58c9b1cba31f462b89bf1676315431d8e751a19258e5278b4312c539767388c571bde31544d089891a060d646078c130a0e318c5fe8c1f1cba37c42988bc71a8e3b646a38f8d12f632d44be8e9c996b315460f8df1178e14c44d08e5d0a2632d44d982d301c13e3662b8def1a060d646078f8d1f3e368c2ed8c0a9db33b6460585db11822a2c4e1894312f61fec67986511b8a370465a89b305a603827c6ce7118ae37bc6818359181e10fc0fd8c0b1f1a245a6a3cc55183e37c45e38531134211946a38b01171229e47b889ef1a8e25f474e4f718a260b4c0704b0193de351c5e38b011d3a32d24f7ce7118ae340c1ac8c0f18aa37bc76c8c0b08ca372c64d89bf16762844705863d19ba3b0a696c9ed13de34b26a3c4651b96326c62b89bf16762c644b68d471c1628747b8863d0626312c0048ead1f2229446ca8db313da2e826a3c9791a8d315e62a89a1183e253462b8975006a394c62b8dcd18ae00d44ba895f134225342328945177e2e4c53c89bb006a25d46608a79137625144d6803512ea257c2328dcb193637bc4d0894d15aa2b647218e4910d237aa660cc4119823df403b8f1e97272e245808b931d3a39242898e251c662b644cc8dea977f119462b8035177e2c0456a8b8914f224946e38c40924b00d44ba89a10a260b4c36f4bbf928a315c01a897512be26844a68e5d17263a7428984a50dbe067c169899913662efc5394dcd9ce226b46a38d0306b2303c6f78ed9181635fc5f889891826141c6318dcd08ca372c64d8c7d14262cdc5fe8dfd16de25344a58cbb12ea24942328dcb193630cc62a862d19ba3b0a492c9251f4a2d54545894302ae33cc4b28fac9b9b11946e58c9b18662cdc50989891a060d646078c130a0e31545eb8c8f0c5a33747614e539be214c45e384a50afe01dc2898e531982373456a8c409b9b39c46f789a11312340c1ac8c0f1826141c4af8975006a3a746e68ed9128635fc6058e31199e368c5f88af915da351c7bf89c29bd737ac4818f1e935b25d46674c579ce226246818359181e304c2838c6a996b144c4d08531196a263c2524dcb9ce226246818359181e304c2838dcb12ea31ac62a8dcb12f2315c4d68def1312340c1ac8c0f15ae322c5f88bbd124e31446058f6f1b1218f47828ec29f4710a47d14ad798aa372c4bc897b12da315c4d68def1a060d646078c1f1f3e351c6d18c0b1666176c6c48e0b0c7a3c145f68c5513163b0a6e5cc571b96174c56b8e5915be2b5465780771bd20a7c6894caf98ae372c2e989a105a61b7a56bcc571b96174c4d0851305a61b7a72cce5918ae372c2e989a115ae32bc1698dec9cb326844a68e59128e373262bcdcb0ba626844a6846514f22e245808b0318ae363c72c854f197a196c43484a50dbe1e6c4ca8dcd15ae344a6c7cc5708ca29e45c48b031b96174c4d085131b1e067c2524e9d928a2b2c4d0894d1cb2373262bcc571ce225e44b68e9d1bde26246818359181e27144e38c8b17e22ef44938c511666302c64c8d6a98af31544bc897b12da3a742328a791712315c6f78d0306b2303c60f8f9f1a8e302c5998d8908aa368c7a985db1386382c6258009191e37c429889a507de324a645ce7119153a76738846514f22e2474e89891a060d646078c130a0e31aa74ecb031b963d3c4ba895f160226844a687dd1d3a048a6e5c4651b9537be2328def1aa226246818359181e304c2838c631afe2a5c5c08de7186226246818359181e304c2838c63166e315460f8def178e37c46e98bfd1bca31547618a4f179937967d28a8a970325145c08975182d2e0654b848515962e046f78bc70d1e22ec4d0894d1cba379403b8e491e3e2b7458089bb18f235ea6a8cc9b1b9714e43048dca952f379c6188b3718aa307c6f78bc71be2374c4c48d0306b2303c609850718c62ff45458fa512122ac40048dd5195a0c146f38c311312340c1ac8c0f1826141c6318a13166e287462a8c1f1bde2f1c6f88b6517fa)))) (q (q (ReplayFast.packedGroup 6 0x344c5698a929ec726842988cf6965b2cb400e8a1104463d8c7af4d4184463502538cb4b14e13e8e6bf8fa31b8a3d0c53288bb13421a3c75989bb19ee06ac60f894f188d371654e868f1b8a39a419e8fa31e86299472ec9a112f203ac67b4dc593123e8c631850718263d0c59d88eb14ca22ec4d0868f12f2371467b899717061bac5368cc7184e2114677496792ce3bda7d1cfa316e639745fe8dfd16de252c4a68cbb0e6222ec3478cfe9f4735fc5f88e5d17fa37f45b7894b129a32ec4a78c470e623e8c54e8b4318422fe47548f431ab6305c59d88eb11762684347899d1706345c67b82d312f2307c5c689271e1e29724cec8eb16762d0c68c8b6119dd397672e8955133a2b9478b4e5d9afe2fc472e8c471f4632cc6ad8e8d182e3d0c54e88eb1b462e0c70b8a6d152a331c54481ab124e3a0c6134da397e22d0c72e8c2117f2311c45d868f13423d0c5e88cf705a6265c4bc8c1f171a368c4938f0f16e629766138a5d141618ea548ca91129230a267ec73119fe0f5467e4fa3929e39a419e868f1f46314c37089b917a2265c6774b318c06357c59885f3163e2e526dccbf115ee2bc46368bd4952b23ac59d8b43149e294c6ed8a951a1e312c7604aab8356267c6e04d6f87ba29b2707c9031b8929167058a451c1d2c6e58d8ba70c5a28ec75b8d95138e35ba75bca3d1d6d247648e8aab1bf9279e5098b33102a3d7a555caab17f9278e4f189e716322f7c6dc8b211ebd3ba65ff891693cb27944f18ee89a5b34b46b74c39918233d461c8d1e9a3b34747054d77943a2e846bb4bf197e235fa555c9a918c52d966138c0a9657270c63084491be13bfe224837d1b3531a648186e11f45385e2348e16932b174c74e8bd1160626546894fa39cde314a7c9c1fb0a6628447c98fa299d314c467489a119ed343e3a684891a1a343c3748c6892cf259c7004f439afe3d0c5738b331dfe253c7a18b371cd22cac62388bb16ca26246318aab0a0e0ec46098c0f13562dd277fceff182d26ae00b8587182a26ac5364b7594ea2e74615c609183d3d0e65a894f1e862a745098c2b11aa253c6108b75143a3c045a18a4f179e2ecc5aa8a8b12f60b7c50d4f439cd21a3c7a18c529857260c54e8bfd18c6141c527894f1426262460988d518422fe445d8a1d13421a3c6158d6b129e30ac34789a1153a2ff46318507149e255463f8a131312304c60788d518422fe45ba88bb143a33147568bb51dee2e345558c5b13760b4c2a48e6912f6338c5e8891714da26f44e8882f1bb6305477a8b0f0262056c31589629ad7309c5a58bcf1d5a3bdc5c6857918b626ec7208e6912ea282c4758cc2998b3d2c5f289d498ff253c509898917fa318c2838c1311aa28744c18a9d12aa293c6158bb3179e3d2c5f28b4b13aa309a50dc9431bdd2dd64a78b751436235463f8053198a35aa50dc8d518fe2c3a70bc32d183d30062c4851b180131fe7548c2b18fe2cdc70b8c7f166e3aa450d8a1d136a3bdc54e8f4b12e1385e5448b411c2e311c60f88bb05a6338a70bca6d07ba385c7d24c7f8d1e22ec7348c530e6239bc3708cee985730843478f291e0229b47348f0318a52dd672e8c2116ea3c044b48e6896eb22ec3478e5d16ea30ac72e8ea91842286c50e8b3518fe260463f8235166a3974754868f143622ec50e89691d3a2a7469c89af1a2a2fd40048bcf14da32b45a589eb05723a046b149819cd23c0469c8f4b153930ae6598e5d0d1e30ac5aa81711d2629b44c089b5065a16c473e8ef7153a3eac5e58ae919862dcc4758c5e98572cdc72e89eb1d52286c50e8c2b001218b46568f45166e286c61580091bae32b445d868f1cba311c4f58ea9143a26d477b8a9d1e96276437984550572353453689db065a280c5be8d169e8b2a247a2851113b23d2c54e4b759cd23a744d78b030c1239bc5368bd116ea05c415c899514ea344c5b98ae71a562edc7d24981988e22ec60f82d319c53d2e5a18bce98ff397461089c5138e31fc4b48d391b2618b263fc9c7138a39a47808d391b2618b24b4cc211e5229b42988f031d39392e4b48e4a9d2b25d474a4c5f8b12317a73ac5b11cf931265a58c48930b007454e4ac391aa25145618d789f3f31bc79a4b0f91aa014c6628b0e927f3a2c545897b1286055c2be8dee98af06ac3ab8c1e95e7315c5794ca19b963282681c93f1a05341e7cf8d06925b24b44c24f37925a3cda5facf9f17e9356e6ad8d029e0f3c1c6814db79b6e340a671cf9f19c5310662b8c4098a73e7c6294c6b9ce231aa737ce6f1a053e5e62b8f969d1b39c47464eef9dde340a745ce711d153c3e7878d029a2b34546814b0d961a340a743ce871a0535f67cf8d7c9e9f315c7a74bc5978a340a7c9ce711f252e7673a8b9c98fb31f463f4b599f3e2d6277fcc571dfd268e4d18d02965f372c62a8b2e9f573e7c7d54f699b963da2749ce711d253c5e78b8d029c7738ec6814cb39966340a75ccdcb1d713d0e7a18d029e073c0c6814c3d9a2a340a75ecc571d793a5662b8e949af335e46814e839d06340a725ce4b1a0539f673e8d029ac730f46b14c2f985e358a60cc92d183135c67388d709b3339c46cc4ddf9ce2377a6b3ce711acd2c3e7388b0e98cf319c6b14c0b98163d2a6c8ce711b2130a67388c289bfb39c46fe4d8d9b1a340a4c9cc57132532967cf8ca494e7) (q (ReplayFast.packedGroup 6 0x3e166078e8f1252304c2838ebb18d6312c7c2499f981e3e8c4e18b7b130622ec5f68c0b149e29c42b78f05185e38046308ae9133e1c446c64bc5978a264c46a4bc5981e284c46a8bc51afe303c74789291826141c6318c16978b2ccc2998ebb18963d7c5e28c0a981f303c7d1c3591afe3e8c4c48c47150e141c6318995182e25a47a78e68988f253c4ca8c47182a27047498cc312d23ca46238e690ba630546838a8b085227ac5d88a911b6e29b44ca89891d2a27444d48c6a938335fc4b48e690ba630544e089a1132a3acc5328dc1182e2bec4cc8a729d2726844b48e690ba62bec4ba8a731332370260ac9691cd2182429c8c1e93a3303c62389691cd2174c4e88c1501522dd40d38e9292d325a466e8a65177a3b6c5364cdd9f46262466e8a870a0e318c5de8a6d1db735fc4ca8c1712ea00d47b18e17129e311a66eccdd1db630044c18955153a2d0c6874cdd9db6337454e4d0f8c5a2cdc7898b051a1d2ef66bf8969132a3e8c4c48bbd182e318c532850718022cdc5438edb1a322a725decbbd006a264e4ba89931c662b644cc89451342383c6bc4bbd97e225a45de8fa31312308446a8fa31312300459b8c27166e300476d8d191539309e4a6894b18162a1c2838c63184e23544a6894b18c62ff46fe8b6f19763a2c4a5894d18c62ff46fe8b6f19762cdc6008b651f462b045098ca10ea624d460789d1182924d66058edb1a322a72650caf9166e300469f8ca1126a001475e8b7b1d2d3a2e7458a90984f2ff46138dfd16de32ec54e8e8b198e186c5488b7b1d79308664e8a65150e2ff44a6894b1bfa253c5b78c2119763cf476d8a9d1a32186c57389751c453a2e54e8a4f0c363a2c4b680351c653a2e59b8a1d1e9632425b2cd7f132a3e8c4c48b73054e1cec20b8b65129a252c6058a87181e141c60a8c6317fa305c6fe8b6f1d163e8c7418b649d173a2c65d8af9158218ac69f4b658c8e105c5b249699afe26547d1898912d22dec76d8a870a0e318c5338c1692d335fc4d0896916be26547598fa3131231242838c13150e315c5b58d7f18ae3e8c4c48c490a0e2a1c4b48b5f132a3acc01a8cc31cee2a7468c8ae7167a38a44338e9296d73d8c67b8a6d16d61eac5348a9d082e265468c8cdd196e31745738b3d121a224458a8e2913d62d547404e779afe2d7c4ca8eb31b7229b262bcc57129e311a624cd7f132a318c60b803514cd26565f88bbd1f4626244ca8c49150e327473b8bf1132a2ef47d1898918922a1c64e894f188e315c5bd8ef7138239a273bc9831ced35f61b98dee989331246be8e69130a26542e98e771cba240c7434c49932a29945fe8a1118922f7c4a78c6d1afa39a42e98bdd02ae341c3048c5298932fc454e856f149e26545088927189235f44c28dff1e2a2c946138e0b129e28b2624c5db1182265454e8c491db229945fe8a9515213b664c58985132a39da6bec9691afa261459d8d191539263e3fd85ff143535f65368d7d1c2e253c6234d7d932a29b42988c49134235f44c78cf69d2f34345a18a9c932b265477b8b33142e300450e8b191dbe3a5c6008a1d0c7a312c0048b051b363b645a08f509d2f3aac74b8a9d1686293c7a58b0512ce343a7a8cd951ea2364a77bc8eb153926564ca898b1539265654e8b331f4626244ca850718262a1c4c2856f129e2a747348c0118422fe477b8a531d5a27540048a0b184d3bde54e8a4f1dee2e345a38c5b1c0a39042988d6e932b39a44ca8e69129e31a4561499598c62ff44a78a9d12aa2ccc50b8c01143a26540cf853102ae39bc5368a8b15122f947d2499597e2253c6108bf9153a2ccc50b8c01143a314c62d8609171a26547568af11d6e3b7c5ea4a959516055c4a1857d1bdd25f667a8a90973b36dc7454e77989236e45368a9d12d239dc7348b3b1a32253c6238b9d1f46253c6058c491b7229b454e895512d225f454a8a5a973b39a42e98b9c9a332d0c527856f082e346273bc5d301d627044a78c46973b03ac4e04a5b984e2fdc544497d96762a746248db914da25a46634db9934214c43758d7d131e33da65bcb43196d2fde0d58f0e98932fc44b68a9d177a3e8c4c4897912f6249c64e8c6d14ca293c5438bfd003a3a745ee863d18923c14613894f13a92f765f88a9d1d3a39a42e9856f003a293c7608bd5129e2a2c1d88c470bb610a45ba8e0b16e62c945ee4e9d803a2cec66e863d1d3925a65f88d7f177a3e8c4c48f29180225a454e896d12f225ec7598c9d14ca23ac59d8a8717fa337431e8e9c92d33ca45c18bf712d13a7670585db151530067948f01180230824d7cbbd17e125a65368f63131e35f2794c94f17e2311c7948e690ba62e0c4e08969124d3ca673485d317063e8c4c4894f188e26847948a8712d226bc6bf8bf11706174c62389c114ca2ff46368d071d66261474e8223153a36e45ea8a4f0ade2a2c1d884290bb625f274ecd7f1d6626144b68b830ba6311c54e8a4f0ade3a740cf8e6f1512307c52d8f05173a0a7c7028dff1cee2cb431e8b730f6e278c6dc8bdb1dba359c68985db13e62c1c7388c2712f625e470389169d3b2a745c18e9d132a30f46dc8c2716962cb24d7ccf71b82067c73782d3183d3ca65f88b830ba6311c4e08c21177a3ca44d785311d393ca664e8f2914d927064d089791e6e39746e0819f138239bc60f4ad38762) (ReplayFast.packedGroup 6 0x3b0a5e2c9c9006a38944c689c317da284c74789291826141c6318bfd13922f1450e8a8b1f2e34e459a862d17ca366c22a8f531ab6302a7cbce8f1f0a25d47cb4a8b9d1e2a2c4b98e330c36264c4a64e25939238945c180350bc23c044ba8f63142938964e48bc5006a38946ad8c0a9c4b3a3c7128a13166e3e1457c8c40966f2cdc69c8235058a16dc00489091562393a712ce8f1252304c2838bff122e25cc7128ad91c663c5c74789291826141c59b8a1317fe245c4b98e2515f23e145768a1d0b6e2f5c6538e19163614fc6ef80089e2f302c4a18f17044225344988ce4994f284c59b8bd71c32002431689091822329a48ecc0f12392fc6607892717e130be7d18c2e9827303c6094d7f982e35fa633cfa318cd302e6078c0a929b25344a58cba97ab2f545f84bd797ae2fc267acc0f1afe24a4609850718c6305a4e4cd7f181e3a3c4948c130a0e284c4e48cf51afe303c4e48bc51d1e24a460985071a16318c2c485e11e02305c5ff8c0f16f6284c50a88bb18162ee44bd898f18723e125dccbb9122d342e6078e8f1252304c2838d0b18d533d66318c17166633d45c18df117fe303c5bd88bb18163d2c60788bb181624a4609850718c62ff45bd897b131e25f44cf863c9e97245c2ed8e0b133e18f267acc0919ea262c7614cf5981e2dec67a88bb1815342e6078b7b1a163d2c45d8c0a9a17303c68588bb18153d2e59b8a13143a2ee47a58b04939335fc6078bc51d1e24a460985071392318c60b8c9b1e02178450a8bd111d63b0a5e8cfa31706162428d8f010a622f441698b8d17123c3c6178d7314163b0a64dcc091936262c7614c9b9f46303c64d89c316662c6474789291826141c5c18a13143a2fb45ff8dd5122e2cac5ac8c67011e39d400e8a3d1476302c7a88463121a111c5e88b7d05a62e344f585fb14c6337c1e48a029ceb303c7d18b8316b2319c74789291826141c5ff8dd5122e326c5998b19143a14c45e88b7d05a6293c2fd8e67171a39d478785b114c22ba46178bcf1ea2019464b868d1c062d5448f8d6d17962dcc5ec4b2b98122cac4da8a14939335fc6078bc51d1e24a460985071392303c4a5894d14263a3c4948c130a0e2cdc6358e4513162c5c3d388211816355c79a8e1916aa3e7c4d18d391f4a3e1473c886f19922afc3188d051af22b6c72549a3981e252c4a68e8f1252304c2838bff122e268c0bc894304422b946bc8cbb19ce24cc6774b17981e252c4a68bf114262cdc76f8e451d1e24a46098507143a2c5c7d18e4513162cdc5a28b0d185d2c5e6058b171e963cd470c8d3916aa3e1465989a319762b9449b4b17981e3e8c4a5894d16323a3c4948c130a0e2cdc5ff8a1d122e2c344d18179044232d46178adb15ca2ba465d8b1719f63e124e4cc0918c6305c4e4898b1d8527266078c091392284c5998c9b138628745f6801d1636302c7568b8d05a6338c50a8fa513422e626f8c9c3165637c44dac9b506fa3be26eacb831a0d27264c18c0f1d1e24a46098507178a2ccc5ff8c9b181233d460589c9181e302c4c689c317da284c5998edf143a00243168be5189637545678c611c162c4c55a8f851f46293c5388c2f0dce2b0463e4b139f46252c4a68c0f1816287448b8b13177630bc6818cbb0e620b7c67f49c99d5a2e341698ca519c625ec4e48a149733303c74789291826141c5ff891712f6055c4dd4cff99de1b3467f4cf593862fb45098b331632287467a8c0f1d1e24a4609850714262ccc5ff8c6317fa00246258e0b12fa176c48b897b152933d67568ef9168e29347a884c10c7a33d45cc83dd0ade288a664ccbb0606372c6644f9f981e2fc44948c130a0e2f5a6abc98b152124de7b48bd699f733bc67d893716e6355c6868b551f3e00125a2cb4509c2343431d8c4b1d56377a722cc0f1d1e2cdc7228b2f0f4e20844758c0b17da2a4479a8d391f4a2d547c2891908c621bc7c68e17132e2f2c3708cf09f1b3e345e84b2f981e252c4a68b1914262cdc50e8f4b1e6a2c1469c8fa516aa2ee46058f85196632ec5978919145e2d0c5278f511a1d39166078fa31d1e24a4609850714262ffc48b8d0b181639144758bed18c625ec16f8bfd194a341c2f489971c2e319c48c8a1b0e8e3d8449f8cef16aa2dcc6488845174e3a946174f6198aa3d82722cc0f129625347d18d0b18163a3c4948c130a0e284c59b8bff122e287476f8221196a32ec7228c0f1f46302c1108b19189637547058b13162e30bc422873119dd3916004863b1e6a2d54673893319fe33bc5b988451c892a466ef80089f0b303c4948c130a0e3e145484bb996322cdc50985db1c162ee44f68d769e9700247a58c4b1d56377a752c7db1d4939166868b45185d3d2e5278f4a962f2d1458b8e4513221222685ca131872342c6078e8f1252304c2838bff122e250c3d38c4b1d56376c3168e9b1b31376e79a8b5502ae25ec6f74d0b81ea002479a8b051a16376c6b94c398f4e2c6459b8a1d19ea16dc460863d189630dc61c873f001234b46488d95149e29445c88a51149e23040cb89e5138a0fe416b88231b32366c2028161148e292c67a831317f62a0c22a85f31a1238f44bf4b918c7a33d43d38e791d862e447818c089f0b318c5fe4bc5978a00d47c24ca79a1a329c5a08b431b3612fc6ef4f85978a2dec5098f8499c310fc080845f19c1))) (q (ReplayFast.packedGroup 6 0x3ac7c98c0b0a6623544a28acb14322bfa5ffcbdb17fe03ac49649a197b625e44d08f070ba62fe41698dc0925b24b45ed49af930626ba5fccb7717f126be74789af1afe2fc475d8c4b1b7135fe74789291826141c6318d7e935f33d47478929182626bc64e8ab31706341c5098b331d1e24a4609850718c62ff454a8a2f17da176c5c18bdb13ce284c31e8bad001e3bfc55c8919046a2e724f3c9e71eba382c5488b5704462dec5ea8af107622b4c6898b5d1606323c60f89190a62316a683cc0b1a0e2ffc5998a1316322f6c74789291826141c4458ab51d1e32cc57e894c956b3e1411a8737156a30dc72f8e6117aa2d5c5788a4513d628745098a4f147a3adc7a88b8f121a238c6a64a45948a2a447758b8e95673a3c4948c13135e32745598c0b1856285c67e8f8498573a3c4948c13135e32745598c0b17b62ffc6158e8f1252304c4d78c9d1566302c2838f1317aa2ffc11089431d1e253c5ed89a112f6222c65a89bb19ee253430481b313660ec44ac8ce5125e02f43a1492f925e38b44df4c2b97da08844d0897b111626ec6158cf69dd72d745694ab5966608d455a4d0797b62e0c4458d06945f176c21489eb145e00742b78eeb178634741898bad0eb636b40078f331c6d2a565ff8b8317b6174c6834ab39666284c58c8bdb1d1e24a4609850715662f5454a8a170852176c7c28d9b17da2f7c70589e716f62a441d88fa5123201f45ba4a9597fe3a3c4948c130a0e318c5fe897b152a3e144608d9b1e6a2ffc4bd815712862d546f74f359e6a00246378c4b13ce35c25efc9eb143a284c31e8c4b17be2eb4004800f1c323ab466f8d7510323dea6cdca131666287458c801d1c16366c31e4eeb803a3baa50bcb33142e34e411a8737001224245d38cad1562269a67ecbdb067a3a3c659837b19fa25326cdcc4b00123ab46cd8a4d168e3d4257ecbdb11163a3c4948c130a0e2bf41bd8a751a7a38ec5bf8ae516aa34fc5a883031a822f52789ca1d1666285c7898eb71dbd2ace7898223156600225e1c56f003a10a42ed8bc29b732ccc6dc4bdb9d1e2f6c4948c13139226bc5798c9c97b73a3c4e48bdb1afa33d44bb8929182626bc64e8b83181224a460989af193a2e0c59d8ec112f23212604cc091b0230624bbce8f1252304c4e48d7d135e327467a8bdb17062ffc4a189771252304c28383731dd238a47138c0b15ce2bac5ae8bd51422088c7af863d1b220c4a55ac737186e2ad26c0cb7b1b02302c4bc8960990b0c4c5fd8c850c7a24a4609850714322bd47c28737186e2d547148e2715d62d745ea822315352bd657a88671c513b06760897917062cc26c8cc8517f62a6e54d8d111b2130de6258bad186e1cfc00789a69afb3a3c6be8db71812271c4e28edd1b2618f24b0c9a10d1e33da57fc97913422bfc347896119e62df41bc4edd9422235465a8c0b1b023b72598c9a116f61e9c67b868f181536de4e289c7167636e46c9863c9b7314cc50888d51ebe32d46054d7d9252304c2838c631afd2f6e4e48e8f1252304c5ed89af19ea32746be8db91d1e24a460989c9135e32746db8b3116f61e9c6058bf912f226843478cf713763b0a598ce8f1252304c6db89c9135e32744948c130a0e2cec50c8d6718962eb461b873f001e2cc45ea8aeb1cd62d544338f850e6e269a6dccc091b722dec6c08e909b7333d460ccc09143225e460c8f8516721cdc55a8c4b175a30dc39f800f134e15346dc8a14983325e457a88671832399c7144ec19252304c2838b3b14322ad47058ec11f0a176c5ea8867181632cc4a68abd1ed12cc6625863b0626321431e8b3b1abe2cc2735c97917f230647618e289acf24a4609850714322ad47058ec11f0a176c5ea8c0b196625344338abd1ed1269e4d38e6b1acd3b0e0d58b769b6f36dc4758ec29b6f3a3c4948c131392141c6db8c6317f936de7478929182626bc64e89791b6e312c31d863d167628645a7898d1b322d0c5278e9d1c0234346058b6116e61a3c65288bb132e33c26dbce8f1252304c2838b3b143226bc64e8ec1156a382c5ea8f850bb62bac6058cb31b6e253450a83031d7230bc6638ec29afb2ffc0ab8e8f1252304c4e489af193a2ffc4a189771af93ba611089771dd1357e5088b3b16323b0431e8c4b0c76357a5ffce8f1252304c2838bff122d3ba61b98dee92873a3c4948c130a0e250c7744b319b321be45988d469abf2d0c5278d5f1ea22cfc6cd4bdb93062f6a6a3cd471b352f6e5ed8b7b13923a3c4948c130a0e270c5ed8b7b138e27147128e991b2618f24e1c9c318c62fb46bf8bf11316284476e856f0c7a2f7c78a8f05185e2fdc630498b9176302a5edcbdb13923a3c4948c130a0e262c6318d7f17e23e4c7484bdb9d1e24a4609850717b6271c4e289c9123a3a6c6a18d930c792f6e6318bdb1afd3a4660589a10d1e25e44dd8cf71ccf06ac733498b938e27144c58e911b2618f24c5ce8f1252304c2838c631afd2f6e4e48bf10a66284460488d5196a302c5ed898b1d852f6e4bc89c317da10fc2b7801d17b618f45ef8f05077231846708c670bd22aaa74dce8f1252304c2838c631afd2476712853311aa2fc448e8e9b181632cc6ce8f89122d3a6e59d8a111ebe18f474d898d1b31389674789291826141c6318d7e939327247128bc5006a25d46748df0978b38946048bc51316) (q (ReplayFast.packedGroup 2 0x3e12494ca1917fe25e474789291826141c5ed8f3715ea3e147838ca917f2088c25c8bd494332f6c0758eef17fe3a3c50c8bdb15ee25e47148af516aa3e1459c8737186e36046b34eef91aa2ffc5ed86f31dde28545e38bff0de62f6c46a8eef134228525e3c01b02ba2fe250ac1fb143228545e3863517f6) (ReplayFast.packedGroup 1 0x2f6c7a78bdb135e33d450c8bc71ddd33d67478cf49ddf3a3c7778bff125225e457a8c851672))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040080005000000000020480000020000400400420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040080005000000000020480000020000400400420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  exact peel_all [8,29,34,46,58,77,103,106,113,156,158,175,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b38,b51,b53,b56,b78,b79,b87,b93,b102,b117,b120,b121]) rfl
