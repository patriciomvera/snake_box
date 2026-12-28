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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66524279136309)) (leaf 98416693764227)) (.fork (leaf 42334217707533) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 118207768879239)) (leaf 57731273269289)) (.fork (leaf 16079734143533146123) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 990414902064898750246649167888)) (leaf 4473241)) (.fork (leaf 112707257344069) (leaf 4276531))) (.fork (.fork (leaf 4571523) (leaf 136904835915977)) (.fork (leaf 4309265) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 105014032031887)) (leaf 136904298930377)) (.fork (leaf 4571529) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 103916265447477)) (leaf 4522389)) (.fork (leaf 1223161534459014884902752075886) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 443777786579)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4325697) (leaf 4456937))) (.fork (.fork (leaf 66527500754985) (leaf 88521357615255)) (.fork (leaf 58186665) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4325753)) (leaf 4440573)) (.fork (leaf 461496689413) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 54696447) (leaf 1188490447982663666200514658400)) (leaf 87421577486363)) (.fork (leaf 935920755438411884356153589818) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53025075)) (leaf 4210959)) (.fork (leaf 693292364427837485998026178580) (leaf 4243757))) (.fork (.fork (leaf 49796268086) (leaf 4309291)) (.fork (leaf 122606352326811) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4342041)) (leaf 121510330736837)) (.fork (leaf 137997233119323) (leaf 466194883345))) (.fork (.fork (leaf 54352341) (leaf 812149115899509319876720771140)) (.fork (leaf 635) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4465183)) (leaf 53332287332425)) (.fork (leaf 123709622509721) (leaf 43354087511))) (.fork (.fork (leaf 7194383321030331514884) (leaf 66528440164439)) (.fork (leaf 99509627953173) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4243741)) (leaf 56171187)) (.fork (leaf 21441483431939) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 89619258433539)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 97318390292525)) (leaf 114912858317001)) (.fork (leaf 45636067449) (leaf 4342033))) (.fork (.fork (leaf 4424185) (leaf 68725718491165)) (.fork (leaf 55401045) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 673482905652448238364382052364)) (leaf 4276521)) (.fork (leaf 575) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 55531042086981)) (leaf 4391281)) (.fork (leaf 141302345244833) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 66524279119897)) (leaf 452368769771)) (.fork (leaf 118208171548823) (leaf 125906229502117))) (.fork (.fork (leaf 67626206978075) (leaf 1010224360840251973481186525208)) (.fork (leaf 645) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 42334217674757)) (leaf 140202833862815)) (.fork (leaf 100617059377319) (leaf 4227345))) (.fork (.fork (.fork (leaf 51809779796) (leaf 85218258296859)) (leaf 4301323)) (.fork (leaf 4555201) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 128107668906183)) (leaf 4596271)) (.fork (leaf 69827109511271) (leaf 4334095))) (.fork (.fork (leaf 66526426882073) (leaf 452771472107)) (.fork (leaf 139100905971885) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 123708011454617)) (leaf 53330676293649)) (.fork (leaf 70926889607261) (leaf 139105066262651))) (.fork (.fork (leaf 106115288719541) (leaf 4506063)) (.fork (leaf 106114751783085) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 737863646672391243276268879882)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1188499817268455153417153937504) (leaf 47782756376))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53746059)) (.fork (leaf 1247920940039705215139034103928) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 123705863954585)) (leaf 911196408632676376074215096368)) (.fork (leaf 53205321) (leaf 58384695))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 66528305913909)) (leaf 123710025162911)) (.fork (leaf 53959077) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1247920940039705221737177874552)) (leaf 124802288115811)) (.fork (leaf 141304358969569) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 55530505183301) (leaf 85221614641283)) (.fork (leaf 732911281978543928618877485064) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 16084304263614980227)) (leaf 120407194820635)) (.fork (leaf 136905641205941) (leaf 4407751))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 112705378295877)) (leaf 110510650499207)) (.fork (leaf 101716973658265) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4555261)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 54319569))) (.fork (.fork (leaf 140202833862871) (leaf 141304358969537)) (.fork (leaf 54494462076) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4292989)) (leaf 1005271996146377638875499642902)) (.fork (leaf 113811198697607) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 127005338427527)) (leaf 792339655980340863884071403552)) (.fork (leaf 130) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 88521357615247)) (leaf 53332689952847)) (.fork (leaf 31339638497305) (leaf 41743278143))) (.fork (.fork (leaf 40132468775) (leaf 4538835)) (.fork (leaf 35737416605737) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 44535522664463)) (leaf 454248047345)) (.fork (leaf 44) (leaf 55530236715013))) (.fork (.fork (leaf 476933612333) (leaf 106115691372703)) (.fork (leaf 121509793341517) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 47380054034)) (leaf 871577492225609516479488393296)) (.fork (leaf 4260169) (leaf 51132995575837))) (.fork (.fork (leaf 4276601) (leaf 55777923)) (.fork (leaf 46732801122309) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 46574649350)) (leaf 443509318355)) (.fork (leaf 123709622509781) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 56515293)) (leaf 89620063739907)) (.fork (leaf 4424129) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 23641312026627)) (leaf 66526426882133)) (.fork (leaf 58022805) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571561) (leaf 1109271653573446052925511303232)) (.fork (leaf 434515632827) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 127005338443943)) (leaf 130304007577645)) (.fork (leaf 99515801968661) (leaf 57826173))) (.fork (.fork (.fork (leaf 56367819) (leaf 841863304062557166928214392852)) (leaf 1064700371882249584611865968782)) (.fork (leaf 66527500755017) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 69827109511223)) (leaf 91819355463811)) (.fork (leaf 121509793800269) (leaf 66527500509225))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 96217938927759)) (.fork (leaf 4506061) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53221707)) (leaf 123705863954577)) (.fork (leaf 4473239) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 42145980485) (leaf 657)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 106115557138605)) (leaf 990414901474535384244131266576)) (.fork (leaf 4374813) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 44964896879) (leaf 53002939)) (.fork (leaf 54303183) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 34636696870927)) (leaf 851768033450251791294591041608)) (.fork (leaf 14844279480323) (leaf 70925010083873))) (.fork (.fork (leaf 53926305) (leaf 141304358985919)) (.fork (leaf 80823433846787) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1158785629363652716749034913876)) (leaf 74225826193411)) (.fork (leaf 58399683) (leaf 226))) (.fork (.fork (leaf 51407077454) (leaf 136903761928345)) (.fork (leaf 4440531) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 970595771292620742025836265480)) (leaf 965653078595662189055595044870)) (.fork (leaf 623) (leaf 4358465))) (.fork (.fork (.fork (leaf 42817151055) (leaf 110512261243017)) (leaf 1084509830362490931463398277174)) (.fork (leaf 655) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358443)) (leaf 673482905652376172523805573128)) (.fork (leaf 4374789) (leaf 89619526868995))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 668530539777937239348428750854)) (.fork (leaf 792339658304644129070137081888) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 851768033450251791294591041560)) (leaf 4325661)) (.fork (leaf 55528894341157) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 138003542139035)) (leaf 24740957888517)) (.fork (leaf 4432411) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 58039191)) (leaf 95115071070253)) (.fork (leaf 123709085556881) (leaf 56335047))) (.fork (.fork (leaf 55614063) (leaf 1064700371882245078263190896686)) (.fork (leaf 141304358985975) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4440571)) (leaf 69827243532351)) (.fork (leaf 106115691372719) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 732911281978543932467369508872)) (leaf 125909315919971)) (.fork (leaf 4424105) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4260209)) (leaf 653)) (.fork (leaf 53823291506) (leaf 55417431))) (.fork (.fork (leaf 4538769) (leaf 172)) (.fork (leaf 66526426767385) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904835915945)) (leaf 47833655336967)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456897))) (.fork (.fork (leaf 62127843418129) (leaf 56351433)) (.fork (leaf 123710025162959) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 464584073995)) (leaf 56138415)) (.fork (leaf 18143888236565) (leaf 66528440148023))) (.fork (.fork (leaf 54663675) (leaf 4235779)) (.fork (leaf 4587977) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 14844950634499)) (leaf 45501833335)) (.fork (leaf 141304224751841) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1129071441495734758279226654792)) (leaf 67626341195803)) (.fork (leaf 56908557) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 48934106112023)) (leaf 62128917192777)) (.fork (leaf 443643552467) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384741) (leaf 99513654550581)) (.fork (leaf 4522421) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 445120127705)) (leaf 58384685)) (.fork (leaf 4530727) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4588009) (leaf 95115071037483)) (leaf 57269049)) (.fork (leaf 1059748007188411278803332268172) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53762445)) (leaf 599)) (.fork (leaf 110511187435657) (leaf 4260121))) (.fork (.fork (leaf 107211712913411) (leaf 4342113)) (.fork (leaf 53778831) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 767577834835439091427274276902)) (leaf 439079592649)) (.fork (leaf 141304358985951) (leaf 133))) (.fork (.fork (.fork (leaf 55450203) (leaf 106115288703129)) (leaf 72018749874179)) (.fork (leaf 4473315) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1208304440598833875863278780520)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 57252663))) (.fork (.fork (leaf 136901614280873) (leaf 5021748)) (.fork (leaf 5014110) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 99509359386645)) (leaf 122608365592731)) (.fork (leaf 61029808365639) (leaf 4456873))) (.fork (.fork (leaf 43756789853) (leaf 96218610196615)) (.fork (leaf 1267728283084202655529647472768) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 58384705)) (leaf 140204444672231)) (.fork (leaf 62127843385361) (leaf 4243755))) (.fork (.fork (leaf 4243837) (leaf 68725987057741)) (.fork (leaf 98) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 119311307448473)) (leaf 4309253)) (.fork (leaf 4358513) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 99517815234611)) (leaf 53582199)) (.fork (leaf 99517816021045) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 58384737)) (leaf 1188499817268446144018875940960)) (.fork (leaf 68727060930605) (leaf 139104127590573))) (.fork (.fork (leaf 450892194535) (leaf 136905641074869)) (.fork (leaf 940910596906454227163330347068) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4424089)) (leaf 4260161)) (.fork (leaf 57662313) (leaf 55990941))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 47832447000599)) (leaf 35736342700049)) (.fork (leaf 665) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 66528037642313)) (leaf 4555235)) (.fork (leaf 1158785629363652716749034520660) (leaf 62127843418185))) (.fork (.fork (leaf 53565813) (leaf 62129722466349)) (.fork (leaf 457066963705) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4555237)) (leaf 639)) (.fork (leaf 4489679) (leaf 4571545))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53332287348761)) (leaf 54680061)) (.fork (leaf 140204713140347) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53332287234073)) (leaf 1030033819615609697566438064160)) (.fork (leaf 439213826761) (leaf 53188935))) (.fork (.fork (leaf 4407791) (leaf 61029808365607)) (.fork (leaf 812149115899509316028228730888) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 85221748859011)) (leaf 110512261111943)) (.fork (leaf 95115071037453) (leaf 4424081))) (.fork (.fork (leaf 70927023808577) (leaf 113811198828687)) (.fork (leaf 4538783) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 125909316690019)) (leaf 69823350956087)) (.fork (leaf 53331750035473) (leaf 99513654517813))) (.fork (.fork (leaf 72022507954179) (leaf 66524279119913)) (.fork (leaf 4210987) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4227369)) (leaf 58006419)) (.fork (leaf 4473321) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4227393) (leaf 140200551833759)) (leaf 1129071441495734758279361364040)) (.fork (leaf 46734143692805) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 5021876)) (leaf 85214231765019)) (.fork (leaf 53332690018391) (leaf 58384657))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 990414902064898750246649135120)) (.fork (leaf 114912724033613) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53332287348821)) (leaf 1158785629363639204299945443412)) (.fork (leaf 990414902064898750246514917392) (leaf 134702322065461))) (.fork (.fork (leaf 106115691307167) (leaf 35737416605713)) (.fork (leaf 455456154355) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53332555702301)) (leaf 112707257376845)) (.fork (leaf 4407711) (leaf 55810695))) (.fork (.fork (leaf 56548065) (leaf 124805778268291)) (.fork (leaf 57645927) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 130306155323469)) (leaf 53332555767885)) (.fork (leaf 4522423) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53975463)) (leaf 56630151028807)) (.fork (leaf 4276533) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 46173003905)) (leaf 95111044505643)) (.fork (leaf 464449839883) (leaf 4587991))) (.fork (.fork (leaf 4424109) (leaf 4227441)) (.fork (leaf 53331750395977) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1109271653573455062323789299776)) (leaf 123709622509769)) (.fork (leaf 53008689) (leaf 470624609051))) (.fork (.fork (leaf 123708011454609) (leaf 4325657)) (.fork (leaf 4391241) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 62129454243913)) (leaf 4473301)) (.fork (leaf 70927023611969) (leaf 65428391780451))) (.fork (.fork (leaf 4473237) (leaf 4473289)) (.fork (leaf 57731273482279) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 140202833862863)) (leaf 139103322218701)) (.fork (leaf 866625127531762202371785605150) (leaf 47245819920))) (.fork (.fork (.fork (leaf 455724622579) (leaf 633)) (leaf 455590388467)) (.fork (leaf 136901614297269) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 55040553)) (leaf 461765157637)) (.fork (leaf 57105189) (leaf 136904298930389))) (.fork (.fork (leaf 112707257344075) (leaf 55827081)) (.fork (leaf 80814775779332) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 21442020302851)) (leaf 955748349207967563039883952259)) (.fork (leaf 53795217) (leaf 478410187567))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 585)) (leaf 55433817)) (.fork (leaf 48934106505241) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 124806046703747)) (leaf 250)) (.fork (leaf 4358441) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 118208171532423) (leaf 467805692693)) (.fork (leaf 4301323) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 72019286745091)) (leaf 4587989)) (.fork (leaf 673482905652448238364382035976) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4260137) (leaf 54499815)) (leaf 463241732871)) (.fork (leaf 4497955) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 35736342732825)) (leaf 101717107974313)) (.fork (leaf 127007083520135) (leaf 4440549))) (.fork (.fork (leaf 4506083) (leaf 1247920940039705221737177612408)) (.fork (leaf 1064700371365736244199323451438) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 15971647750865510403)) (leaf 51944013910)) (.fork (leaf 1247920940039705221736103870584) (leaf 47830433718279))) (.fork (.fork (leaf 4587983) (leaf 4506089)) (.fork (leaf 35737953558581) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4506057)) (leaf 70926889394241)) (.fork (leaf 76425118900227) (leaf 29140078338053))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4522493)) (.fork (leaf 4497955) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 87421577420827)) (leaf 4260193)) (.fork (leaf 1064685864255900868649226977326) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 51129505521691)) (leaf 106114751766697)) (.fork (leaf 83022322917507) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 97318389293101)) (leaf 931005867666333555936184696888)) (.fork (leaf 113809185431687) (leaf 734096635537178628))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 38655893521)) (.fork (leaf 24740152582149) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4260159)) (leaf 114912724066449)) (.fork (leaf 99509896388629) (leaf 44025258081))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4456849)) (leaf 122606218076311)) (.fork (leaf 473846227747) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 140202699514015)) (leaf 103915996749877)) (.fork (leaf 631) (leaf 141304358985967))) (.fork (.fork (leaf 123709622493337) (leaf 460288582399)) (.fork (leaf 4505993) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 625)) (leaf 114912455172233)) (.fork (leaf 58203051) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4588005) (leaf 136904835899561)) (leaf 58384669)) (.fork (leaf 55530505150469) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 812149115899509319876720754696)) (leaf 56892171)) (.fork (leaf 53332555767837) (leaf 87421577519247))) (.fork (.fork (leaf 70926889525313) (leaf 14844413698051)) (.fork (leaf 124801482793059) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 577)) (leaf 822024830477183337389646970892)) (.fork (leaf 117111747322053) (leaf 4522489))) (.fork (.fork (leaf 70925010280529) (leaf 62128917192781)) (.fork (leaf 4342105) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 137997098901595)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 54893079))) (.fork (.fork (leaf 4292909) (leaf 61028197523471)) (.fork (leaf 58384717) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 97318390276241)) (leaf 57088803)) (.fork (leaf 53330676293661) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 53598585) (leaf 4276569)) (leaf 970605442699177659059233914888)) (.fork (leaf 4211023) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1049843277800703140339202981928)) (leaf 4358463)) (.fork (leaf 4407767) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 827006209390692394298373619726)) (.fork (leaf 72019286728707) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53332287299657)) (leaf 46843117578)) (.fork (leaf 106113677861009) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4407727) (leaf 56924943)) (leaf 435857973953)) (.fork (leaf 871577492225609516479488393248) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 693292363247137775041065943048)) (leaf 61029942616163)) (.fork (leaf 4588027) (leaf 4456911))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4456919)) (.fork (leaf 4407703) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 43435608825863)) (leaf 1084509830362490931464203714614)) (.fork (leaf 444985893593) (leaf 4276553))) (.fork (.fork (.fork (leaf 4374829) (leaf 7129)) (leaf 4522465)) (.fork (leaf 4555177) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1064700371882249584611597336622)) (leaf 134705544077493)) (.fork (leaf 128106594902153) (leaf 84122371432583))) (.fork (.fork (leaf 112706183635021) (leaf 125907840344261)) (.fork (leaf 68726792233005) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 649)) (leaf 629)) (.fork (leaf 140204578660475) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 48934106603593) (leaf 4211007)) (.fork (leaf 68727329169461) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4374849)) (leaf 671)) (.fork (leaf 4538777) (leaf 38521659407))) (.fork (.fork (leaf 58384665) (leaf 43085619283)) (.fork (leaf 54876693) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4538849)) (leaf 1143928535060736335292688089166)) (.fork (leaf 812149115309177476872504115208) (leaf 53401953))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4260113)) (leaf 4227357)) (.fork (leaf 48856629288) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4440501)) (leaf 70927023743073)) (.fork (leaf 4235779) (leaf 4260217))) (.fork (.fork (leaf 95111044505613) (leaf 127008828055651)) (.fork (leaf 35736342732817) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 58219437)) (leaf 4522491)) (.fork (leaf 127008828317795) (leaf 39192829977))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4473257)) (leaf 141304224751809)) (.fork (leaf 52883652708) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 57629541)) (leaf 911196409186092209084383756336)) (.fork (leaf 68727597867061) (leaf 54628696190))) (.fork (.fork (leaf 130307497500845) (leaf 62128917192783)) (.fork (leaf 66528440279095) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53328528744465)) (leaf 106114751766673)) (.fork (leaf 457201197817) (leaf 54483429))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 33538661785629)) (leaf 4268551)) (.fork (leaf 593) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4366867)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 26941055115281))) (.fork (.fork (leaf 44535523156041) (leaf 18143888220177)) (.fork (leaf 4407759) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56875785)) (leaf 141304224555201)) (.fork (leaf 1079557465668652625655670014100) (leaf 64328208916533))) (.fork (.fork (leaf 139104664330421) (leaf 70927023808625)) (.fork (leaf 1129071441495703231432567619656) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 70927023824991)) (leaf 4440493)) (.fork (leaf 53332287348809) (leaf 124808731320451))) (.fork (.fork (leaf 47834058006599) (leaf 4440451)) (.fork (leaf 124808194449539) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 438945358537)) (leaf 52822711)) (.fork (leaf 92918464454791) (leaf 4374825))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 437468783299)) (leaf 31339772813337)) (.fork (leaf 112711552868493) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 137996964618331)) (leaf 140200686117039)) (.fork (leaf 66526426865689) (leaf 51129237069837))) (.fork (.fork (leaf 48453926946) (leaf 43488321625)) (.fork (leaf 54532587) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 62126769446957)) (leaf 136904835801289)) (.fork (leaf 4587981) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 57285435) (leaf 109410601984131)) (leaf 41877512257)) (.fork (leaf 70926889525345) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4268551)) (leaf 4325755)) (.fork (leaf 137997098901619) (leaf 5014111))) (.fork (.fork (leaf 31339772813353) (leaf 66526963769417)) (.fork (leaf 62129453998121) (leaf 65427989127267))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4358445)) (leaf 693292364427837485998026178568)) (.fork (leaf 70927023349823) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 58384681) (leaf 931005867666333557036501762104)) (leaf 46440415236)) (.fork (leaf 58384761) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 112707257475149)) (leaf 53942691)) (.fork (leaf 641) (leaf 24740957921293))) (.fork (.fork (leaf 134702591025205) (leaf 742796666782183246296282071052)) (.fork (leaf 141304358772929) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 457335431929)) (leaf 87421443301511)) (.fork (leaf 58384725) (leaf 4243813))) (.fork (.fork (leaf 100616656707719) (leaf 673482905652448238364382052360)) (.fork (leaf 437603017411) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 29139004465157)) (leaf 136901614280857)) (.fork (leaf 69826572574823) (leaf 139104933028021))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 693292364427729395758477246472)) (.fork (leaf 464718308107) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127008827564131)) (leaf 87420906365063)) (.fork (leaf 62125695672361) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4292893) (leaf 4309321)) (leaf 136903762026697)) (.fork (leaf 30238247673863) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 125908377215173)) (leaf 58383297)) (.fork (leaf 124805644050563) (leaf 4456929))) (.fork (.fork (leaf 122) (leaf 4538755)) (.fork (leaf 615) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53331750395921)) (leaf 72022507970563)) (.fork (leaf 464852542219) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 4456857) (leaf 140204577906811)) (leaf 39033669476355)) (.fork (leaf 4424149) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4440525)) (leaf 123709890928845)) (.fork (leaf 437334549187) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 681)) (.fork (leaf 29140078370853) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 92919001325703)) (leaf 4530727)) (.fork (leaf 4276505) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 871577492225609516479219892256)) (leaf 4407803)) (.fork (leaf 4506001) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1010224360840251973481320742936)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 12645390409731))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 139103053717709)) (.fork (leaf 96217938911367) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4563499)) (leaf 39035280089091)) (.fork (leaf 50601672770) (leaf 58384765))) (.fork (.fork (leaf 94018647187587) (leaf 476799378221)) (.fork (leaf 123709622493385) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 141304224768237)) (leaf 473980461859)) (.fork (leaf 100617059360903) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4276503) (leaf 99513654485043)) (.fork (leaf 95111849811981) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 107212249784323)) (leaf 66526426865737)) (.fork (leaf 105014032031895) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 470893077275) (leaf 119311441666201)) (leaf 106113677910169)) (.fork (leaf 583) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 72018481422339)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 463107498759))) (.fork (.fork (leaf 4374827) (leaf 123705863905425)) (.fork (leaf 56631493189671) (leaf 119311441666247))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 461630923525)) (leaf 4588001)) (.fork (leaf 68725718556701) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4489665)) (leaf 121510062301261)) (.fork (leaf 123710025212113) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 643)) (leaf 4571537)) (.fork (leaf 52212482138) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 88521357598865) (leaf 1208304440598833875863278518376)) (.fork (leaf 668530540958600925356459376646) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 454113813233)) (leaf 35737953542169)) (.fork (leaf 44535388905489) (leaf 56498907))) (.fork (.fork (.fork (leaf 4325757) (leaf 70926889590881)) (leaf 732911280207620468745741565960)) (.fork (leaf 95111849844781) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4473303)) (leaf 99513654485013)) (.fork (leaf 123709890896077) (leaf 53328528777233))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 117110136316053)) (.fork (leaf 1010224360840251973481320841240) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 139104664461493)) (leaf 436126442177)) (.fork (leaf 4522451) (leaf 451160662759))) (.fork (.fork (leaf 128108608430249) (leaf 54335955)) (.fork (leaf 57449295) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 54843921)) (leaf 54122937)) (.fork (leaf 105015642808479) (leaf 4505987))) (.fork (.fork (leaf 130303739125805) (leaf 140202699579551)) (.fork (leaf 137997233119347) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 12 3 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 123709085556937)) (leaf 4555181)) (.fork (leaf 1010214688548219814063071363096) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4563499) (leaf 1105924)) (leaf 139104127393965)) (.fork (leaf 55073325) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 34638307581975)) (leaf 55958169)) (.fork (leaf 4489725) (leaf 95119232573485))) (.fork (.fork (leaf 4571585) (leaf 55024167)) (.fork (leaf 4309361) (leaf 62129856716879))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70927023808609)) (leaf 4358525)) (.fork (leaf 4292907) (leaf 91818415939715))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 119311441764553)) (.fork (leaf 4391263) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 99509896421429)) (leaf 4227333)) (.fork (leaf 4506031) (leaf 4473271))) (.fork (.fork (leaf 4374801) (leaf 475322802985)) (.fork (leaf 68725718556749) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 67627817787491)) (leaf 4456961)) (.fork (leaf 647) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 473711993635)) (leaf 4506085)) (.fork (leaf 138003407855771) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 113810124972175)) (leaf 4456953)) (.fork (leaf 29138736029701) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4440533) (leaf 112705109794829)) (.fork (leaf 99517413531813) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 46734412161093)) (leaf 66527500640329)) (.fork (leaf 911196409186092210184164016208) (leaf 97318524526737))) (.fork (.fork (leaf 99513654485029) (leaf 15976151900248694787)) (.fork (leaf 56531679) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 135805726941411)) (leaf 69827243728959)) (.fork (leaf 85214097530891) (leaf 50467438656))) (.fork (.fork (leaf 453979579121) (leaf 56711925)) (.fork (leaf 134705812644067) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c5714b4d95c219745714b4b95c20c445714b498f462b8a5a3cae3095e2b825a2cae302fe2b825a1cae310ea2b825a0cae30b2a2b8259fcae304a62b8259ecae30dda2b8259dcae107c22b8a59ccae301562b8259bcae311be2b8259acae30bee2b82599cae3121a2b82598cae3048a09a2597cae30dc609a24d8c9b115c52cb6571825915c12cae1f48ae2965302cc5714b2791ce2b8a592c60115c52c8e15f8ae296431d345714b1f8c6a06ba58ec5e9093e139436282210fce04c43c9880d079a019a58dcaed02152c6639a89e304ed2c5e570876706921ec42e88b1580222c4e191848095ab2b54568892b005213dc14c82a5046605a43218ada95cb1c6457189d713a62b92587c4a711aa14344838ade96231fec2ff84b3161a14441ee8b1115a224ac56a8a9f046605a457f8643059e2b6c1f382a5062a13dc126810f028e2c3a588c29906a627841524b0f8b862c0a586ca9f0aaa2c12585c23f0dc22a4c54b87e096132a8435a80e116052c1e2aa8aa1160b1c44581c9df06b52c064b1896912da25bc3494aff95a224ac5088a0d046605a43218ad895fb21cc2c9825c95f7228457d895d12be2064225806f080d2bee56787d501b61c2c037881912ca112a573c99b094e23542868ae695eb17c40e68af98ed208244508af715f2257c4b28af495f32be413e86ad0ed20b5c10488e900de28bc2254af981b6101c3ea8acf12ba20645138a29089623a42dc82d70d592bde4b0896715eb247c567881915e71c2c3ea4af185320d4c1ee4aef92c625a4349818695db0f5418480ef0d92248c29680b9110603543e44aeb92c625a448f8acf1032015c3ea870b15d30e642254ae795be295c483844b041201ba572c20b00b12b8644e8ae095c716d4570c6c707692b7e52a899911d12b761e48a090db52b6e5058a0f15b30f2455b86da95af27841524ad5918a2b4e42d8ad192560be2567c6350a4d2b363c484c2959715e42614ac9846a130a563c6d309852b161e284c2958700b42614ac191ee130a55fc60d09852af60f884c29577130c13581969573130c3de8196956f130c1968196956b147c2d24ab383b61692558c68d0b492abe01a86f8955b23fc37c4aab87fe1be2554c0d10df12a9e33586f8954b1be42cd83f495471be412d83f495431be405b83f4953f1be447683f4953b1be43a883f49537130c19f80c29533130c4a280c2952f1be437d8328952b1be41fd832895271be4066832895231be43e28328951f22e42d24a8d88761692545c80b0b492a2628985a4950f19fc2d24a8586e21692541c0450b492a061aa85a494ff169422c826894fb1694094826894f716940f7826894f3169434f826894ef1694448826894eb0ca404986f894e70ca446186f894e30ca42ee86f894df0ca414b86f894db11d40614a6b828a030a534c8410185299e2a980c294cb083c0614a638d66030a530c3a10185297e03b80c294bb22a40614a5b8b82030a52cc0c308921eea52bc0c310261eea52ac0c30a421eea529c0c30e020ca2528c0c308020ca2527c0c301a60ca2526c0c30f9a0ca2525c3070b49292619481770185291e194886d0185291619485890185290e26c83289483251c1944a3f8cbe0ca251ec313065128ee3d2832894730ca408a8000946f0ca44078000946b0ca428c800094670ca40ea800094630ca43428000945f0ca41bc8000945b0ca4025800094570ca4488800094530ca43128000944f0ca41718000944b10940cb4a2381f6065a510c4ff032d287e47d8196943b18440cb4a1b84e2065a50cc19712ae130a50bc1970ce2130a50ac321032d284e0cb8887098528460cb82610985283e0cb83ef098528360cb88f30985282e0cb82c7098528260cb87570985281e0cb876b07e928160cb814307e9280e0cb883f07e928061d5826893ff020413449fd8b9a09a24fdc28d04d127e638e826893ef0e3c1fa49f58b5a0fd24f9c27507e927c637e83f493df0ff41fa49ed819e0fd24f5c7c707e927a626583f493cf0fd440b86f893cb0fd429286f893c70fd43bc86f893c30fd424486f893bf0fd41d986f893bb065c08887ba93b7065c28a87ba93b3065c0e887ba93af24ec13449d5829e09a24e9c84704d127462ae8268939f085c13449cd8d7609a24e5c3a904d1272613488930b49271e2d38268938b09a413685a4938709a41fb85a4938309a406385a4937f09a426285a4937b09a40cd85a4937709a419785a4937309a400385a4936f09a44aa85a4936b09a425e85a4936709a405d85a493630f5c13449af90f21eea4d6c0ad0f7526ae34387ba9353244c3dd49a78c4e1eea4d2c2e50f75268e3dd807f018526863dd871b0185267e3dd80e9018526763dd89310185266e3dd82ff018526663dd878d0185265e3dd849d018526563dd81190001264e3dd88150001264609b8268931f20c4134498d8a8a09a24c5c20104d126263538268930f0e4c1344985800222643dd4983800216cc3dd4981800209e43dd497f88ee00024bec149000125ee421800092f3155c0004977842200024bac6b7000125ce00087f1065125c600084f9065125be000802b065125b6000860b065125ae0008759065125a600084570651259e00088230651259600085350651258e00081ed06512586000838b0651257e000806306512576000888f0651) (q (ReplayFast.packedGroup 6 0xa62651c74b194621ea62ccc8318b1339e5b7895899cb10741e085770f0a2b72671c8090e8222da670c6c501d5337e14d8009142933763ed84b299b32a3c66c4cdb8ec61cda66ccbc30a1e1eb266bca9115261a2266accbd07ba14443fd4adb84662b445f48ada98a716ac6294b039542313c5814cd397a62562668c4b1033d333e23486fe999b2c342594ca18c263282665cbe30d9d33262b2871f03f131fe63f87fa998f123460f8598998b1f2438184ba998702741e48ad10bbd2b5e1b788db127e2b5a629cba90c9630fa650c57b1865328e58487fb194628245058cbd19420f74167851118a5330658384b299471d2c43d8b09092e27846518bef059e314e5838c5299432aec36d82a50ff61e1433e83c1194132fe20e86db0f0a0f0265ec49704660a641a982a49953102c654855499772fbc2aa840b062a17fc1f384b3059e1f6c65186b4989713446254c49831a312256acad5002d2c3e1158b0e98eb31d412b4c4f989e170a56cc49715b132e646d893f054932966528914996f09dc65ac5030d4932ce5d28ab5175e1fd4611829f19630c8c27e4caf8ee632b621b800298d719342208c6a943f2f743288a1f036d32ae4d989971762257c4ae83cf11e21e5429d86f499530a943fd835318fd329e64c8c66994b0f94620888a99472ae41e482a50ff615dc33e8ca1883a24fc46d4c9f8f260f3264ec0af1937047c1954c9997a22a6a64bc3230bf9320e5078ab915760f2436d8c830ff5325624b83c10aee1e1456d4c93883a2b661e085770f0a2b62648c2550bc530fe5bf8c3e97972f2c3454c8f864622ba5f7cbef054932365f782a498b331641524c8b89061042644c72d0d2d321e3268c6a990b09544714c8397d214442bb83dd083a1962640c67d0d6931fe1ee8510984b30944414c7d974a1fd257bcb7d15ed31ee1a2828a98f3048402e885498ef239448c4c7592962b561418c4f828e313c56a824c98cf027c3c98c670fcd31ce32686dc98bf317c2b74c718c9a0dfc637c565082131b658287ab006531ae11d806698d30d4c569809c98cf1594427841102621934631823b04e6019a632c4b10c59318e47c8ae30c1d3186379875298bf01743e481210e0612ec1f54c5d87d6048402e4c5b868a052a62ccab907922bc63fd8ad115e2144254dca53152e2a6c0ce4c5781c221ea62ac6c9017214b44914c5389662392628c7110965313e08787fa989b06f45404c3f80d2245461f86a29897167c624c8ef03ca18ec1dc8b0e988f247c40c4c458262019c42783cd18871f9c3c94c41896206624f7c92513de14ba61fc72d057530f65be81929877047c07c4c39844a30de3e481a10e061eca616cc2d12ba20642038ae708321b24491852d0172220c06a87c8986b285c1c64c338fae26fc13f4c3196fe2a8454f83190cca0adc470874309f62dcc5228a49150130be2608a3f04c930b656787d501b62b9c20c86c9124614b405c888301aa1f22615caf511d130a636487c91246035429688830171309e513844a984b03543e44c019802256a611cbd304e620345bc812c984327445d9839b0445307e198811f10352bde5cf87b695d325ac5748af695bf0d9c56f4c0f97862a1c0868c0e983b15d43db4c1b945a28cc57d4c1990ee0692604ca4b058a305c6048880982f292c55a8403058a1cf260acb27137226444eb853300c203b40eb870f163d304e191895a98231cb446b4c0f82ba1eb2606c3450775302e43b83309813235c3968952980f12c42674c058e5a06fa601c5fd18030c8c0084bff866e10dc0054bfd92b62fee191894e97f323542864af5920e0822587c4ef161e1fa40bc8af4961f2c3c0c3820917ef28ac5188afa960b15545824bf587920a945688bf385320d4a5f8cbe90db52fbe119829906a60f7428887fa97db10742bb83c897d7071404f87930fce1b1448c88e509661554586840b062a0f9c1bf85650822193436e810313c609da5f4c92b0c852b46568816895a72b4c04a4af9900e2be25f3c08b11792f962eb829097c71c8420a4be189d606e25efc34d00492f7649c865297b70c143cd4bd9894a05d25ebc86b0b0d2f5611f86e097a70f440524bd1919e17aa5e7c2a70e712f36216810497970d8401c4bc99206185a5e3c2d30ec92f162358138978720cc2a34bc1840a1aa25dfc39700d92ef606c87d0977713540d44bb9867600525dbc9430cb52ed618787a0976721cc2c94bb184a21baa570c4ab15c12ebe0bd8ae0975b21bc5704bab8b1a2b825d4c24915c12e9e3738ae0974b2b841d885a4951f2a3c5704ba389ce2b825d0c1b515c12e7e1a48ae0973b00845704b9b926a2b825ccc64f15c12e5e1818ae0972b1e5c5704b9389462b825c8c17115c12e3e13d8ae095c72b843828ae2971b2b8406b8ae297172b842698ae297132b840d38ae2970f2b8419c8ae2970b2b840098ae297072b844a08ae297032b841868ae296ff2b8436885a496fb2b841df85a496f718d40354b798b5e2b825bbc63510092dd631a850a96e718d4221832896e319ec5714b6f86d62b8a5b6c03f15c52dae4848ae296d3187c5714b6785b62b8a5b2cae3004e09a24ebc9d715c52d8e571865504d12d864688ae296bf17b45714b5d85522b8a5adc73b15c52d662178ae296af041c5714b5590022b8a5a9c50715c52d460e38ae2969f) (ReplayFast.packedGroup 6 0x349c13b4cbd8cb232f420e4a33946632d45674a3394662bd413b4acf959e289c6164acf9462061a579caf3159d25b64b7810b07aa0c2414a8aee92df25bc4b4c96312d225b41c14af592c625a402b4ad995b22bd44b9895f1a792b664b58aeb11d134f648f8afa9a4f28e46934aeb95d634f40618849065134f669e87bb0f22030a69ec00110c60ca2575caeb1a7a00042bf83289a7b1eec18080c295d7030c0a9832892df25b44b78d3d15d52bbe4b6896f15dd2c265f2826295d3306c1048a371466186c483883915d223a2573ca2d1a722b9c51c8419030d328e5b582870925351e5ef88b495a72f0c2cc4ad7952a2a4c69fcbcd09e12bb65e98a971522044c5d5875c991b1c8c2ba8c00995327846544c01977a2df45d98c010f612fa62d8831e97df284c5088a0d17dd34265df88349a772edc10f49eb97ca124c4f5863e960b28e45808277160a040c5068a110dba34ec5838d090db62fa44f08c8c9a7734ec3264c4981aa3122699ca39160209dc5188a2b15f628d42818d330d4a1bfc5768a8d021634fc3014a9b97ca2d1c59d892697a32f443df8a9a9a2f23f468b4beb8d862e1c45b4b0d93c62c324ecc9dd13b227f425b8472940b241c2a54d2f903e34bc351872d0b560aec5204d4d918e1a844e34adf88a20f0c3a789a700b134d60398cd58a6211426a4c4510a621d3a69ecd3d1071353e5428a83150e272455d8a190ff6353c5188a831a92335469a831b15be353441c8ae89a9b28ac5188afb041228d4474890719aa2bb421a8a85024e353437f8abb133a0b3c50287fb160229d453889c90f9234cc06a809f18921e4c3f386c512322fac2888ad707ba27bc5698b4b16be2d445ae809d03421bc431980f3056a10ac05082b7109a06441318ae31a8d353e4f0899d1a9e0a941678ca312321b143f38793013e2c045158d231a660e4437f8b090cfa236c49f841d03662b626a3c8090ec60eba6a6ca83139234d418d8b5713dd335655d8cd514722c0413b86a50a06027c3c987e70d8a24645428d4d105e1bfc47284b31a1206cc5438a35146228ac57d8d491a7e351c3014cd5933a0b3a684cd09160d352608583d5061203bc6a68543150a2a0c3e48aed0e0620bc25d86ff07d6048402e885506362d5c4e4812713dd34264f08cf4940b1fec6a6854314722c0413b8a2b14622bec51a8a8515062a1c4e48abb17ce0a246a788f5064e19dc6a386030f9234fc381810b09760f5457683eb06121a94417812101de140c37f805d013e2d8c42a879306361f9c4ce8b570d8a0b3c02c891911ca12cc5838ad70a2226a41ee8ad3013a184c5028b671a11353e51c8b0104ee28ac5188afb146a26746518d4f1a922c1c4f08cd49a9312cc6518d4912321d3c36283c30fce11443c9809f14722c0413b85030d4a28ac6998d350dfe0c6c5ab89ee9a9f246430186c51a7e1f9c0858793013e140c3528aec9a8f2a1454189c911ea1ee40b28d49096627845838cf513f6351a6a6ca39160209dc5828103141a284c36e8cf50c9a2c1c69d4d49957628e458082771456267416788e512321b143f38793013e140c69986a50dfe34d46a4831a9a971b143f34adb9362079a502ccf5140628144938b5f16b60c6c37f882f1a692b4e56985df06a62b6c1524d4996c62d5c1cd80589a8f03744f484da98d331a41524d458c6a072a621c09f0d8a310a6a1cabb12d225c413b8187185a1a94281809f0f261f9c362891911ca26741674d41884e2cec2f34d1b977a346a69fc03b08de04f45748d3d86ce23a2586c55508160c5405881dd02b20a3c00f85830ffa1cd436e82770c9a2c3469dc411096615942ff837e97d723945f584b3105e2c1c61681869a73036c20387d5103225745674bef97de325667a8bf0960b28e45508b01160609dc18a81030dba1934208856506fe17fc1f384b3059e31645824cbd992a32f269bc6b1070134d658789230a5a02e444180d50f9134ce0e2882f185a061c51c8d2304ee34c628181fe98bb31742b74a4197922454520851c93df2ef44d889ee9a5f2dfc2d580689a5b27ec1a380dc9a572a3c5e187ac97e72a545488ab50b6e1cf257fca1315fe2fcc1524d29838a150a693ca2d185a061a584ca3916022c2413b887b06ba0af42f4862f093e021c2724d25951e2f0c086887c95bb017c59e877e95a32aec55c823315a22fa456e4d2398961f22690cc5b0cd9347e21b83369a3b01542ec8212980330043db4d1b8ece2bda68cc3f11712222268bc6cd081134565be87b71a27300457e4d119a02300c57e4c198662306457e4d0f976e03f2686cbd3152e2a446318921191332240df4d0b905e1bfa684cbe713f630d2683c2330bbd34160b787831115340e547859902361eb2680ca911526076267fc81f198d33f65d28403156a1fd267dca8f074e1ddc0c24cf982c2230267bcbc3151e1eb41a884b498e30c8c3da4b19859e31d40ee8159051e007c2c187fd16321b745888c7099eb2adc578c3c915e20a925e5c96312be2f2a679c34505b933c6542815d19b133be589894e998f2f0c547847b0806331a676ca8914aa295c0ae8cd90632253c15b83e30e86256c5b9857515ed31663fd851118b20f7263cc3eb18f20c6a66dcbbf19b533ae1a280a098b32aec62c4ce996f220342e84c5998b2282450586db054a2fa4641c3530466))) (q (q (ReplayFast.packedGroup 6 0x3a564f284370a7e35b2749c9e50e5a1a8c6b64e9193ca04cc6b64b0d8f92068458685b10cdd31263e48c4903412fa63e48b0d17d1318618d8c61070e123a587c31b161e02e42964cf999f2061a747c187052a0c22746c1870832129a641cc830549313e1ad80330e221eaa4b9c35b059e313c4b94d3186b600cc627866098a331441ad4c5798ae0d6a567c2cf08c62b3c472805095ab0b3c0198ad507cd322e167840b12e531de63b82ce95eb2bd415e82ce9a4704c40fc8d23109e03aa58ccb19044204c2654c1311952322a568cad10ba607e2670c1f919c2348a616c27700ce30b44338102989709dc37f8d31189531ce13b8c730205341e683809c98eb31d429184629d171a3c2314c9f80ce327c65a4c8199021fea744c03308161982667c0330fb61eaa4b4c969199d271e3588539138d2c7e358840d163d3a1e35887489d0b1ac41cf4e838d620102740c6b1122d39fe3588754969314c419e8b489cfb14c40718b1e9cf714c40f44e798a62242a73bc5310c5539d629882369ce714c40fb4abd823e1d6c55e4aa7823e13345534a81823e107c5404e71886e068c5534e6f886e03dc5404b73886e1bbc5b94e6d886e037a735c4370ac539a621b82de9ccf10dc1e94e65886e0f62731c323066a2a9a730c3230439397e19182389cbb02d409589c69acf02d415c8d669cb702d41428b1e9cb302d44754e57816a181a72ac0b503bd285645d87c11429394e45d8827138d30d645d845f1869394645d820c9c9f22ec3024e4d91760b0a725c4c90e562a02724c4c903022dca723c4c90e51391626482409c870d1429b8abc9b970d1416e8dca92e30d1438489709c830d140d64e3f868a032271ec3450c9138ee1a283ca9c7317941854e378bca15aa71ac5e5094138ce29d81f5186938c629d88111acd38be29d87dd163d38b63788243055938ae37883d508692be637888d515f1309e474860306ce04f2502c8e90c0628146134e298e5a209455e4e278e5a003c5534b8f8e5a226c5c74e258e5a13ec5404e238e5a17ec5b94e218e5a0fe270fc75f186938764148c349c3704bc61a4e198cee30d270bc0cb142938562638a149c270b245a44e1183e6271a707c455138d383608b8d669c1711146b34e098e8a359a703c51b1acd38162998d669c071c4c58f4e0189be2c7a6ffc061163d37f61658abc9bf7116c55e4df98f962a9a6fbc395171d37d63f98a809be70db46e54df18086372a6f7c59716e537b63c9809e9bd71f3c25d4de981de0c226f3c3d502152c3e4918b0e95e711bc5794de590722bce1cc8af298772ecc2fe83e3002210e425c4bd397a630ea688cbc91a2133fe5ee8cfe998f2f746634c09976630226aecbbd1ab934365ee8d0c99c72edc6714d5596d63552629cbc913ca2acc6294ca397ca328a674cbb719d1339e5e98ce69bc72f7402d4de197ba0bc25e6cbcd0835377e5e687269bbb2edc4654ddb976612e26eccbb31101375e5d9859c9bab2ecc3d84dd397be173a6e8cbd708f1373e5eb88449b9b2f5c0a64dcb93461db26e4cbb30ee9371e5dc84ac977f2efc2824dc5976e1cba6e1cbe5092537065e9845c9b7f2f9437b4dbd97a61d726ddcbd3025936e65e982cc9b6f2f7431c4db597ba1dea6d9cbb7075d36c65db80849b5f2f742464dad97ba24826d5cbc906f536a65e489149b4f2f240ec4da5976e17426d1cbc90a3925c64b884049b432f944934d9f97ca168a6cecbe5017d366e5ee89369b332edc07e4d97976e0a826cacbdd09d1364e5ee834a9b232f941794d8f97ca18fa6c6cbc90105362e5e483ac9b132f244594d879792086a6c2cbe706e9360e5ee86509b032f740114d7f9766088a6becbc90ac135ee5e486be9af327943d74d77976621426bacbb3090935ce5d985669ae32ecc0ad4d6f979a162a6b6cb7f00d135ae5e4868899e72ecc0c54d5396c6354a678c9a308ce2e6c1db815d0a1e33c43b68cf306312b4e5478ad29a4b2a346924d69939a27ba6b3c9d703ad2b6e5de8ada99b32e6c66c4cd79792335a680cbc91a01340e5e18d0299430b9c6504af7977a2bda572cbc315c9318e5e98c629a332f9468c4d65976e2faa5bdca4d16f52c7e5978b1e986b2d9461a4add97ca2b726a0cbb71a81303e5478c0e9a372a2c68d4d63973633c265dc9e119752bae57583829ac32f2424a88fd0105357e5478b9b15a535764d88b5d1249356e21c8bb3152a2a442ec8c08992304c442787e699fb285c54a8a91182e33f464883d89ab310dc2b84d57976e16740088337064610dc240852b116e299c3bd4d5597a621fc20789589aa72f0c02c82270a512bb65bc8aec98772a5c5488b9b19b22de41988c3b08b935465df8736960f2efc2154c1d96fa2ef41038c1c97f72fec3da4b0396060c542ff83e709660b3c62c8b069a73253c623c3230dbd259623187e70d1e1b12613c5b904fa101c613896512be311a613cc271a7133e63798753070e33e2616c01f051e2b460ac8ca983ba31d663a80b1062a32a414c8ad1081630b42aa4c4b98961f224b9c31507cd2bd63178acf810e2c662728d23893e17a465accb50722348a586c13512d325a45868bef163130b65f782ce92d331645864cb5806e1a941ae8cb495df2bbc3528503146e25a413b4aef95de28a46164aef946a061a65accb515de258c48f8c2c996b) (ReplayFast.packedGroup 6 0x10227ceca4b1bda352c588837f18de2f5c54b8a910b6e318c3fb83571cca31ec5f98a5b14c2114c5858c8705f63a2a7cdcc7f190633d45f88cbd11ea2d644e98d529f1331fc65e88f51f0a10e40868f8916b2274c6a94f899642349c68581c51bda352c7c08f7b1eb135767cc8c7f197a3dc46ae8c5d1ee63e126aec10d1e593e2e5858e8a9ee3274c63f8f711f1632f447a84e31d662cec7bd4f8b88723d627b8cc7f197a23d462c8bef15d228e463b8d4b1bda07142a18cc518ba3a3c0e78e2b16b22c847598a1b132238127b9c5911f25317e21c8f589f0b2ba451c8e8f039e38aa7cccf991f0a2a646938ae91472296c0e78a61021a317c6668f8098bf352c6f681c50a86342c62f8ded038a150c4ce8f4f18ae278465c8ccd17ae2b9c5ac88ad125a01ec78e8acf161601f46428f7317be3dc46f681c50a863d3c62b8cb915ce23d47c58d5d0c323e2427182fd1dc935765498a9108a6369a7b8c4971a0e33147b88f8b18f20b044e58e7f1ab93e6621c8c4e9f2f0f7c7cacb6f1c313e4e59089911c093e465008e189f1f2c8c0f04f8d967638127c5cae71ee21c647c4ceb31396331463c4f85999a3e140e28ded1a9629644ce8c769f0f2aec55c8f8319053e162a18a39199a2ba452d81cf14c23ddc62f4f839efa2fd27c0ca59133a31da7bfccc31a0e3df65048bf09ef7264446e8e049ef32fc45f64c5f98be38aa7bbc99d14b22f5c54b8a9101ca24b47aa8acf18c63dd65858c7b06ad32c66f68c6f17ae2a5c5488c971962318c64884e10fbe321c7b88c689ec3313c63f8cbd11ea274c7b08eb29ee72a4c5488dab0866368a7b8ca93152218643f28daa9edf049c66a8f6b0e9e3aca7b6cc9d1d3532963f28ca49ed7125c27182fd19253da66668c7f09c60bf44f08c9519053d9e65e8c7e9ecb150c63b8c43988607127b1cc5d1d1d3d864f08f2119053d7e51b8c1b145a2bce613896112ce25ac5794f5d96463d2a7adc81f1ead2fee5428b9d0fda17245848bfb1e613d6654f8ef49eaf32147338a93152228b46808b779b460aac5bb4d2998ba37b46948cc49eab2c647a9c99d18ed313e2aa8f4f153e313a7a8c9cf078e136a7a7c99d15e93d3654b8a91175e37027a5c4b71bfd315e54f8c569e93277c6284f4784623a627a2cab300ca3a527a1cb5d1d7d378e26b877d1bc53d0652b8a551c453cfe5928dc49e7b278467a85549e772fbc2aa4f39939e274c7968c789e6f17d42718e189e6b2e8474c4f338bb23752798c4871d493cbe42c8e989e5b25a46624f2b958e2b346f04f2994b2390a793cba514960b1455a8a870bb2376454081a49b1f2dac6c74f259bd23c9476f88a31c553c9674688a315f13c8e2ff89df12e6314462c85549e431e2c0d98c949e3f081c41b8e2b14093c7664f8d4b14b231da622c4d7103e09cc6d38c630e62326265accb5001a12dc6224b1d963a32d278cc61502ce20dc5cf8a831e2e0bbc78c4f1b85de354278ccaf717020c946758d509e2f2a0c2ba8b9f106e3a746578d3a9e2b32e46404f139922327a788cb591b313c3e5ab8eac9e1b3b3403a8d4c9e1727f47074f0995063c1e5d08c2e9e0b2a1c5d08c1c9e0725844b3891f1d2d2bd652c8af49e031fe47634eff8b2230d277ecc25161d2dc65b88ec69df7263c5958dfe960717fc5818bef19812c1e53a8a7101e62c1a77cc3471c31339624b8ce49def2a8477ac9df1a613bce6f48ef1984a315276fca2b15b23b7c4b089671d2d3bbe5508555189f277c6274eed9542315a509caa1133a278457a8a131972315e6408c56942723d424b8e5917da341c00d8b671c3d315e4ef8c569daf3b5c5098cb89dd728bc5fa4ee9949a293c69d4ee794222834772cd07198628be55b8bf09dbf28d476f4a05940a28bc301861b027928be5148a2f15f53b8e58285431989317e62f8e8e9dc3105c2338dd5162a34ea76fcc2b17ed3b765cc8e9c9db72e645418231044a3b6674e8bfd1a553b5e5088a0d092e324a76aca4b0c7a2bf26abcbdd1012355a652cbc916fa329261fc9e5179230fa58bca8b176e2c5a68aca8b177a3452697cab313ca34ba676cbbd173233b26f2c0570896206447483671bc92bce02b844b1032180c01d8af29a2f27f468b4c2193123082769c9b30d6216844784b33966614c4340862298fb285c08f88c918f93b464d980b5031e23c2767c9b3117622144784ecd936617941f688f09af32cc429d86671af13b2e4d9853b0dea23c2764ca170e5a108463e4ec7966206546bc4ec59366097c4784ec3942e025c63e4ec1942e178c63e4beb839e2edc355846717d5328e5b08ca293b31b344c789d89a0b2df45de846d1a0933ee5e1873f19f532ce50b85b719652f1e5e38a930dad3afe4d88bbd07113af64d88bbd0d313aee4d88bbd1249260e4c18bb1079d3ae64c18bb10b093ade5e0808c93272ed44c987c29d6b2d8c5e186949d672d8c5e180589d632d8c5e183849d5f26c45de89249d5b26c45de852e9d572d8c5e181e29d532d8c5e185289d4f293c5da84289d4b2f0c54784b49d472f0c547887c9d432f0c54781849d3f2f841a04e9d96fa2ef43db4c3d977a30f2617cbbd16fa30ba74dcbbd16fa099274ccbbd16fa13025bdcb2d064607f45bd4e9780ae112c40c861b1bc92f2e596854116f527764ee8bca9adb279408f882d1ad9)) (q (ReplayFast.packedGroup 6 0x32444068fa49eeb333463f8cbd11ea27846418f9b1eee24f451c88091eea3a3c62e8cc50a8607146358e2d1f4e3d7c4e88fa318d2333462c8b1106fe31bc5bb4c6b999a31fc65e81eb16423c425bbcb77045e31aa7cccb251e213e8e5ad8d531d662fc400d8cf49f37349c4ce8f9b1f463e64621ca59021a310a7cccfa31f363e6462e810d1e593e667cc8fa3199a10e47ac80a318fe32f47c98f849f4727844ce8fa31f5a3ebc62e4fad9f3228e47478de71f593ebe52c8d2998ee3314647cd4b1ee33dc42a14fad9332306c51b8165184d310e63b8c431a153dc66f681c49f473e6c4cc8f99179e2f5c7bb893d146e2a5c5488c1b199a316463f8b11197a0dfc6378fa31f363dc462e873f1e593dc66668c5916220dfc7cd89991f322f5c6938a39146e306c7478de70e7e309c6858b7703893e8e7ac884b01463e8c62e8cc51e5a150c0e28ded190e352c52d8a610a1e3d5c3fb807d16163a2c322885d125a31a46488e2d1756309c6de8989165a38127d1cf99133228e451b8c1b1d1e379c42b8c269f3727847cd4f9d81e233827cdcf9b038a150c4ce8f9d14b231dc7cc8fa31ee2313c7d68bcf09e633846478cc518b9323e5eb8a93152a3e1452d8a6114ba24b46ef8acf045a323c5854f9b933a3e747cc8fa31ee2313c0b98f4f18ae32e46f68d4b18ee2ae455d8ce511ea3dec59d89d31d653dc67ce8fad1ee23e847cd8d4b1a523e127d1c4391f593e767d68ccd18b231fc7b88cbd1f362fd47c28c5d198a150c0e284391eb23dec6f68b1106fe2ca47ce8c909f5b26647cc8a3718363eb47d18faf038a150c7b18c271f6a26747d68f991f5e296463b81c50a863d8c7d88f1d1332306c51b8c27179e2f5c0788e4519c13ed63208c4e9f672f6426b8e0516522c62722ca93152a2a445168a6114ba39127d8c9991f3228dc60d822f184d3d8e51c8de7198a3d8a7d7c99d1bda352c52c8c769f473eb44cc899d1f322f3c5eb8a39152628dc54a8c1b18fe3e8465e8d4b0d3a049c6f681c50a86331462e8e8f1bce3dd45308a5d184e27444c4822f1e3a317c3a38c0d1bbe33844348dc898bf2b9c5498a911b4e368c4828bdf18bd3eb67cc8a39199a316463f8b11197a0dfc6378fad1eb2212c0b980a31f1a3d7c6f38e8f18ba33142a18fab1472333463f8cbd1f323eb47ac817301463e347af8de71d1e2fa45e18bcf17ae3e946e38f5701e93eae64381c49f1b23d44e889891f1a3aca7d6cccd14723eb46668c5916220dfc6378f99179e2f5c7bb893d152e2a446f68d4b1012296c5308fab14c2296c6f68d4b199a3164588837f17ae3ddc49e8a9715223e8c6668c5916220dfc7cc8bd716ed3e8e7af8e2d0e2a0d0c6488e8b1616172c60284d718c53eae6438f570fee01f45858e8b1f563d7c71687871f4632427d6c1c50a86331462e8e8f10123dd27d5cccd18b22c441bf8f9917ae2dda7d4cbd909ae38145948c909eeb31fc65e88f5190626645748a371836379c7158c2716422d644e889891c0a3acc6a98a1b19293e2e0478cf296ef29745308ded18de2f3c5498a95152228b4117885701e2321c7ac8cc91c8b20246ef8163045a391464b8b771b4d317e63c8b571d5d3e667cc8c5f1f4e2fa451c8de71d1e317452c8cc51622150c1bf81c518de37b46a58f8b13c23ddc52c899d1bda352c63b8ccd18fe2c441bf8a6114b624f45eb8f751bda352c7bb8a5916220dfc5308a5b127a2f5c54b8a91101238b438a834319223a2c58585cb180a3e8a7bacf59115a138417d85c71c5a32447458c691eea2bb27c5cc871f163e644f08f771bce29647a78c57197228e47478c5d1f1207ac5888a6114b624f462f8bd7101238b45908b591bba22547458b0b1eb601f27c5cf9913c23ddc6f38a59133a31dc6668b1114c2296c51c8e8f127a317c5e18bd71eb23e946e38e2d0fde24b46478f8a9f4f3d3c62b89e119722ba451c8f5f13a226246ae869d0d22246c65e8f891c9e31fc62e8e8f142a38ac4048c4f1ed63acc59d88dd1c612856727899d16422d647188eb31aa6286c50a4fa598fe3d3c62b8cb918ba3e2447a8ae516962d6c5ab8c6918c21f9454189051b553e8e26b8c629b6336c45718d9c9f432fbc62c8c769eef28e45f48cf898bf317c7bb8c5d038a150c6624c5f98be3ddc62e8f2d1f323d3c62b89e1197231747c48ded1f423d7c34e89d51ab9317e4ce8ded1a96296463b4fa1947227846668be919f224f462c8b1106fe31fc6a58bd7152e2a4452f8a5b14c2143c39f8e2d1eb20394496807b19223a2c6348b0b173a2eac5428bfb0d7a172c6688c051c523a945618c629aeb126c1a387e31dc936ae5498a911eda36aa6b9cd73137a35d27c4cf4f18ae32f476b8c7f198a33342a181c51bda352c63b8ab9157633927bbcf991a4e2ba451c899d1d1e379c52c8a5b14c23d7c4c48f771f3228e47478de71ebe1a744ea8d5c9eef32f463f8ccd18ee352c6f681c51a16143c39f8e2b189e2c847bb8bd91c62246c4ea8d5d931235fa7ccc9e11f3231fc6418d5d19ea2fc47c48c5d1f423e645f78c5918fe35746418cf517e23e2462e8cc50a8607146f68d4b18ee317c7cc8bef18b231fc6ae8bf5190633d45f88f8918ba33142a181c51bda352c63b8f6916220dfc65e888d11ea3e7464880c51b0228944e98eb09f4304347964f9f93fa) (ReplayFast.packedGroup 6 0x3da460a8fd318ba33145428fb70a86108c0e28ded1fca333463f8cbd0d3a3f4c62e8cc50a8607146f68d931ed230545428fb708463f1c62c8b1106fe3ddc49e8fdf199a31fc65e869d131627546bf4fdf9ebe23747da8f931fbd3f966348fb118ce2fd47328ab517b210f47f24fd394723a3c6f38fd2982b333463f8cbd0d3a25a47b18fd29ed327f466689e11f8e31fc6418d97197a1ee447a89d31ed23acc06e8b3d144630527f2cec3175e3242691cfc7199a3164588837f18fe32f47bd8d23165a3d362db8f4c9a47223446e8fb51b021c1c6914cb3999a31fc4f08cbd1f8e3ec45fa8ded18b22c441bf8c6f111a320c5748a391d1e3dec46e8fb5164239946488e2b0b8e32cc64349bf911a23744df8d809fc71ea45e64fd59a3e3752633cded197a2a5c5eb85c70fbe32446338bd90b6e2fd44fd8fd49fc32ba445684e11f9238aa64ac92f10be32527efcfc91c59399650f8d8317e224bc67a4bf3975e2fcc2db8e651d813f765d38ec89f97372c18c4fc995da32427d4cfc7199a3164588837f18de31fc65e888d13c2320c54b8a9115da31a47d88cf517ea2fc45d78dbd17ae203450f83bd190d3da67e38ccd18fe32f447a8f691d613ec62fa8a01125e3f527e3cccd18fe32f447a869d13c2320c6c98a9515223d647e38c5f1f9e31a47d18fdb12d22fd47b18fd30bb22a1c6044fcf9f9e320a7eacb671c313f1e7ac8ccd18b22c441bf8c7f197a27845748a391f8e3ed47ea8fb1199a31fc65e89e10d0631a47ed8bf5175e33f27d8cc911bda07142a18cc518ba3a3c5438d5b17ea3dcc7ed8fb09fab333463f8cbd0d3a3f546668c7f197a3ed44c88fc71eb223d462c8b1106fe27846418d931f5232443418c691f463f245428fb71fb62fd455a8fca9fb727f42c88fc196ce3f027eccc5d14c13f1e7ac8ccd18b2364c7e38a4b058a2a1c2ec8fd71ab6376468f8dfa9faf2a1c2ec84311bb236d4603844e9f8f333463f8cbd0d3a3f1c7eacded038a150c7b18fd39ebe27540b28d5c9f8f333463f8cbd1f6a26447ac8c5916220dfc6c98a9715223f1c7d48c91107a318c07c8c050d2e36dc2188abd1fa32ebc63e4dc795d238ac5908dc69f8f31fc65e8fb513223164588837f1b262a5c5488fa91f8e32427e7c289042a3e0a7d8cfb11c553f365768c689f972ebc7614fc997ae3d646668c5916220dfc63f8cbd03d627846938ae914723cb46858c5d038a3a3c6f68c910d06074c6348e2b16c22c846cc4fc79b5e32266448c629f8b2a4c5518a91153e3d5c6d38da315da24146e94fb593223ed2621c6cd18853f0e5b589fd07be3f063238e189f7f21fc6734fbd90fe36227ddc74105aa344262fcc5f19053ee62018dfc9f6f33440ae8ea29f630ad46344e45950a2b4a62fc3a708f63e0a6e3cb611b31391e7ad852b1b5d276e2bd86471929310e6668c7f197a1ee406e89e909b53e8e4e98fa29f372e6456949c5838a342a6c9cd93138a3e6c0868f80957333142a181c51bda352c63b8ab915763de26cdcbcf0c7a366c3838cc89f5b33142a181c51bda352c63b8ab915763eb27cdcd931f36317464789c50872310c6274a25815227ec70c4c439f3631747a78c5713c232e47c488f51ef62cec5724f85956e2fd27cdcd93133a27147cd8d271f0a10e46218b591ec2265e38c89969b2f126c1a38c949b27364c62e8ccd18fe32f447a89c5087204347ac8f2d1ef62cec5724d93999a31fc65e89c51f0a10e45908f7b1eb1265e5ac8b21132e23744c88e091ace38c47278d931176122a6c9c08906be1b5475a8d831b26365c51284f313b6253475b49db97b6276c1014fa794b23d4a4dfc8f51ef62d1c59d8eb31d6a26fc5128c159e6e32527d6c49b068e3de27c3cf871a5129867478e2a9ea73d4c67049c5938a267452c8c771a9637b40e285431ec63d7c0b2899d138a296463b8d4b1bda07142a18f631ebe2ba451c8cc518ba3a3c530850f1c562c8439f89911f363eb465e8c7f189e2374718891b13aa35727d6c99b13321a740f58d5d1ae6350460a8fac94c328e44ce89c514b231dc6a58ded038a150c6628c5d1d1e3d8c7af8a5d14c226447cd8ae915262a547c08fa713a22f3c42b80f1045e338478e8ddf02c608b47238c971b8e352c6f681c50a8633144c88809189e31fc65e812718be3ed458e4dc79b8e38ac7228b2116b20ddc6cc8b190daa1ba47184fb596521ba47024fad92ea07824d5c43d19a53e066938d0b038a37b47c08d4a991f3e846478cc49eeb2d746cc49c5938a3dd44d581651ebd26ae6668c7f197a3ddc49e8f6312d21cfc2878f591c5a2dde5908f7a938b27147ba8ccd18fe32f40f589e11f363ddc49e8f5f1ec6150c4b48a5f038a1cfc2878ded1eb238b45908b771b3127166668c7f197a1a744ea8d5c96ef31fc65e8b21150a3164588837f19062cf45a58b6118d22ddc44689c51356287c77c8c9496ef38145ec82b3015232445fa8bab156a156c7618cd11d493db67528bfd1e8d335e7b68cd6993b3a6c64e8d6a9a7334e45df4c6b96463e964c78f4a9f1b3cb462e4f75999a3164588837f18fe32f44468f9b14722a4c54a8bc314c229747ba8f591ed223746c18d931f1a2f3c2548f5f1bce3d8c7478543038a37b46648ddf02c6391c6e38ded199a3164588837f18de27845f48c7f197a3dec1de8b29190e)))) (q (q (ReplayFast.packedGroup 6 0x273c4158ab9092e3fb47aa8b7917a63d345768c63169a2fb46ba8d0717ae38746b08e7b1b853fb64c8887f09c23ecc1748d7c9573049c7bd8b3b1d5d3f3660489c5151a364c5738a4b058a17646b18c4f0016199463f8d1f180a37543b38c79139e3f324ffc7671d352dc64ff8b709f9b296460a8cbd024e3ed47b28fcd1ea930665468d5f05aa30626c0c5f516ce24bc7194fad9f5a27f444688dd1ef636045a387071df22ae27f5cc911bd93fa65b28e0e9fcf2d744e783c71d5d3da65c88f689f1f35045a983171f1e36627bbc9cf01363aba7b2cb5f0db23aba4e2cc15138a3d947ef88571ebd3f7e51c8de71d1e26747d78c5c9ecb305452c8f651ebe27147a78c57197230245748a3913163f7c34e891b1caa125c7c48c5d1d1e23747d98e311eaa2d1c5968b211c563ddc2118cd11ac53f7e60a8a591eca3d7c4c589d51afd3dde5768f4d1a0e2fb44978f609fcb2c9c25b8fd1963e382a7e9c49b068e337a4e2cc15138a29647b281651ebd34065498aa315222a7c6428e6b1b4634041558dd2938b3d3c62b8cb91812271465e8c7f189e3f4c6e3c3a708f633927f1ca93152a15b47f14b0b933a3eba7e9cc1514b23d947af8a391f1231744c48e8f092e364c54b8a911fa6246c0298b0b1f6639d47aa8dc718c603e460286971b5e36dc41e84311fa233927e9cf8918ba3f4a6e3cbd70d06074c6e38d06938b305452c8f651ebe262c34e89d51afd26fe5328ce2934326847d74cb18c8e2fd258bcb39166e383a7d1c44105123f5a64acb6f1c653e5665e8f9517e92c2e60a8bd909ae38c45948f549abb1d9c6004c0993c230547c08c091aba302460a8f8111ea274c38c8eb316763dea6aec57311ba26444cd8a391e9e315c65c8f8918ba3a3c7b58ed7092e2d8c6ae8a5911ba264460a8ae9152e2a442268e4f1cb238c42ea8b47165a2ca45908d811b063d547158bdb053a2f5c56782d11ec22c2c5f685cb175e30146de4d5d93fa274c6918b3916762a667048ecf1ca529ee6b380889ea7104c6c14f619402387a4cfc99f1f5d30267a78c57197230547c08a3915262a546048bcf1ec232f47c48c7f18ba313c7478de714b21fac0b28f531ebe22fc0848ddf02c61b2c6038c11182a1b347d48a391f1231747478de702ca3d7c64989fd1322125c5e78d9315d22a5454881ab1496305c6ed8bed05aa35847158d231642319e7278e089ec330247a78c57197230547c088f513a63d840d587d918ba26747028c6716763aca7b0cc090fb206ac60a8f811c0a2cec7b08ae914723ed460a8a591eaa3a3c0d58f931c56379c4ce87d9179e364c53d8a9903a63d7c68680f102123d4a604cf4f18ae32e460a8f811b262a5454889fd18123d3c62b8cb91aba1ee460a8f8113a627f44ce8c6701ba27a426d4d5d8d3a30547c089d31b262b9c62e8fd30bb23ed46ae8a5914f6292c7aa8c4f192a3d845bc8fa316ae044c58b8c789813125c65e8f89192631fc62e8c4f1336264460489d316c618c43488ecd1c9e3992604cfd3150e17646048bed0b223584691844d1c662d1c7184d618b22264459e8b3b1b373bfc7044e659ca62ce46914d2994b234a2633c1b30f162ae27d9c6e9165238c2694c99d1a5129ee1628a4b182a364c54a8a91133a2a1c2ec8991153230246ec866d12a6301c62d8f291822113c02a8f2b8e7a3cac53d807898f72a4c5488c7a9ecb3d8c4ce8f6495332a6463b8fb29927125c0d9878b19253cde5008f369f4731fc65e8c8318d223d47d14c95982a2ba451c8c949a47125c4e98eb31aa606cc6494c95989e3d846478b591fb132ce0d9878b19bd31f65498a91103e31ee3a08da6995f32bc57b4fa9933a3c72693cc8305fa138c7754fc793962d5c6a94f69844a34aa60acccd18fe278460a8f691f0631a47e38cbd0f72320c2b98fb119ea32845f84f83990617242ad8f829ed33f1c2b98f69182a2f9c7e38ccd18fe32f44468c5916220dfc6938ae91472342c79681c518ba37b47478d4b1ef623747da8b2d1642360c6c08c911c562f5c5ed829d1f523a2c1ab82d118f62c2a60acfc70ae63f1c6668c7f197a223462c8b1106fe27846418d93152a2a4460a8a4b18fa2a346598c691f62325467a8bf517e22ad46918c5d198a3edc2a18247084607146f68c671cca366c5ec873c9a4727846668c7f190632f47e38cb318d23ec467a8bf117ea325460a8c7d151a292c6c98ae914723a3c46e8f931c56357c00586651a3e30142ec8d230c7a3762659cc1518fa2a345258fc7199a3164588837f18de31fc65e87b9018227845f48c831b262e74569800b0cca253c68f8c051966317466285d90a8637640e2854f0c7a114c6f68c871992365c4fe8f5118c232c46b04cb394963f1c6668c7f197a1ee462c8b1106fe27846418d9315d22b9c51c8e8f11ba3ed47c98e2b15da32446f681c50a8633142ec8dd91baa114c3b38c9f18f2365c4fe8f509ac314f46b04c7d9f8e333463f8cbd13c2320c63e8c69192a32cc62e89bf1e5932ce66689e118fe320c7e38c7d18d2325465e8d27196626fc4e24c7d9f8e333462c8b1106fe278463f8c83197a349c5748a391b2e3da46858f2d038a31746f68e8f1ef623747da8f93168e32447158a2517562bb45fa80f9156a16dc63e4c159f8e333463f8cbd111a1a7462c8b1106fe27846418d931b2e) (q (ReplayFast.packedGroup 6 0x15d460e8a79064a316c6e58acd0ab1409e0869026a0a71a744c88e050f4e35fa823cbef18b231dc6a58ded038a150c5778a33208e414c6628c5d12da32dc4cd8c2518aa3a345fc8f031a7a2bec597898f202e119c4eb8b2720a23dd452586ab082e073c5438ab900aa375458790010cda312c62d8dcb13962d5c5668a0300f233d44d98a011c1d41465f78c5918ee352c6f68a3315f6414469e504d9736340a829d017208e2fbc62c8c771a9637b40e2854315de28cc6628c5d12da32dc4cd8c2518aa3a345fc8f031a7a2bec8288f751496073c8298bef18b231dc6a58ded038a150c6628c5d12da2a1c0e786ab14960edc6ea81a51816358c6258b15164e275c59790172096280c4e5904d20aa2de477d8b18a0ab2f5c4a981cf0d56292c59389d7131e2cbc80b82671dc22e0c5c28b89174641544c782811bfd415670789b31c4a187401e8ab517a23dfc58c8b6b0dd20034669505395722c3a828cb27131e2fbc62c8c771a9637b477d8dff1e961c3c78e8b1d1c0a04ec5dc839b209f33bc625504d99720dba825c1c50a86331462e896d196e2d445ab8c49189615a466c504797de316463b8d4b1bda07142a18aef1466411c6628c5d12da32dc4cd8c2518aa3a345fc8af91e0634f457d898f164631fc65e8c6b1e3a0edc8218f75150e292c2a4845319e619b40d28d1f18b6302c8258a8700aa0edc5dc88a3189634945648ac7209237c2825ce050e1e37fa824ca431155411e5f78c5918ee352c6f681c50a862bbc5198cc518ba25b465b899b184a31547468bf915f23c0c69e8afb202e31ac8218f1d1eea41161db8549150e114c5258cf3034a302c3368d4b1bda07142a18cc518ba25b4591898f1df637fc58c8bc50e1e3e4c4518c4b181e2e1c5c48bd10b6e390a5e8c953180a19b471f8dc117a236ea821cb23131e16ec6ff870f1c09410662d8324a07f2a2c0868b991a0540f632c8c7ea0772e64617503985aa2a1c61c9002a06f100c7ee5035967e38ba819ca6f14e62e9455a8e249e7f1c5479f50319b3222546ee502f950a2e6c61b8c391ed2253c5898c471b662e0470e4e9d8aea3a72677c4671ac633bc6b2502d933a296463b4f039e0625ac615502b94960b14812866d1bb140a62ba900ea04f2e645428a5714aa05747818d2b15f6002c2ba8cad201d40960e185091b953f2e39f8fcb19ed408e4ce8a5918ed32965eb88ad01ca3c7458c827308a6186465250218c7a3a7a80fcba5156a39ba80ec6d5114621844f08a14a0372d4c18b8ddca01f2e648074e139252384a80cca4b08a615243988dd91806369a80bccbd18fd40564998c2f20273104748500fa01e3b7278dca7514e23c6a808ce9d201f0aac74c500d88a62e6430c8d14a0172c64622c377188940266dd87bf1b81401e0938eaea003092c8008dd4a00b292c162858f15f9400e525824b1ff6400668f8b9b1fff002c6954ffd97da006c6834ffb88a62bf27eacfd500153bce55985ab1ad93bc67788edf1de638aa778cef115f1387630a8e1c9ff303fc11489709fef2fe4778cef11d192bde54188370aea2bda7fac31d1bfd3fce48f8de49b4b2de40e98da49fe333540294fef85de336a6b0c16d197d387617b8d5099b729d45388cda99db28ac41b8cec940f049c6ff8eaf178a2f7c6d44caf906e2a0c2338575195e35926dbcdb5055e36da6b7c1fb1add384e15189709407280c5038e1297a705b45f84fb99dde31fc65e81270a023aba7ebc5d914962a1c1628dd9180e113c7eb8fb91b5d35765cf8d5c9fdb3aa433c8eaa95731aac5438b9f19193c0e7818c2a962b073c3558beb162a37525dfcb0b163631744b68cb69d9f2bbc519896f196e266c7ba8bf9133230946138c5515f628ac7464f759e0628127b3c5bb1ebd3ef638a8fbc9df7003477d4f4f8cca19d45cd8c5d1e9e315c4f08cb91f121ee460a8bb91abe2f9c26d8bdf11fa00c47d48c61120a3a6a6c9c9050bf236aa604cb5f18d13f3643f84e11b113f267e48c68982b278460a49c58566381260acc151a5227142ec8fcd18122a346c98f67149637627c7c5d9151a2e6430c8c0f17fe375a7b3cc1518ba2ba451c8f671d1e38ac59089911336275c7c78fa913fa3f344e28c0915ce2a4c5518a91153e00440d28c971cc2302c6078b99173a31e46e989b1139e368c5eb8f7510c23b3c7294f8f982a34a45748f67147231747478e2b0d9a27f47e68c09138a2a346c98ae702ba17645258dd9034a302c6078ea317322f9c63c8fe71a6a3d427b3cfcd181227146c98a4b1a832a342ec8d6317fe37627e6c9c5182a3f342298fa89f5b2e6c6b18cef19d13f365e789c51e9e315c65c8c151f9a323c7c482c5189e18f47d3899d1f593f365e78ae9147231744ce8e8f13223f347158b211a8223744568e311c0e104c7e98d829a832ba451c8c5d1d1e3f3471589c5058a35047b38c4e9a8330240ae8b211332266c52c8c15133a31dc6a58ded038a150c4c88bc9138a2a345738c5515462a5c5488a9f03d6049c7da8e051fce3d545ec8c791732303c0058665129e32b47358c05188e318c5eb8d411f1e2ed461b82311e8e2efc0928d469f9b26444cd899913fa2f3c52c8c09138a2a347a78c57197230546c98ae7152e2a447e688dd149618f42a7815d0bb2358c7d3800b0cca347c6028dd50ece3f9463c81e1078e) (ReplayFast.packedGroup 6 0x414e8298dfe95772aec6f68d4b14b231da55dcecf146228ac57d8a35177e2bcc2dd89d51fa13b3e7678abb1a86267463b49839496114c6ed5041a08222aa521c8ad1e21350e7678d431a9637b40e28aef0a86290c7678d4b1bda41444b18cb712be260c7ba8a87149641246258b6300aa28cc5778f0315f60edc4ce898f165e268c6a18abb1b963b3c6a58ded20a2258c65b895f13063dd45438a4b2092312c02a8a3315de3c0c57d83b7133a2bd44c78a19156e2aec5918b591eba2c8c5db8b63133a272c6128c551e4a263c597895f13c2271c500859115313d7682382070aea41a464f8f5d20ae125c2be88a31dc23f948188591159e2fb484284392055372e7788467039e1aac53c8b151baa411c33689cb18b6372c5ed85ef11a62b345678ce100f222ac4d98bbb1e1e20740918e351c7241646a68eb9163a13740c18d6e9487290c65b896d198a3172521c91f1336266458d8de49307352c6f689632092312c4e8904ea0933b3c6a58ded20a2258c65b8a8514662bbc7818afb076e263c4af90491d9e352c6f6905112c632dc542805514662bbc7818afb076e263c5938983150a01546f68a3315de3c0c57d83b7133a2bd44c78ab7208616ec24b8fd1139a411c5cc902d193e3f9446e859117da42142188a4293073bc42878ced1ac633c4823800b159a273473489831156125c51f8efb1e962c7467750499eea292c0868ed9208e2b246ea86ab0a923bc464f8b23096e38bc0918fe6959304345428055076e19b40d28c5b181634945648ac72092372a521c73f148628f47e5504f87363f42823cc25161d34e67b48b911a7140b65418575090e40a45cc83251826316c4a788ab158e3a92767cecf1bda40b46a54ecf94aa295c7678d3d1e062efc4b78cb71fed2b8e5718d3a9d9f3b3c6f68d4b14b2267463b4f15975a3a4a767c96314aa295c65b90511e062bec7678f15208e309476c89cf161d411e4e98c4a9e2b3b3c8288963196e292c6128c551d1a295c52a8f0315f6408c6a58f151d9e41444b18cb7150e292c6128c551d1a295c52a8f0315f6105c4ce9023208e15242298cf300220694609904f14ae29547818afb082e2a1c2a48a4b08a633cc0d28c0b0022325c4a98c050cda38fc6128b2713ae267457a9023131e257c52c815d021a409c7ea8d63181e2c3c6248af9169640645c2900b188a40ac58f8b19159e15f43c39082970b105c54385491496114c67981a51816303c5ce8b4b170a2a3c4a9898f165e29648428e29208a2ad424b8e251a0e26cc4fe809b1c3a3842827cc4b209e105c54385491496114c67981a50022325c5898953180a19b45e489d715ea263c4d18a5916ae41d423381cf162a2c745c6905f18ce082c7d9844d15c9319e4c78b2f18da38a45598bad1de62e947128bdf116226cc4b889fd1a9a2eec0918adaa0eb38fc5938af5131e2be4792907518ce35248058c451cfa2c643748e0c9a932d5c8428cbf13de35247e3504f961e15d461e816f003a2a9a78acc9f1e2a2a1c525841702ba3b645878e73209d3c566258f15161e333c79290709e2b12dc593898f16ae380c72689eea09f413c57c4e73931e12dc5938e031c9a2d744f74c6796ae2c9c4c7895d11ba42046338e731cea33546ee90311e2a227c4c95083929a371280ccb27131e42040388e751cfa36648188bc517ae40645674e1d99aa3aba633cc671d513b864c7820b11ba3f925c6c1cf170a2e347704ed982ba043476c508180e22374706504f8d564002667c1cf1571402e25b800d20163c726abcbb3017a1d046ab4ecf94ae29548288f0315f6258c65b9023133a2efc4c78ecf199e2c9c8218c251e963bec6ff8c551e3a1c3c7468e0515f22ee41cd8b1d0276413a667d05112c632dc52b8a551e062bec5df8ecf092e30946678983139a27448408b0e999f258c65b8c2518aa2efc767907b13aa3f424c1c46712c632dc6128b272046352c4c7895d13463f445dc86af0736312c5cd8ced1ac62c3c4a78b1320fa048c174891b0f2a260c6b1894f188e2c4c0ae8b9b08ce267457a813b20be34ec67789e1170217e46678e1d13de420c6834983993e08bc25b8d71130614f42808d7aa10b2784667508396aa3122840cced189541fe0538d90a0fb263c82c8e2f163212dc5bc8b1d1b6527b64f68d8693ef27dc6bd4a4397322a246958fcb0016290c6568edca0f73a342dd8af8a0f32a348014d0595123412834c45320d141de49988651c4d41d65ac8b2303d6272c7888bd7140d41ce7818d3c9ea738c47a95071964e275c4c78b2f12be12dc7f28e7d114e3b147084ed9950e081c2ba8b991db13d464fe86cd1ea141be4fe89cf078e3d4469a8eaea0db2b8c761506b9e062bea834ccf31cc700446038c13187a05bc73150579646263c82b4f1596b2272c75649c7931e2cbc4af8cdf1c2e38547008ed10502271a667cf15199d419e4fe857301b934165cc8d04a0cb304c00890638e4633ca830c7231bad3f5654687231faa3da282fc13b0e8235927e8cb2713223f446bf891b1c5e1c3c7184fd1964e26440d589491fa141765ae89ee9cc700746fc4d059a56002c4a78cad1a0a30bc00e8e62a0b704741608ecd138d41664c7800d165638ba82bc4b7163d41564d98212940736ec6e0855f193141464b18cb71fed29e60e78467150e01541db8b9f1572))) (q (q (ReplayFast.packedGroup 6 0x28c465b8ca518963c745458af5154a29c45508b53115a265a5a9ceef08720b145a98e991b0a113c0aa8dfd1a8e10c41448de11b6a135c5eb8f9916312c2677689e119723b7c6a18b59092e2fb46128c551e4a264459085911c6211346914d219a42084a6cdcd43092e2fb47fe8d07184a28045b38c551e4a264459085911b35284e0dd882b1b1936166038d8496a7304c0088d858bb237765258439058a37626faca5918ee352c6f68ecf160228c47ce8cb71dbe350c8068ca518963c745458af51bea2e245c98ba1150237744468d851d9e2c0452c8c771a9637b465b900d1e3a3b7c6a18a3115ea3e746528c4b1516292c8198df517262a044a98bb9027e3bbc16285d91bb136165259033087e254c5398a6f174a2ad47378d8508720b142ec8dd89b0b2adc7778d85077a22b438c8d8317b23b02521cb211e21377677689e11972125c6ee83591a0d2a064cc8edf1a86266c80b81eb18d61a4c5908a809beb2a2c52590330d8219d45378a73174a2ad46fa8e6f1dbe350c5528a7115423a645ef8f931bba07ac6a38ab5174a29d45378ba71bee2cb45bd85b71d820854777813f1485377677689e119723b7c6a18b59184a31547928ddc92fb10e47934ddd93fa274c3668d2319260b0474284da9f273b7c6a18b591332266c80b8c2503d603046358c550d263c945908f931bba06ac387897d1af532965458a4b021a32945cc8aa514e22a842b48d2b001619944a78319195a39ac8198c471d323ca45838d46994b26644cd8f1d194a31ac34981eb1732296463b8a6f154a29c45398aa1164231245a983171e7e371458c8bd706862b3c5098f53207e002c4a78cad1cd631c474c8d470b922eac3f68b089ea704345478a4b14b238a479489530cca3134695883d14d23762652cb99021a2a3c5258f1d14b231dc5458bbd15ea3bb45378aa514e229cc5508497202e278465c899116421b345098ce517da40fc2c8800b195a39ac7378e99107a307c6a38eef194a01c41a38f5294272e645528a71154240cc33a86650d823a64569855b1a8d403652c8c771f3a2bd451886191d9e2c046a58ded196e266476f8d43133629645458a6f14e229cc525900d189640744a980112066304c8088b83170e2e245c98ba11c4a284c30e803d03d62f4458c8b251df62a043494a139dbe350c5ac8eed092e27846128cb918aa3c945f68a010b22284c6914a81984a312462a8f25203540762298a4b1ff62974679500d949604348064f9d94623b3c76f8b0114de29c45398a5918ee352c6f68cb71a863bf45ae8f9d024e308462589cb13dd30862ec8a8714962a3c0ae8c21042620f462d8c4c9f3b3b3c5808a5918ee352c6f68cb71dfa3b7c6a18b5d15ea3bb451889e119723e747678edf1602296463b8d4b1bda32dc6a18c2518aa2c844c88af51dda278465c8efd16ba28c45e4901d15ea2c844c88eed202e278465c8b5d14de29cc2298a811dde420466a89cf13dd407662589cb1e4a40748188d9913de264440e81231c9a33547b78fb306e61d3c4df8dd09f3b3c747ce8edf1a863bf44e78b2113222bd477689e119722d745378a73177e27bc5408cd521023ee27cecc4b1b931b34649906e984317640ae810d151a2a3c52c8dd90cda254c0d28c5b1c4a302c2ac8d25158e2b047144a81949604345468a8f14b2307c7378a811c96002c0d28dd914d234941d3847b1bf9307e0868ab5007a33943bb83a70862307c6924bbf96ba2bd45e782c51f723f9c8378fd3103936566b28bd71b2928c64ce8ecf146228ac57d8b01146a296463b8d4b1bda2efc5798c211b923b3c52c8c771a9637b45188a2b15f628d45df8af31f3a3b3c5188a2b15f628d452c8c771a9637b45df8af313aa3b3c5808a5918ee352c6f68cb71332266c34e80531cee1a447269017123637245cd8abb0d2628c45158afb146a2efc579898b15ea29c45398eff1f661abc777815d1ac62a14005894f195a39a462382131fde15b46248ce101e2408c77e8cd91d323c745ef887f105635ea77fcaf51dda1a744f08cb9092e1a445cd8a8f14b231dc53a8a6f16322de46b18665171e2d345d58baf1a0e2fb450086471dfd3e764ea8ecf14b231dc5388a73131605746b18a85001639a41098bb10ada3e746b84c21989630844e8898b13362bd4776869d0c621a4476689e119720e6c7274c2182ca3082727ce4f16c627f473249bf96b6354c759801b19bd408e5a8902299b32e6c8088905182632b44a78773137e33626e4cabb1d9e2c0452c8c771a9637b465b899b13321a4c5188a2b15f628d45df8af313163b7c6a18dc91d9e2c0452c8c771a9637b465b8abb146228ac57d8a35177e2bcc57a8d371dbe350c4ea85bb131605946bf4dc9989627442a68dc90d22246c4f08a149b9337244ba8b59164240746ee4d379dbe350c4c5899b1dda1a7448d80531a6e125c80b8e7513c232e44cc85bb16421a4c7d9901b1c162c646248bd911ba16445c885691dde2fb439f847b175e3a843328ab51d91408e3ce8eac95772aec6f690231a952aee55d8ecf146228ac57d8edf160228d452c8cb718ee2efc5798d43209e2e6c287898f14e229cc0ae8a851ac62c9c005894f1cd22c4c1098bb114c615b483e8ce1123603c44ea8d70a09f312c4e8904ea0a727444c78b270736414a60fcc1f1bc1350e7158c291bd1) (ReplayFast.packedGroup 6 0x2f9c588837f18de2b9c80b8c7f0f720c9c68a8c791a5227846628c5f1f06150c7ac8c69038a321c24a88cd0b8e30cc4f88adc95eb33346948fa917e72f9c5f98a0913f62bd43dc8f5095eb315c57a89cf0a02278465c8be7153e125c65f83a70b9231b468384951eca34d426d4bf398ae273c4f08cb917ce2fcc50c8a0b18ae278465c8be70ab633943dc8f5094173d443dc8073092e33547b28d0697e7315c52c8cb919be20747b28ee50b92156c0af4f7796be3dda68acc7f13c23e1e7c18c0899fb33f45468f871a4234545858c5c9a2b315c6908d2919fa2ba451c8e8f1c562d7468a8bf3141627847c14bf398fe27847128c4f1972049c6e34f87982a2ee47938ad30016347c60a8bb9149617646ec4d2197d233f45748a3913c2333480b8c7f024e317c7c18f591a4231845304cfd97d22b9c5748a3919fa315c5748a39139e3e1c7158e8f18ba278465c8f89024e3cb45ab89ee99fb31e46308e8f1c5635747964d3b98ae278465c8f89024e3e046478b571c493e1e4e78f87024e41727c3d017199a35747c04fd98c8e337a530cd1514c1348662b8cb915d228e46048c7f1c4a34845ae8fd8981330245054d2194b233347128b5f1dce31dc6a58ded038a150c6624f2797d2315c5748a3916962e747938c5714b22e745a58b89182a2ee45738d2118ae2e445ce8b4b171230544f08cb91f12049c7128c7f18d22c347c38cf50c8e27ec5b38d3a9f0f296462b89e119723e241938b1106fe305457f8f87190631a46628bf10af6150c50488d9038a2fd46f68a4b19fa2ad47ac8bf30132363c6484d2198f2267468a89cf141631fc4f08ccd1c4a00c46278cb918ee049c0918cd51cfe125c03988211a0e348432389fb16ce328c6e184db0e1a38cc7aa8bd703621e7c5ec8d0d159e0d946704d2198ae32e467e8bec9e4f38ac7478c5d18c227845058cb918fe3e240938e24971727f43864a0b8cb232f40938f7718d2282c5078ee49a7726a470c4e25999a34a40188cf89a2b01c460a4d5d91463052584c071182934a65738d2918f12dc64a88b7099b721c466b4eef8b563a4a7a2cae11e8940565d08ba920293f064fd8fc0983f08947524ecf9d9e3672652cebd13ea345a69ecaf31a7941360be8ad29ea715ec77ec2b115b93b1e0808ec6946320346544e97973e3a6a4d5cb2b001a2dac3ef89aa92d7273c018870c92c3186474d4afd8af62fc251dcdd914762bf267cc9cf1d5d3c064fc8b691e0132062ed8cdd8c5230ca66bcb9d0c422b4a78ecb050a863b7c5a78b59186e38ac62a8de895b32ea43418f450ce63672798ca851e613dd656c8f7498572fe44b68c551d193d8e7b18f5e940b322c63f855492cf3a3452b8a5517f2259c5028c2b1db22bea62ccbef18b23c747ef8c1517722a245cc8bcf02ba34ac0058d1f05ea3d7c2ec8a4b1bb131667d08d4b1bda07142a18a39191e31747479017064e31645f78fdf182a2ee45738c5518fe2ba45498a9115122e645e7815d1f1e34ac7af800b0b7632b46428e2b201e24147d6823119ae369c7aa8c3717be1f945eb890f18d22b3c5b58b550dca364262bcaf518ae400c6408cdc9dc724f43928c5d1dc62fa467c4af5933a2bd27efcfdf2005259e4b38961123e25ac74b4cc198fe28e46609002a01b28cc57790729d9f3a4c25f496d92d230946628d0b18ba25b46394deb9bd6278c65b5003933a400c7678b0114b231dc6a58ded196e403451881cf14de29c45398a4b1dfa2e6c5468a8f1496073c5378a731ea640cc3328d629ea73d4c826800b1cde20f46a04efd98963bf40938ca4a09726445938f4a9beb298c6b24eed886236da699cfdd0d2e36ba801d0031e3a3b3c5808a5918ee352c6f68cb7201a28c40e78af514de29c45398a4b1a663bf477689e119722d5c6e44d339462292c7678b0114b231dc6a58ded196e40340e78bb314de29c45398c4b1a662a3c5cd8df520063c747678af51dda296463b8d4b1bda2c046258a8f202e278465c8a31176632dc6998a4b201a073c5cd86cd092e29bc539904b001619944a78e6f2066311c41e8c1f19ca2fb47778777068e336c584906ea0971b348258d5f17ce41ba77ecefd15162e7c68d87671aba345433a8cad14c620f47128773171634ea6facdf51df92c265a88c48a00728c480682d51d9e2c0452c8c771a9637b465b81cf15ea29c4525845320062c2416a8eed13c232e44cd81cf14e229cc7938ce5150e176402a8d2120392c265848efca00728c4525900d05aa3b3c57a8eed13c232e45808a5918ee352c6f68bb3189634cc801901d0eee254c8198ce496132e7c68a4f2793962d5c4d8899113ae405c5378a7313fa3c9c82d8ae51ddd37d668d87671a2a19d441e8e249f2f28047cb4ca596ae272c4f74d61892e3ff46838ab71ac13e766838b6b17da3ff41ef8f60943f2dbc7b04a7b964226441de88ad11ba29ec50f500da01a3c747678b0114b231dc6a58ded196e3b7c6a18a311f3a2bd47768ca5189637d45848ba113c232e46cd88a303d6290c1d28f7319852c266fa8a5918ee352c6f68ecf160228c47ce8cb71dbe350c8068ca518963c745458af516123b7c6a18a5914e240f480b8f93150230940f58bdf18aa3a647928675064a2c847b98e2919d63c4450c891d160e0e947724b099612228c0f58a5918ee352c6f68ecf1602)) (q (ReplayFast.packedGroup 6 0x30545738a3918ba31e474785011bce269c68a8f5f045e27347e6cd7112ee3af27b3cc1515d228e47478de71ece38aa75fcccd13c2331463f8c831d7e27245428fcd12d13afe75f8d451eb1355660a8a391d1e379c1cd8f5e9f9327846668c7f19063f367908c429d7f333480b8127159e30545dc8cfd18c2140457a8f2d02ba2e6c6958665180a345428083bd199a405c060812718fe2784588837f1d7e3f347e44d15982a269469a8d149a8b333480b812718fe27845e48a391a8a3a3c630850115ea3cb462f8d0c9a8b333480b826718fe27845e48acf16220dfc60a8bb9145a379c7af89a513520e6c796815d18be2e6c6958fb70016253c2278e67162635146d28c911aaa2fcc6344d0d999a405c1938c7f13c22b3c60a8bb9145a05745cd8d2b1f6e002c4a7844f1cce2c4c6a2907f1a192fce15a8d0d9b6e299c6b24d41889e2e6c60a8bb9103e1d046638d409a2b26644cd81e09703253c623cc4716262e0267ecc1514723a3c6f38cfc97031d8c5c04d3b982a3b8c67ec6af1ebd35067768dfc970336cc5c08d411aa1282e43f8c90959f2b3c4f08ccd18fe320c50582c51eb2365c2298cfd0c7a405c3dc8bcf16220dfc57389fd09b6273c63c8cc50a8607146f68c8119912b3e5678a0b179e34a469d8b3d16be2d7468a9017024e1ee44e7845319fa3af44fe89f50811345668a850108a63ea268acf811a2a2f3c6864d159a2a278465c8a8d182a2ee45748a39092e3b5c7c48d0718ba3a3c71584531f522fcc6af8665180a2bb47aa89fd107a153c670843d1fba1dc40278bed1fa630d268ac2c5189d34ee5058d3b1a52282c2808d15133a389440e89cf13c22f3c83782c51fa6344269dc4531f51345680b812719f12b3e5058c5715ce2b3c63c89cb16ae34441628a0a959f315c56782c51eb135765748a391d1e357471550079f52278465c8501200e3e22688cc4f202e049c4f74a0b9416344469489cb16ae345460a8ae91472292c69d8e8f133a315c6ae8e2b1a42049c66a8cb3202e01cc31b8c4f1bea3d447d44d219a2234a40188a0b1a2234a44e58b571d5d37d660a8bb918f61d0461d8df507c932ce40e8cd50e9e27846598eaa959f267463b8d4b1bda07142a18cc49a77282c6888d29178634ec62e4d11941633344e989e118fe320c790898115ce31e46628543038a2c441bf8c6f1886321c5438d10930333344f08c7f19063c844e990170f72049c5ab803115b62e2c67a89fb13ea1c325c5c9d3202e23d47908eab0f722fc45118b8a930b26144c08e0e9417345460a8bb915ce282c63c8d291e5a2a347c381a518162b3c6908f2715a52b3e6058b9b181d3e1e60a8bb90bb2375a6facc651be9282e5438a0b1a23345460a8bb915262a8c5488a9f14963fec6888011192e39846b584471ba5282e67e8a0b13c227f44e79017024e3af43dc8f870d9a27d42044a0b999a3ea47c08a0b0d9a3432505ca8d1a2a30545dc8ed717e6282c7938ad30016347c2ec8dd6941733345054d0d939e049c75e87b913fa27d42044f87939e405c0938eaf16ba2ba451c8ff718fe2c441bf8c6f1f52321c64f81c50a86342c6628f8718ba3a3c7158d0d159e3d6268aca871a2933f6588837f18de2b9c47e8c87038a150c662803118f1345668a8cfd05aa2c441bf8c6f182a2ee45738a391b9231e46308d2913c23a3c666901718fe33140608543038a37b46438d4b1b163f8466690170182171c1ac83bd1fd13f866348ba318ae3cb46af8665129e0c646028c711fc22bb464883bd10fe3bec6708d8719162f7c2328e8b009234646ce87ed1c85362e6e489e11a52333463f8d8b1b9234a47ac8cfd1a2a0ad45024d8b98d234a47ac8ae718f233346628543038a37b46a58b1106fe31bc67e82d5190e405c0608d15140a2f5c0e982e119223a2c43f8efb191611941ac8d8a9c872e9c7214ce1877a3f3262bc20b1829372668a8cfd05aa37244f08ccd18fe315c64f8d0d1eb22b3c0e08c69056a2812567d017064e31fc83f8c1517723f5a686cccd13c231fc64190170f7200c4716c9cf0ae627f46cb84da98af140466690170f72030460a8c57077a3fa43cc8f5098af333463f89e11eb2281415a8c089fd336346c48761096e322a502cc1517723f5a83fcd4b16220dfc5eb82b503a60b846348c911d162d7c5b5907e9427322c5eb8a129917266c4cc81e09a832eec75e4dc999fa0b547d48a0b93c232e45058dc91a823e026e4cb571b91296652c8c8b140a3cf47f48cbc97d329645024fd794b23f5a7a7cbe91e9d3cee5598f229eab29647aa4ad594b217fc56a8f3b1d1125ce52c89729daf3b5c62b4ee39dc638b2630cbe918c12af652c8abc9bf729646fd4dfd94b237f2721ca591c8538a652c8e289b1f29646454cb99972315a63bca5918ed2c4652c8b109417273c28081271d7a1ee44fa8d169a6b263c7a54af596ae272c7574d41982a2ee45258d409a2b296468a8af517ce33f416a8b1106fe31bc5738f391a6a29645748a391fee405c3dc88f518fe2f9c588837f18de3d447d48c8713c207146048d0b1f9e2d5c5728f589a6b31e46948cc50a8607146218c869d7f2d7c2e38ebf12fe3632636cfab0a85310e4fe8c429a2b315c57a8cfd05aa27846668cb91a523e047d48b571396140475781271b912bd667e82d5133a2bd452c8cfd05aa) (ReplayFast.packedGroup 6 0x30545dc8a93152a3d947968d630016253c6568d5916263f2c6198d4517c233242b68d3f17b6299c4d48d9496132c245cc815d1a56002c68f8c771bda2f245418b1106fe31bc60a8bb91496176479986191bb2321c31e88fd1a8a332263bc9811a752b9e2b98bc915062ba451c8ff7202e1ee4588837f182a2ee45498a9519fa298462b8a4b0bb21d9c6ea90010cda00446858c0d182607147e58ded186635145f08cc90c7a2f325f7c9fd17922a0c63f8c8317de30545dc8ae718aa323c63b8c5d1a9637b44d481c50a86300451c8ae9191e31747478bc91506405c0608c1517722a5c5488b9902ba34ac0058665129e347c6568e6b180a2c4c7aa8c1517722f245418b99191e31740ae8d2b0016347c62c89a7202e2bb47ef80c10d3a2f2477d8c8b1f7a1d9c4828f5f1f52275447e887f1ae225e46bd4fbd94723a3c5e48ae91ece38ac30c8fa911fa3ef2576caed17922e6460a8bb915060574695800b195a3a6c5ef8c591fbe405c060869d20023d7c4ea8fad1f5221fc77d8d7b1ae225e46454aed9e663d9a7aacf5515da3d347b38e2b1496176430c8dd91f52153c31e88fd18d6318c5098fa695db2f245418c1517722a8c54f8e9b1e663d9c5768ce91a8d30067c08f211aaa357452585d9173e1d9c6ea8c0112a600441188c05182630dc7a689ff169e3d545ef8b8b156e3e527a6cc7f202e2bb45bc8c691e9a3f6c5fa4f3394963cca800c15d149617648004e2590fe030477d8d7b0ec2322a6a2d0170f7232027e5cbc916220dfc6378bdf11fa3a5c4828c869cbf30545dc8bc9173234ac4a78e5f145a3f2c6db876f1d4d3e3e5e48c15177202f47c74f8d979a3322530cae914722982584cae9147230545848e2b1d1e082c7c64fad95ce31545f78c771a9637b40e2854317922e645418c1517720574695800b195a40441188c3718fe320c80b8327120a3eb474b8f5517be1f946348b5516d6276c1ed8da09c072d6c7554fa19aaa3d9c6b18f80959f3c843864f63856a36d2636cb1106fe31bc0b286cd18da3d8a7d5cb1106fe31bc6628f2d0a863f247d54c439886321a694cbc917422c441bf8c6f182a2ee415a84411ece321c54581c51a06342a81bce29156a40da689cbc9182a2ee46aa8d5d1516292c4ff87671a252f265e48ccd1a522b3c7ef8f5f139a27f40b280311f421ee42048e0313ea3af27d0ce031792333469480311f422b3c7ef8f5f139a35147d489e1197230545dc8ae718aa125c76b8f891a0e31dc62e8d4b19fa35547b38ded189e3e045d185f9038a18842a18e2516a230dc2b48c469c072b3c5e48ccd1fbe3d7c4fe8d29139a26c4701881d0246266c4eb8ecd1a993e865e48ccd1a522b3c7ef8f5f139a27840e08fa1024e207466a8ed700e627f40b284db19423f627d0cbc9199a34a40e08b5f159e3f7c7af89cd1d5d2f266a28acf15ce31545f7901718fe049c5e48fa1179231fc56789e1190634347ac8cfd1c5a31827d0cfdf1a523ea47d08faf1ebe352c62e89cd1bda35547b381c51f02150c7578b5f16a230dc4f08569173630545dc8c691f0617e4623cc47129e3a824c0c071182938b680b87b91c5934364f08bc9202e1ee463f8acf15ce34345f38c5f13023d8c4fe8f391eb534366868acf15ce3f3468689e11792405c1938c7f16220dfc7f18cc50a8607146f68d4b1ba62f5c220837708fa31a46488e8b16be2dac0538d909ba7374c6868acf1c8d3f3663c8c611aaa3f347964f5b82ca136a723cc151772207c7238f5b080614ac7768dfa9ba727847f18d0d0e8231fc6418bc9202e049c6e98741103e2e046688af51e5a2e6c67d4dd397e228246e98bf4988f2e546234fe39a1a31fc4f08c83202e1a747018ae914722b3c7fb8b1106fe30545dc8c5d1d1e35547b38de70e823d7c4e6881f1a82342c0e28ded1ba62fd45048bf1086236dc2958697190a35647358c051fc63f14664816519223bec6b88da38ffe322a6e9c81f182a2ee45498aa315222a7c55a84031b5e14ac34b8c851cd63f746e98da2970330545dc844f1b6a36bc21884031bf9350660a8bb91a8134364f08bc918fe35145748a39159e3fdc588837f18de2b9c6438c9f038a150c6628c5d18f235547b38d0b18be2a14686498193c231fc5678c5f12d235544c08c609ecb082c60a4bc998fe35145678b1106fe31bc573803118f2318469489e1198a33f46aa8f590a8625a40e28c5f190e3f365678c6119fa34a47ac8f67182a2ee46a0ca851f6e3502701c9a7182935165678d451fbe34a47af8e03202e14047e64e03982a2b3c4d28d451a523f7c7af89cd045e262c2808e031a8a34a45678fdf1ebe2f2462e85011f9a125c67e8c4f133a31dc6a58ded038a150c6aa8f8113ae3d9c4cd89cd045e262c4d88f65103a048c66a8e5700a60df46b889791d9a35ec1408d4c9ecb278465c8501173630545dc8ae718aa3d948118d07186e30e46b182b51701380e64584b71c0638bc72682e913ee3af27e6c9cd045e262c34e81271f9a34525e4cd451a522b3c7ef8f5f139a08bc4c58bc913c2401c4d0899f19722cec7c485011a6a1a740938ebd03c225dc6b84d459a8a33147b88ccd202e049c34e8acf1d7e3d9c630850120fe2b3c66690171d7e3d9c63081271fce3b8a83fcf5f131608bc4e68d711d7a25dc68a4d45999a405c093869d159e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca4605903f1f0235745858c5c98f738645308c4f1fbe333463d8b0b18b93f7e70c8a61189e33347ef8fa9103e3d9c5858c5c9ecf2f245418f671f422e7c3a08d931a02002a7efce19199a3f7c7af898b13aa27f460a899b15263e9c4eb8a370b7a22942a88ecd1caa35346b88b2f1b4528de70c8ccd19723f7c7af88fd15263e9c51b8f8918ba3e844a78b1319a23d9c24b89d513fa30545308c4f0812136c0268be7197e2e0455b82b517da191c6834a379c3223f466689991336262c4ea89fd182a3f7c51b8a2d0d3a03043dc8d7108121ffc2f98de5096e35ea549ce19199a29846278a93152a1df4084856d1bbe058c6688fa11616317260acbcf17922a0c70c8a61189e33347ef8c1517722a4c51b8a95183628b40b286cd0fd62bcc7d48fa7011e186476a866d181a04246ef4c7b9792186463d8f8f1aba3e0263dcbc9150602f463d8c031f0d364e5e487e51b2529865e48e19199a29847b28f811512260469d8bef1c3233345308f651f02260469d8d63001635646688cfd182a3f7c7af82ed13aa2f2454489fd1e9e32e462e8f890f722a4c54a840909b62f845f38d750c523e9c2b68bcd15ae153c41e88d31fba37f25f7c8fd17de24147d44a619c3233345308e19199a315c6f88f8094c329845858c5c9be337c45e44bef97922f7c74b8cad0016358a70cce1917de27f45e48c7f1906405c3dc8a39191e31747478de71f76317c6b18df1129e33447af8b1313aa05945c082b518d2276c06e89e909b53eee6478c5d179238645cf8bef13fa2a0c63f8c83202e1ee460a8bb91f7628e46478c5d1d1e379c5748e1917de2f245418c7f19063fdc80b8b1106fe31bc4d38741056a31a44ed8fdb17ea356c6aa8f5f1a16275462181c4934f28e45748c8f18ba38645f78ff7202e2c441bf89a707ca108c7a68c6d18fa327c70c8bef134e0f9480b8ae914723fdc6478c5d08463d346368c7d182a26a44fe8bc9150631fc6418b1106fe31bc79090170d9a23f47124f21990e07146858f211aaa356c7ca4c9f992237b464f81c51a16274c7e44fbb9f02274c7908d5514960b147dd8d131f522f7c6a5c6cd09b531b65e48b1106fe31bc3b389051aaa31b468581c51bda321c64888fd1c49269e60a8a3915d2323c62e89a7134a3a3c6f38e1917de27f45e48a8318fe320c7fb90170f72030434e8b1106fe31bc6208d4b0ece24146aa8f5f18da342c4ea8d71038a37b47e58c8709b610247a58be713b628746458c6917e225e42188d7b152e282a6a5cc071882319460a8a3915d2323c62e89a9134a3a3c6f38bc91c322e7c5f789fd150631fc6418ff7202e1ee41338b1106fe31bc5dc8e9b1b4a35948028bdf05a235547af8d0b13aa05940e2840909b637b44ed8a1d1a9632446348bf11d161f9467a8c8702d63efa647cbc91c322e7c5f789fd150631fc64190170f722c441bf8a93152a323c6628543038a37b47d58cc50a8607146f68e1917de2f245419017018231fc588837f18de30545dc8c5f1f6e3e6c005894f195a2c4c7e58d41190e1b345c08bd703a6282c6c44fab9e5a274c7908fab103e24143a08c7d1b560f943a38bdf18ca303438684db19c62f843cf8a631f192e062278bc9173e30545dc8db7170210c4533834f107a37f48368db297e72f2460a8bb915462a7c74b8bf31a8d37c654187672001386670c8f6718ba323c70c8f6718ba2fbc5e48a8318fe320c60a8bb91be231a47e78d9718fe2fbc6f88c691f9e2f245d08e671c323d9c62e8cc50a8607146f68a831906405c1338b1106fe31bc60a8bb919ea10c454b8c91164a3e5c1ef8f211e5a3cc47db800b089e3d5c6db8c8717ae3efa6cbcbf114122fd455a8403174e3b0c7608fb71eae365a54bcc1517722a5c54884d70d0632246db4df197de38647b38c5d198a150c0e28ded1cce37c45e48a8316220dfc60a8bb915262a545e787eb199215b408488a31bbe3cb40b18b9902ba33446954df198fe320c80b8df1202e3f6c67a4df197e21ee46504e1997de27f45e48a8318fe320c80b8c1517722a545488a4b0bb20b146ad8ddd17ea19b44a98d1f18b63ca4608852b00aa38645f78bc91506356c2ec8ddd0cda3ca42188d1f182a2ee402a8df1034a302c81f852b0022304c62d8e3b18fe2fd416289fd1906405c3dc8267145a2e847e78fd71bc200bc3b78bd91d4e08c47a388ab17be2f8469489d3159d34a65eb8ae914723fdc588837f182a3cb46858c5d038a34a46f689a51f45386663489db16ce38645ec8f2a9f473efc6484e6797de2f245418ae9147231fc80b8c15177238ac7478c5d1cce292c2ec82c51ab637745fa866d034a3f6c7948c0b18d23e8c81f8d969ccf28e45748e2b1d1e31746628543038a30544d38ee317de27f45e48a8318fe320c80b87b90d3a2c441bf8c6f177228b47af89d502ca0e6c7968c5f02ba3e6c7db800b089e399c7ac89db18d23d5c5ba8c871db623f42048d71143a2ec45f884311cbd365e79689d31f553d5e40f84411ead3d664fe90170f7203744f484da97df2f245418c7f190630545dc8bef1eb2365c5738c5d198a150c0e28b0917de3d6463f8c831b2e2b9c62e8cc50a8607146f6901701822f24588837f18de35144828f65190e3cb447e8ce11ac632443328c051e9935166f68ae718ba15cc5e48a83202e1ee44468b1106fe) (q (ReplayFast.packedGroup 6 0x2a9e70c8aa69bdf38646f74c5198a2400a5b9ce1916e530b670c8c2c9c4738647114cb79c3232da625ce19189535765bc8f4500ca1fdc6dd4f81956a3b2281fc15d0e7e3a8a6e3c9e11b8e32e26eec64b1e91333e5258cce9ab711b461e501d8a924072794c8971d253c5655a85ab1e292fce59788a5131a353274bc2151fb9417e233905e982f11046974e61a0062a145478cbd18fe278465c8497169a2d9c5b68d0718a22e3c5598c311e613bf603d8efc98632dfc6184c1198221c325c7c9e1197217242ad8ce49ddf2acc5d48eee94a332f44998f48986319946188a4d14a22e3a608ce7b00e5401670c8f410cca358a666cab315c23a4280eca87203931ee70c8cbd1982278c7b5837f18de31cc2a18cc518ba3a3c7158e06994f32f45eac01d1e91373670c8cbd1982278c7b5837f18de31cc2a18cc518ba3a3c6f38a5515e7295c5798afa953f386465e8cc114662bbc691905120d5392670c8a5714aa392257acaa315e9270e4eb8e7e9ec32c9c1058f7a9fa316ec7e84f6b997a3b5c5f44a218016347c51d4d619d1a2fe457c90431ee939fe40e8123152b3b346a64d578e7e1ddc7514b7b9d1e38ac8394a7f8a561a5c68f906092e7278465c50619c323d042a484171bb629f48304afd956e27847a48c8315fa31a25fbce1917ce2f7c55b8ba5174e16043f284470c963d244f08c8317e2287424d878b17ee3bd44b980bd173a05f4546904d14fe002c332894f18161f4c738881b14de29d46da8b8f14d6355c5bd49739c323d2457f837f18de32f43dc89fd12da2c3c4e78409179e2ad42018fdd0d2e10e46d74ef59dea400a5fbce190c963d2457f837f18de32f43dc87e517be2fdc4f18c7314692fde2c0864b088e2e9c5fb90031c32153c41e881f1d823bdc7384aff95fe277c4b94bf7a006277c698873f080629fe5d38daf089e1a5c6688ec914fe335a51ace1913fa25b46858b0f1636273c20481651eea30ac515ca2b146a2bcc5fb4d239c32278c65b8ff720193d267a49002941f283c50c8e3199ca32e2704ceb114462d8c70482c1089a266c74289fd01ba06ac3ec905b168638c2704ca2316c6354c4cd8e089d8b31e47468a5714aa2fe48354e0794ae29548354e0993fa2cec4c88e091d9a16f47628e069c1326444fe8b3b1672394c72e8e090aa23b160d580dc9c233b147084aa396c6049c0918cd50e9e278465c899b1d8a2a8c4e989fd1a462ce44c88d4c95472a8c5ef8cd5024e2a544f08cb900e6274c64989fd05ce1c32551ce192006049c65e8c7f04163a244518cd513363b144f08cb9152a28646728ed717d20dfc63789e318e6150c6628aa3198239fc410874f092e048c5b18f9d1ac2341c5ad899113a627f47558d4d14422d143098da09f3b29e45d38ab5042a100c7ee86750f0212fc6cf8d9d056a1dbc57c8e8d18f23cbc7a38cca95233a34781cbf91ee92a5654a812713c23b5c40e8cdf19722ccc73f882119aa01cc24b8e571e062a446b08d071f3a2d6c5b38f6b1ec22f640d589c3153e11fc6d089f118652a7e8018127197a3b5c5f4837f1bda324463f89c3153e31bc73f8821008e321c6e6827317aa17846d08bdf0ff231445598ae11ada16a407c8ca6938739fc41089ea953f39fc4108bd713d52a4670c8127197a33045518a951dae2fa41bf8c6f13c631cc2a18cc514f22a445fc8e8d18f2264454f4a91824e278476b881d19be280465c8e5717862a4403a8c9313863f7e59e8e1e953f400c7818ded024e32f44f08ed7103a337c5008cd513363b1465c8cbf18fe2fa41bf8e5702462d8c4e98c931a9a287c5a28b3119223dac6288e8912660a2456c4a91824e278476b881d19be280466a899b1d8a048c5b189d31a9a2cbc8394a7997462e8457c8c791d193c0e70c8127197a278476b881d19be280466a899b1d8a2a5465c8cbf154633045b18a3315de278c65b8ff71de2411c8068f03165e263c57d8e1113a229e47ba4a959146049c66a874f16b227846918cb89ed7280409389e11972395c7b585f51c3d2a8e4cd8aa2a0e7295c52a90729547272c66a8ec502462d8c4d889fd132235327a4cc7f1e912cce55b8cbf19712bae0388f7a99a728347d88cbd17d13de65068a111ef1418e2a4906294071fdc1378a029dcf31a47738be896531ba45948cd295bf400c54e8c5112e62bfc63f49bd8b563a524e1c9c3137a2b7a69cca85044a34e2646c207150e3232840c991164242024ffcb9f151627fa7f9caeb1fe526564ca8b3298ff31fc2aa4d5785aa355a799ca871e654006542900099df143c6774b15882e2c527fdca4b1ff53f964c78fe49833092c60c504d951a41327a9c6131ea53fbe1e38cf8938b2ca44e2507985aa41e2814ca8320512e565ca8fee944b0d1c5124f2f95063cba5e4cb5d13dd3be64fd8ef8960f2e5c5834c1d9516307250fc3df143d3e6e5448f9aa01f2a248074f69950a3da276eca891db9313e14482b5101210c42958db6931326240548d518d5e3812527ca4f14a23542578c9e11b1e2bc42aa50039c32400a530c94f18e236727a3ca8317263d1a7dfc3df1f7d38664f08e1914c2313c5e48aa3152a2a4454f8a831fbe31ec6668767200a19b44a980111a3e30445898c131cc214ac60b8e971a8e2fcc1448f28999b38646668a61189e3f7c5e48a831ab617646ee866d034a) (ReplayFast.packedGroup 6 0x2bee6608cbd11ea2c0c1bf8c6f160a150c61b896d169e06cc57d4a2593c237a46608ab717ea2a8465e8edf189e3dcc7154cb19e36002c5178fc7160a2ee45758c551962342c624899b13c237a46f38cc1156e2fd45dc8cbd03d63b7c4cc80a9144a2d1c7028989131a28ac34981cf203638aa658c9e119822adc5fa8bb9197a349c78e8b3d1e6d2bae4f08cc116060dfc6378b050a8630dc4b68b4f1a4e3c727e3c9e1154233047c18e829e3b330465e88f513a63aca517c9e11e362ee45508b0306fe31bc6608c83197a3b7c5f88a2f16962e745d18ba11e3a3bdc7e3896d18aa37a47158b2115d53f1e6608cbd11ea2c142a18fc7196230dc5874f1d97723c7458285431982331465e88f51bce2c6c6f48d0b1f8e31e278ec439198232f40938b0306fe31bc76f8b051e3a28ac4b68d0b161e266c4cc8c491a8627348118fd10d2528be5508dfb174e2e9453a8a6f1bee28bc10a880917961f4c55a8ec0945f33045508dfb14de2e9453a8ba71bee2cb45dc8cbd1ef63bda78ecbb9198232f447a880908723c7451589d11aa53a662ad8a851d4932c64f08cc1197a23d469384ed1d693c6e11e8aa1172e296c78d4b07954218cc5834c1f9722307a57ecb5b13a23aca535ca7114e629ac53682129b870e946e1497d8b223e465b38f90954327846608c69154225f457e8cb092fb27846608c6912fa27843098cc1197a1ee464189fd09b61c340d58e9892fb27846608c69160a150c66289c913aa273c4be8a2f1dee317c7358a6f14e229cc6104e6b9456379c6f48c791cd6002c81f497d93c2275466089d3160a342c58d8a2b197a29bc5398a2f1dee3f6c4be8bf4945f27846608cbd0f72320c7d8857317ea32845174e999f822fd455b82e717e139ae5cc8aa514e22a846568e6b1d32403c6a34c1593e230ca7dfc4e11f7d41ae4298eb69973278465c4e3193c238c2577ca49148e084a519ca3315de41448354d7390ae35ca6e0c0651b81378e62083e51b5126b64d68eb29dcf2e8c0898d9c95f7274c75949ad935a3aaa613cc2715f53fae7f58cb699bb3a9452f8ad297f73a345fc8e06983f2a1460f4f6d844a3db26dfc24b1b7d3cf65548c309a3313d41448d189977363c65d8f3d19422fc25b9ca5714aa2dca6d1cc6f06fe368c506897315fe2ea45fd8c6f06fe2bfc5598a0d12e63d7c549866519b92fee5fd8f7c92e727847738972941b2834637837f1bc631bc1bf847b15fe2eb460a8cd119b9378e4ce8af099bb2a1481f4a0d98de0dfc4f08da31ed61ee45068a1717d23df462f81c919ba3f0c7b54cdd995227ec3238fc10c2606ac26d8cdd13922b446f1844f19a2355a529ca53149a36f26d1cc6f06fe3dac3b78219195226744f08be918d23f0c637837f17ae26746c78f3d146d27ae5ad801b13d528de7b583271efa278450b899d17d232ec6348f5317e13e9e4f08f6b17d22bc47e18c6895272eb42018ec892bb25747468bf920e534f648f8a5714aa34f260acab108063b0a652c9cf0a021ee40938ca49e073a3421c8f029ebf08541448f7d92e627847bc8be915e23df46414aff95fe3d22680c64b15fe3d226c9ccbd198229546568c2f14ae2dca840ccbd13c63dac1bf8c6f18e6150c6628cc108da15245484d8186b236226c1c5f5125e01ec0388d829c5f2c8c4c784b71c5d28065008d809dfb3bf473d90809dfb217c77e4fa1958a2da65d48f48992b0f7c64a49dd801632b45d48b9d151e29445448c2f18613da65d68c30996b2d9c7194bf796963dac1bf8c6f197a33044f18b5116ba2fdc6438cb71a462a7c6258c491de21cfc30a82b5196a0bac6058f68996b263c59d8b4b1ed60dfc6d98b79196a38ba5fbcba717ce278c7b5837f18de31cc5fb84411b3a001463289dd1616342c6248ef10c2a04ec4048d6493bb0014668873f150a2b4a740cf6b06fe31bc4f18e809e2711043418f129d0337745288c87161e32dc6124bfd997a278c7b5837f18de31cc2a18cc518ba330448f8b7b16163b146e68b8f14a23e6c5fe89fe9b7f2a345694ac59b3a2b146df4aa395462d5c0188eba99cb278465c8289042a3392548cc7915213cbe5d08f2e9d072e747984e8786b2125c4f08cb91f522ccc5f68a01096e3a1c7418e81131e277425b83591d0a3a046bd849713c232e47d48b3317da286c1ac89f31865277623989dd0a7a35ea66ec64719b93ea67d48f530d9a20847428ca09f531b342bd83590562328403985511cf62a6c7d4891f131e12dc72d4fa98d9a32840398e7b19aa266c2de8ecd0aa2229465e8c7f0b8e3a242bd89fd141e0d644f18f6b06fe31bc6398543198a330454f8ded1f523b145b48b0b16c62d6c4e99003132239727b3c9e31ed60dfc6378c73197a33046858c2b1de23dd45cf858f149632327d4c359139e2d7c75d4b0b9ed60dfc6378cbd198230ac7034baf975e1f4c7644b699b8e32f47b5837f18fe103c6488baf0fa62da46288ab11d92199439f8f9a96d32da40c48d789dbb32b476e5003968a0ac46d04e199ed60dfc6378b9d174225b45874ddd997a3772731ce191cc541a670c90689bd738646f54c2b9c3230aa4b6ce1912d941de70c9076a0a338648284d059c323412676ce1919d93d0670c8f409a6334c48014e899d12400a77bcef7200531ce70c8c729bf338646fc4e279c32389a738ce191ce1))) (q (q (ReplayFast.packedGroup 6 0x2b724f6c4b71c5e22b417489ed1b1140765259062a06b13744a4898f165e266c09190351cfd34161db815d1155356e2ba8d5a9fff2a14662815d1ffe33045998a85092e39a468f815d16e6341448f83b7203a2ab466089fd1336184c2bd8bf30c26263c59789fd13362d7c4e789c319f12fce63c8e8d17f2275c7ba8f5b13aa16f47668bf2955b341c5ce8ba70ab629cc6ee8665129e334478a8c711bf2367c4948aad115535de6538ab5197a3d245d689bc94e72e742ad8ad297f733045fd4d4b98fe30cc3dc8cbc9e6b17247984b1b99822dcc0058c0e94e32d5c4e589ee9a1f33445698bb91a1d3fd659589871fe92c066f68c4a9b7f2e6c6df4f5b93aa27f47ad4b03901232ba519ccc114652c161cd8afc948f29145238dd497a733040028c650ce620245b984671ac93ff67bf8bd31ff92a866608ab11ce12ca65428eeb801640fa515cc7f1d1129be16c8f809d2f2b544b98e9715e128be63985429cdb2adc5fa4cc1998232f43dc81271cda27f451789d314de00c45ab870d13ea2b6a537ca6f145639b44e98a2f13fa3bac5948cad15422c142a18cc1198a32f43dc8b0306fe31bc5808a711bce2c6c6f48cb718f22e8479a901117be352c6434a2b945639b44e98a2f13fa3bac5948e69198232f43dc869d14e229cc4c5816501ba2f841d18bb1073635da736ca6f198239b45828d0b163628ac4c58b0306fe31bc4b68eeb165239a46568aa1197a1ee434e8a7114e627f44ea81651a4e29bc6608e6d160a2c0c1bf8c6f1dd62ca47348cbd0f7229c45398bbd006228d45f083a314d21ae2693cb0f1e6a2f7c2048d7117c22ec41d14eeb94de39b46608cbd0f722c0c1bf8c6f19062c144e48eeb13922c142a18cc1198a32f43dc88f51906349c5418c7913fa28bc0188b570e1a136c755857314463de2693cb63139229bc6608cbd11ea1a746f48de71456262c1cd8d2716722d3c4fe8165145e2c5c4c28d771c123ac476589af20d5349e5378de91bce28ac1cd89c9198232f447a8c831d66354c6938bf11a9e3bda775c96d1a162c6c5418a2b13fa2c3c0b280310812136c50e8eeb1ef33bdc6a78bf09c2f278447a8b6313fa274c6a98eb31c1e06cc7688e1699733de465c4b3393c22cca7fecffd1971349e4f08d269f2b27847ca4f7f9efe32e2649cc9319713f3e4f08fce9aeb35d465c4f8393c23e0a62fc9e118bd2fd64f08bf49987330c65c4bed97da32e2641c9e1190532fe65f8cb8932b27844ca4e1593c2385268ec9e11c2d337e4f08cde9dcb3b9465c4d079a0e32e2634c9e118d129be4f08cc11906292c5438a6f17ea28245f88b291cd229c45398d1c94df2ca45378a73203d39b65428e6d165239a45388a7314be29741094eeb93c23304641849b068e3baa736ce6d14de29c45398c209cdb39b44f08aa119823e0c5ce8e451816206c3328a85151e2ca47348cbd0f7229bc5388a7302ba29ac35c8be1206e27845508cc11f0632f43dc803d156a20f45fa8de11dee2bec76f50379cde0da40a08fdd1bc22fd477b8edf15f715cc1a38de915f630ca736ce6d1bd2379c51589e1150a2a846608f83173a39145948e69197a1a745388a7302ba40dc1098ef717621abc6b94e6d93c22bec5508cc11f062e747228a85165239b47348cbd0f722a945388a7302ba40dc35c82131dee2f842b6857318663a7c1a38f8495f72ca46568aa1160a150c6628a7117be00c463c8a891e6940de605881b0cca2a8415a8db7086240da594cb291dee2a8457d8b9d17462e5c53a8b0306fe31bc4b6820b15d529d662a8de91dbd2bee4f08afb14de29d45508f1d174e2e946fb8b2d1982320c55b8bf1156a2ca477b8f1b197a2a945388a73179631344f08cc116523bdc005823d160a150c65e88f518aa30946b18b951a1630dc69384ed169e082c75a4c4d9bd2379c7bd86af1456292c54385d9189a40cc62d8e4112a60e8c8108dd895f727846608c831e3a2adc5f88a6f14ea2a845d38ba51bee2ad45948ef7197a23d4581837f18de16dc5bc8ec11dbe2f9c7c18de918aa25b44e9820b1c113c765948ef71e361fdc137800b047a1dcc5508dfb1e3a27846608dfb17ea2c0c1bf8b0115f63f1c7f58c549f8f27846608dfb17ea2bec0058fc716523bdc6f48f369e3b3c745d58dbd1dbe37a462a8b071f8e262278ec9e116523bdc6608bf50bea37ec005823d197a2c0c1bf8b071f8e3c746f68c9116de3be276fccc1197a3b7c5bb8e2a9b7b2de46d982d1193236f42308db89e3b27846608b01196e312c6248d27169e082c78e4feb984a28947f54f379542330465e826716060dfc6378edf16022ddc71585f91e6e082c4d28c4b1bda321c7df8c909e6f26442fa8cc1197a2c0c1bf8b011f6a38146488b471bda3cdc6254afb80163f1c11e8b0716523bdc5508cc1197a3b7c089898918aa37a457d498996060dfc6378aeb041625b257dce2b16ef01c45bb4a2596523bdc2fa8cc1197a2dbc77c4b2993c23c6c0058aa119823f3c5948b9d1c892ca64f08aa119823f3c78d852b160232c45fa8dfb086236dc5eb82b50d0611045948cb71896309462a8f2514492ca66608cbd04ce2c0c1bf8c6f1bda321c648887f16de2ca2658cba7156a100c7604a2f93c2330464181b30f163baa78dc9e11772002c6608f1b145e2adc5fa8fc719623bdc57d8c551449) (ReplayFast.packedGroup 6 0x1b3447e89fd13362cbc25b8e7892bb33048398b9d17ca3a144dd86cd11fa27f44f18f6b06fe31bc6398543198a31747478de71332266c4ae8ff3165e263c25b8a2113aa39e2510ccc11d1a2fe45fd9073197a31fc74289bb1d122b2c7ba8f0314962a341628a21209939e673b89d71c2139de73b8e791cfa36246bd8b2b16461ccc6e75073998232f463f8e8513763a246498acb13fa3dac1bf8c6f1336125c4b68c2b161631548398b2f131e396c4eb8cc113aa3a146498f6b06fe31bc6159073096e263c59789fd133638445938e7c9cb73c0c7ba8a4b150e0b1451d80111a3e396c74286cd1dae15ec3238e871c29396e6098d071e0a396c6588b0f16962fb44e78fef16ca39fa72dccc1197a3a146498f6b06fe31bc4b68c55185641cc4c78b2f161631fc4dd8e8915961b3447e89fd1336125c7ba8a4b150e3c0c1628c8d14762c3c68f89cf1cb632c47cf8bed13ea2d9473f8ebc9377125c24d83471a9b2ccc5f64e8599822b2c7b5837f18de125c7428d4d137627244ea89cf1fca283c7d48ab51a0e386454a8cc11d0a35344e784971fca3ea46838e19141e2e9c55a8ba513aa27245658c1514a2370c60e8acb1a9a27247f28a0f092e3ea46838e85139e38644ea8c1514a2364c24b8fe51f52341c5658d4d1392273c7428e190016297c7524c1d9c8a002c6688c31195a3cbc6fc4a9598562c2c54a8f751496081c60e90650cea153c7ee4dc394a23c1c656800b1f373e6c52f8ea4982b330455a89e31ed60dfc6378c730a8633147628c791d1a2fe47ba8a4b021a391400586651a3e3f742a78a3a9fcb33046a689cf1d0a1b3447e89e31ed60dfc6378c730a86331424b8b3317da3f945a58e191a0e2d9c60a8b9b17323b1463c891f1d1a3a1c57c88211b8530566608cbd18fe125c5998bed1d0a35344e78fe51c3230547448d0713aa26ec3668f6b06fe31bc6158b0b152a41cc7b384b71c5d3f96660849716662fb465e8d4d139e27544dd8e851ed60dfc6378c7f1fca330465f8cbd1a9a273c4ea89c915961b344f18f6b06fe31bc6398543198a31fc798800b1a3e27b45658cbf1e6235340058cad192a33044ea89c90d9a278c7b5837f18de31cc2a18cc518ba3a3c4cc8497123e40ec74e84b714a23c7c7178d06992b33045b949ed9d8a31e448f8e8d17f23dd45258723021a28ec6ea82c50d563a244f68af89fcb25b46158b0b152a31548398f75149632345dc8f031d1217d47f24d8199823a345fd8f0317f228ec7ba4e2f9c5e0e941748d809a9b33047428acb197a1b3447e89fd13c63dac1bf8c6f18e6150c6628c7f13363b5c26d85bd114a3b346a68c95198232f44fe88fd0d9a136c6a688a51d0a2b2c4f18f6b06fe31bc6398543198a31fc24b8a0f1f52341c70c8f9d1c5e29ec48f8e891d8a2c2c6588a8914a2364a7ceccc11d0a125c7d48d07197a27f447e86cd09b6353470c8a0f156a286456589e31ed60dfc6378c730a86331463f8f9d13fa23f436684db133616f476685511ace125c7d48d0713fa23f436684db133616f476688a51d0a2ee43578bfd13ae2ab26b3c9d7132223746b38b431cb93e7674484031f3a3f745288665161e25b439f8e44992b32fc66f8b65192a2ab448f8d231d8a2c2c6f68a8917322a3c6488e611e6238cc3878d7918a22acc5708c309a9b33040398e7719aa266c2de8ecd114a1b3447e89fd13c63dac1bf8c6f18e6150c6628c5d1d1e379c4cc89b11cb63fcc75d8b371d7a35344bf85bf1af529ee0388a7a955b27f4597898f1a993a166608cbd0d9a23f44fe89e31ed60dfc6378c730a86331463f8ed7092e2f0c5b189d309b616f445285511d0a2ab472c8a9517e627f447e86cd13a6136c2a88e5900e639ec2de8e371dae3ea45ad8e0319be26b475b8b6707b636825f9cd0714a22fcc4cd8ecd13a62d8c4fe89910b2239745a28e3297e72fb470a8ab71c12228c5f98f9d1d113c367868e32959732f436688fd13fa31fc24b8be715963a246728d071f522ccc5f68e1b13a6136c45285911969386e65e8c7f15963a246e3849719ca341c7d48b3317da2f9c4fe8b670d9a2c2c48f8e870b22386a565ccc117ce1b3447e89fd1ed60dfc63789e3092e2b2c7d48d07171e2fcc7a884db1eb630cc4dd89c913a6013454a8c4b18562c2c5288ded1eea3c1c6648a4b040e18f48324acb97ce125c65f8b33158e2b2c5f68b650bea30545c7904111fa27f44e78f51114a01cc7198cd5167a3aba820ca9514a22a0c60a85f516ca32f44fe89e31ed60dfc6378c7318fe266c82085bd114a15447668c951c66396459e8b4516da31445728ab31a1633044fe8f6b06fe278c7fb8c25208e31545fd9073202a263c0328d4d1922274c580504199821b3447e89fd13c63dac1bf8c6f18e6136c7ad89d31a1630ac5858e19208e3dd42ba8c2f0e4641025f9caad1982229424b8fa91a0e3dac1bf8c6f17e626ec4ea89d3152a25b46158b0b1c3231547ba891f1d1a292c6468e2f039e2be25f9c5511cb22fcc4cd85bd1d9a22944fe8b2f131e275c6a64bf3923e2c2c1058e08955b273c72d891f15462c2a72dc07319aa15444c784b71fde2cec72d4a9599821b3447e89fd13c63dac1bf8c6f18e6150c662899b1d8a2c3c48f896d165e263c4e984db0b7a2a544524c158d9a23f424b8d070b8e280434d88a5182a)) (q (ReplayFast.packedGroup 6 0x2e3c58589bb16ca3c346964b8f99823a047b5837f18de32f47428d23190e125c5008d0714a22e845418e9b0cea3bbc7a44b0b892e28046838e8114a22e844e48b0b1d362e3c656800b1d4a297c72e4b0b93a63a047b5837f18de25b45858c5512cd397624b8a011a0e3a045d08b8f15a53a0665e89fd18fe266c74089cf006239747408c391d0200c44e789b113fa266c24b898f1fbe39fc5998a1d0062273c67c8b33143a263c5078031139e26c424b8a011a0e3a144fe899b166e2cec5fb8e11114a39f267cccf919aa40d40398f9e9cff2fb45b28e7f1e1a38442a88eaf1d7a2cec4fa8e7c9fbf125c74080311fbe2d9459b8bed1666335c72b8cf899af00c44e789fd0aa20b9c3864fdf931e3a0401889cf136227f44cd8ed71cfe3c342a884db0e1a06ac17389f51a3a3f7c56d4c399982283c48f8b0b1ed60dfc6378e851a46321c5fd8c5513c631cc2a18cc51872125c5008d0719ca2a145ce8c5d1d1e379c4cd89991fe6273c66b84971402341c6ee8cbd0cca3bbc7a44cd799ae41345dc8d3d131605946bf8ff1204530e624b8a011a0e37745ce8a8513c63dac1bf8c6f18e6150c65e8c3919ee19947778f489cbb3a242b989bb09b616f403985511d9a335472e8b3719f139766608e8513fa278c7b5837f18de31cc2a189b1139e00c47868e5d123e348c4c58bfb190e3aec5518dcd18aa2d745a88b0b207231ea73ece7d12923e7a507c9cf15453a0666084971402341c7428cbd13c63dac1bf8c6f18e6150c6628c7f1d023b14587891f184a32dc6f68c87141e38645b18c931e1a416c55b8bed143e324428b8bab1a5a3a246978f489c3333045078f6b06fe31bc74289e3161e309465b8c8718e6150c6628c791d1a3b1448f84971402341c7408e1912da2e3c5428fff092e28046838cbd1e6a19947778f489fff38c47ff8c150a1e3f4457c4d2d8aa227f42b98d2d13d2136a82dcb2f131e32f44fe899b16c6416c64984971402341c63f8cbf1c62382455a8bb904163a246728403103e11046994a0f99823dac1bf8c6f1d0a278c5878c25196e321c6398543198a31e47468bf91d8a125c5008d0713a6283c6608f6b06fe31bc74289e3161e309465b8c8718e6150c6628c791d1a2fe424b8a011a0e27544e98f751c3225b40868ffe941f283c70c896d1c6206946058f34941f27244ea8a0e9a9b125c5008d0719ca32c2507d01d1ee928066608e85197a278c7b5837f18de31cc2a18cc518fe184c5008a0f1a9a27244ea89d3139e3bf465e8d4d13a628045078e8513c63dac1bf8c6f1672259c62a8c2512da32dc6439029194e19d478a8f489dfb3b1463c8b0f1d1a30944b68bf9196e3dd4643810d203a3ffc68f8b9b15f23bf47448dc716514076229901c967332f46a689d313aa27245008a0f1d0a3dac1bf8c6f18fe2a7c5858dcd190e2e6430c8ca71d3619d478a8c51197a27947a44d4d940235343098b391da22d0459b900300e639ec1588da0a00728046a6861313fa0b9c3864b399402353430989fd0aa20b9c3864ed19da228046a6861313fa2ce480182e718213b464fe899b1da2264472e4a019a9a184c4fe899b092e2ccc5f68b6516ce28046c18ed10b2232d434d88a509b61c343ec89f11cba2ce46d04d839402125c5998bed16ce353430989fd0aa2387c0d584da9e1b263c59789fd13363b4472e4a019402274c7868cbf1d0a278c7b5837f18de259c62a8c2512da32dc64383b72059280665e89d313aa2724786849716662fb465f8e851ed60dfc6378c7f153e2c2c6438b99194e121c6e690790c3231ec74d8cad001633dc74485731402104c6c149679982274c4ea89c91d0a278c7b5837f18de3a345fc8f751496081c4b38c4b190e15d4731845320c5259e66089669e1b330424b8b3317da3c3465f8e8513c63dac1bf8c6f18e6150c6628b0f18f23b146128e8d196e2fe46438b49139227544e990811eea25b40868ac91ff52d2666089e31ed60dfc6378c730a86331424b8b3317da3c34762891f131e2cbc63c8e8d161e2d946a6861313fa266c7088e7b16922d545ad8b61186e25b457c82f70c2a143c69c902f17c62f5c56e4b499982125c5998bed16ca27f44f18f6b06fe31bc6398543198a3c34762891f131e266c5978e11164e39ec6a6861316ce36845978b6516920f6c4ca4f0d96ce35347bb89cf13622d944fe899b103a3c340914d4d892e3532742c4971d0a39144f18f6b06fe31bc6398543198a257473c8be520e62a1465e8c7f1d0a26ec7448acb207e32f47a48ab313b92f964c78be5139e31e25f2ce79096e2cbc5f28e8513761b3447e89fd13363b5c73b80731c223e7c59f8b65143a337c7004e459a0e35362bd86471a9939e66608e7920e62e7465e8c7f1d0a26ec7448acb13c63dac1bf8c6f18e6150c6628c5d1d1e379c69e904d1982002c48f8b729cf333044f1895d18aa309465b8ded20e63dac1bf8c6f18e6150c6628a85173a2f9465e8c7f1d0a26ec7448acb0d9a31747478de71332266c4c589d51cf23fcc72289d7197a27544c589e31ed60dfc6378c730a8633144ae9073173a3a1456586cd11fa27f463f899b0c621a447668e511ca63e7c4d88b31143a31e46288cbf156627747984e459ae235fc3ff8bb9199216ec722877d16f6302c15a881b198e36dc4018e309cf327544c58e851376) (ReplayFast.packedGroup 6 0x39266608e489d8b33047624fc19f823daa82ecd0720b929e66608a789ec33d847b54b7b99822dea7cbcf971ed53f0e7e18f6a9a47348c4d54b7196e23daa780cf011ed5419e54f9066981327846044f779a0e3dda825d04b1ed5398e6608e62a0d333048344f53997a3d4a4b5ca9f12d5320654f8c809fdf341c7f75053a0a63daa83bccc120ed3d4654f8f50938b27147b5507b998241ea69acd351ed5406e500901aa087410c7b54a07940e3daa7d2cfa51ed531ae6358f6a9e7f280479f4fdb9fb63daa7a0ccc11e813ec67d88f6a9ef73dec7b54fb59f6a3daa785cfc31ed53d0e6838f429793341c5e44f739ee63daa6ffcdff1ed53bee77d8f6a9c0b38147b54c91992237b26a9ca511aa537e66608df89c4f33047134e71998239c2553ccc1154d37be6608dee999333246f64c87990e3c2a711ccc11c453a366608e8c9d1f33047474ca3997a328a707ce0f1ed527be68389ee9ad3341c6b44a9b997a2a6a68bca9f1a2d2b6e6838ada99cb33944ec4ca1953e3282673cd2319cd3af66838ebc9d6729447594eb194a23ac2756cd071d5937165008dc49a133a046844add997a2b726d0ccbd1b413b5e76b8d8c94672a7c06e4e85953e136a6bfce851afd35f676b8d7c9af73b5c6bd4c33953e30ca6e0ca9f0e192a8654f84089ae33a146b84ab195622bfa7b4c00b15423da264ccc991b81287654f84db143a10226f5c64b1ddd3cce6859046a0a3414c7b54ded9bda3c2a78ccf6b131e0ccc5938dfe9e173c2c5288f19178241447998deb1466258c65b8c491772274c7544f0b94a2414478c8bc11e6637ac5198963196e31247858deb12c632dc5198f3320a22d5c6148ef096af41446f58f191e6628cc4b18cb716ae2944536805514962a1c3918dd51a3e14ac5e08c4915722c5482389cb1d563fb455e8be7058a0ad46f084031ff92af67448abd142e1e2c6a64b579e4a309462a4f0b93a63aa255ecabd03493c667998deb165e41445198963196e312478c89b3131e2d8e7b58b6313a63c2a624cb4f16ae3122571cb8915c53c668288deb1466258c65b8f33133a274c78c8d07177615d4823803115b53c667b58723165e257c5438213131e292c62d866d184a385c62a8bb91de237526a6cd4d18fd3bc63558f2496af2d645ab8ef1208e073c78c4fed94a23fb2799cdeb12c63ccc6254e419c82384c7fc8e9e9e6741446f58a3312c632dc0868ed9208e3ccc0d28c0b1ac63fdc7784f339e661aac7788ff79a0e273c5e45051998237ac8288f751fee33045dc8deb20a23dd44b1900d0736312a806cdeb12c632dc519900d142233046f5905112c632dc519900d02ba3a147b58b9b150a34ac0058e691eea27344c38b2f1ada2cdc59d8b511bfe31244a4828105ee35c47078bb120a935b66838d691ee9284667690469fef3dac4c38b271c0a1c3c6ff500d99823dac6f58963196e309462a8d609bd737ac62e900d19823a3c7fb8de712de32da6bbcc6918fd38c676b84b71af927ae65e8b6713d52d3665e8add1b422f5c5a68c3e95833dac4e98573157e2b0448f898f17ce38c46bb8a111e5a2c9c7028bb91bfe2a7c4e48bc515fe32841738973186640545ef8a911ada0edc3558a4b034a3752508ca11192535de55b8bf1190626745f44e31956e38c42b98a17142235dc4e989cf16ca156c7968f6b19823174747891f131e2ddc5938e0514f238ac57c8bb91eea3a345258e1e9aef3c344b94e3197e2320c4ce8be89c3f323463c4b6597ce215c5b24f0d953e32ea649ca9f142e156c65d89729aa33dac4c388dd164e35425b7ca5108e22bf25b2ca9f13fa27547ad89e901b937065708dc09e27412c7b54bed9752192c7794d57950a355a53bc8ab14ee17126a6ce6d1905259e691824f19cd3b1e7c18ea49d3332f46418bdf15ba15ec3238e6d9cda2fc26fdcab30cea3a4c5d68fa6952333044ea89cf15213cd60058f3502ba3a646fd49f99ed627e43348ec69e132e9c10a8d9c937b247c5fd8cc518f12da65258723058a33ca65ec3271ed52a7e3dc8f6a9a47099c7b54ce587e63daa76bc0c11ed5294647a8f6a9d0318247b54d07824e3daa500c1eb1ed53a1634e8f6b892e278c7b5837f18de27f47428a011a0e3a045288ed719ca348c54f8cbd1e923b5c24b8a011a0e11045b48e8114a226f254fcc87153e32dc6128c551e122a0c4b38cad1a9a2da47758bed1e26312c5b28b6f07be324c7868e1e9a47330424b8a011a0e3b5c7408a5117423a147b5837f18de32f46918c87088238c46608f6b06fe31bc7428d23190e3b5c7408d771a9938c67188fa119823dac1bf8c6f1d0a348c64384971402341c7408a51197a26f47a44fa18ce63e825b4c4971402341c76b8ce51d0229445d08cbd0ce62da46ce49bd95662ea44de4ed799823a047428cbd13fa278c7b5837f18de31cc2a18cc518ba3a3c6f38c7f1dae3a242b989bb161631ec5858e5d13aa34b44eb8f0c9a5b32f463f8e89137615cc4fe8ed70aa234b468e82e701b939767408e851ed60dfc6378e5d153e373430c8c8698f7247c6918c870c32241469e8c7b1316275441d8d7f0d2239547288d2d1a3a0b9c06e4e5d99823a047428f6b06fe31bc2368207190e41447ba4b0b997a31fc74489bb0ae627f424b8b0b1cba2fb45998c39171e2c2c4eb8f0c9873154417380dc9cbb)))) (q (q (ReplayFast.packedGroup 6 0x28744fa8d4d0366342c75e904697a72f7c3098d7717462ea415a8bd31b392ebe5d78af094fb3c0c637837f14fa2bfa6b0cc6f06fe1d044068ad51a4632a253ecf0314fa3584637837f08722b545fd8bb9123e32165938f7a9ac329f47818c6f06fe3a345fc8bfb123e3dd46b0880913b129f64ce8f0318de0dfc6c78e8d17f22fec53e8d1f190a28c47ba89d91bae333c0ab82eb02761d047108c05160616ac5f68c451b4e35dc65486e920c33f0465d4da79b4e03fc0488ad096072fec7818c6f06fe207c4ec4a318a92105c4c14a7d9e0631bc1bf8e8d17f22fec3b98a7d0ee62fec48f8a3120be35844ce8f0318de0dfc6c78a31160635dc3fb826f0ee62fec2a480bd20c2004464b8a4117be31147e18ca8948328c405e90610022325c5fd85490fee09bc48f8b271e0631bc1bf899d0b563c546228a4115e232a45eb824f001a339a53ec9531bae27647ba8549082e114c6ed4dd797f6417c6678549082e02f46edcddb14fa375a667cbfb1ac2247a581c64b1ddd28c67468bf917f63c0c637837f13b23dd43b98ad50a92114c83081a5133a31bc1bf8d8f17f6247c7468b7717da2be46bb84671aca348c51849d995aa354448f4fc3933a363c7468bfb1f8635342bd8f5319461f7c57c905f15a93c0e78189d91d1a2c0c6678af9203a3a3478189d91606333c5db8af8a03b40746434ccf9d123a345fc8bfb123e333c6a88f7496073c0c5fd899d13b2363c1bf8e8d17f2247c5818c871e2e2c0c80e8c869e2f2be4667846710123dd478b8f6b16f23242581cf031d1a2fec5db8af90e822c0a5dbcbfb1e06398c48f8bb71ac127667818e8d17f627646d28bfb123e3a645fd891f176e35847818e6317f53a666358c869b4b2be46d28741101232ba6d2cbfb123e3a345fc8b0f1eea261c41b8b9f133a321c7b58af70cea32b43b9846710122c9c6d28d6515c637fc6488bd7056a0b845e2837f1aee31d45f48aff014e2acc74c8e92961f333c5fd501d97f631ac48f49d993b23c0c5fd891f1d1a2fe46a88b771eea333c57c4e63840e15d45418e63203927667818e8d17f627645878bfb082e2a2c103891f0aea31ac5259069190d2c3e6678af893b32fec48f8d6117f6247c56a837f13b23c4c77d8c87101a32424eccbfb123e26345938dff0e1e32bc5dc8e049e072fec48f898d164e3c0c4ec8b0f1d1a27ac5fd891f164e27645fd891f133a34d477d8c870bf22034648837f18122fa24f5cbc915f12c3e587896d1bfe27ac5fd8f61123d27ae56a837f1df61c3c6488e051e4a3a2456a8bd7101a044c0a88c871aee25944f58359014e35340b68adc9aeb15cc6ba89fd1d0927665fd891f13b23c4c64349d99bd2379c4ec8f0312de31cc2298bfb0a92105c48f8b27131a3a346ff870f1c0a2ee44c1801116262fac57c8f2516ee342c77a8a2b208e314c60449d99d1a2fe45fd8f7513b22be409d8f031bd2379c5fd891f1d1a2fe47ba8d51161a2e444c6896f18e631fc5e78d7f17720e6c83d8d651a163c641759047145634c45f68c0898ff37a46f38bfb123e3a345fc8f751e0625bc6398d511d123bd463f905318a6332c63449d997f6410c48f50539ad22c3c829896c9e0737a46f3896f18e63a347818d0b208e27646f48de717f6247c593896f18e63c0c68590471a6a321c65e898d1d1a2fe409d88090e82417c3b981571a3e32147108c0520c231147ba8b0d1df637fc5038c91178a332c1bf8da91a0225ca4eccbc915f13c0e65e8bfb123e3a345fc8f03197a3a345fc8bfb123e27645fd904b123d276664389d908822fec48f8b27131a267420b8549149610e44c18c3b14fe19b44a980111c7e30145898c4517d63c947028fb517b232446d7837f1f9e2fa24ecd0511ee93c0e8298f751e0627648258c8693b3292c5fd8417123e2c9c4c68e8d133a15244c18c3b0cda254c0088e3f180a2c4c622905f15f23c947028fb51ee606ac648837f1e1a25ca829cbfb20a6247a65ecbfb123e207c7898c86961b27444e68b0c9d8f006c6a64a0d92e63f045784b0d92da2c3a5c8cbfb123e119c6b04fef96462d746e24ccb96be2d6c7994d9f8f0212fc6ce8d9f0e2e332a537ca6f1d2527867ad89e116962e647f7899d13c22e744b98b911b1e23f44f18cc5161a150c1ed8c7318de28346184fef9fde31e2506c0190b8e31d45068ad498632b747a986471a993bae7758c6093c33c4c4f04c2794ae295461349e1933a278457f8a85123e26745f48a8f17522acc618815d1d8d27864b986cd1fb632ea4d5c98b1afd37b61a38d4c997317242ad8cb894a32ea46184f5b97f63c4c48f4a7397d2317c56a85731f623c32737ca8d13662e745478d030016292c7374dfd8b7605946bf4d819d1a2fe47ba8a4b1b012f264e78bc89e130ad457b8675195a310483b86731e1237f45628ba915fd29862ad8a6114e53ca65708f289dbb007457f4eeb8aea2a0c62f8edd1dd53fd657f901512e5280648f898f164e37fa682cd051c4529c60d9878b1a99341e6838a709a1f28046874f6b9fea3daa54fca9f1eb52c165288b049f3f2a7c7cf4afd94a22bf270bce171ed53c0e6608f029c0729447014b7399822dca652cca51ed53e467c88f6a92fb25f47b54b7796ee3daa65dca9f197535867b58cc11ac14186660906094ff330453f5005998240124b2c9651bd9) (q (ReplayFast.packedGroup 6 0x31bc1bf899d17d2320c55b8bf1136a2d0c7718a49136e379c7478c5d198a150c4f18e4b14923dec637837f133a2fa46418ab717e226d45a18ee31bce3a3c62e8cc50a86278c8258c2d136a26dc5f48c83156e2fc42018ab1142e2f74404905f0e82055c6578e9718c205b47018a2312d5392e5b987f70a56392c4048403103e1d046d78abf1846385a5bec91f16e61dcc2958b7d185a207c3a08dad1b5e299c7e78d6512e624147bb8c609323264459789c1137226c4598891f18c22b7c57f8def175a2a9c725499193222d8a725cc2d16fb23f43668a1c9c2f3bec6544b4396b2228c6a94f7b9bce35864f18c730a86331462e8e8e989f20245f489731d1e320c15a8c6117e232bc5b98c4e949329246b0837f15aa2674105899b13223dec5a18b3b1c2d35866f38e8f18ba33142a18c6f13c631ca677ca85173221648084a4994923cb4662854313c631cc637837f15aa27845bb8c2d1dc6401448f813b19de17e46b089729493379c62e8e8e945f28bc62e4aa79dba3bcc5534a45948a29245be8c411c962e0c8084de39bc63a6a62acc551d1928be5178cc497f332a46434e8d9d1a2fe45e48f751b020dfc6378bfb123e3d6c8218c8715f2376c6b1894f16263a345fc8bc91eea2fec48f8d51130e360409d905f19de3a245eb85f9121e35dc4b28613014e30c26fecd77198611ec74449879d1a2fe45e48f7513aa2fec48f89871bb6143c6fe8af89793376c0868bfb1792152448f898d1bb60574746900115f21c8c6c0837f130619b44a98011034a347c71f8c97181634946078be7170e2e245ce8ca3180a247c4c68b23188a09cc5018bd91586381471480711431328e6488ad3194601c44e24ad388f60e9c7144a1994322b4a5e4cbfb123e3a348008af91b020dfc6378c6b190d328e7448d770c26328a569ce891aee3f046a6500197f61aac8008dda9b033a346c08af915a63a345fc8f7513aa2fec48f8987179205946bf4d819d1a2fe45fd891f1b02376c5bb8ad5151a2ecc4ce8be9087205747514d819eea261c4ea8dfc9d473a345fc8f751bb6317c1628ea317fe3602569cbfb1bb61aac8004bc9933a363c5f48ddb17f6247c5978e8d17f2263c4fe8bc915f22e6c5698f7513aa05945e98bc50e1e35c457f9061156635dc4eb89d9056a3e0c5d48e0f1d9e2f7c7cf862919552f4e5fd891f131e2f4a569ce8d17922be45fd86ab2002376a7fac9490e1e41825e4cbb91d1a2fe42dd8f7517f6247c591898f1bfe2fec5e48aff178a376c5468f5b133a363c5f48a4b12921c3c55990611fea35dc5ce8f8317522b4c00586651a3e3a5451d89bd0a9e3e024decb9d15e23df46808bdf13c6321c6168543198a26f47628c791e4627245488d031496002c68f8a3b0c7a0b145688ad5068e3202791cb2f15e227ec7be8f2316fe2aa44c78a59131e3a345fc8dfd1cde3dd26edce8d17f6247c6ed8af91646263c7818dfe9bdb126c6f649f18c263c346198b6713e23682781cbfb133a3c0c637837f178a25243878aff156637a454190611fe937a66f48de717f6247c7468a7d12de376c57c8c6b185a263c4ce8b2f12be411c6858f2516b2385a823ce8d1bb62be45e490469bb73c0c637837f1bb62b547468bf917f626746c78d231aee37547818c6f06fe376c56a899d1b1e15cc6918d771e4629f46f48de712de3d6c6168bdf1266375a6eacdd513fa31bc1bf899d1e462acc5d48d8f17d22fec0e78c071d863a445f38065195210f45bc8f951582353417390669d87073c637837f133a3c8c5598ba917f6301c0028e911dce0b646548ec316f22bc26eac9d91ee9301e52586ab180e1c8c5438dd496f30d1c7cb4d239e0631bc1bf899d1e46376c56a8bfb123e334c6918af119522de45ef8d5c96f33c0c5fd891f18de0dfc6ed8ad51a4632a45bc899d1b1e334c6a682b110be2a6c56e8bd70c8a31d44808db31e0631bc1bf8ddb15aa191463a8bd717f6247c6918ca916f226747918cd315e22eb47468bf920122e7c5a58f0318de0dfc6ed8ad5133a363c6698d4d10be29f46f48de712de3d6c6168b6f1ad23cca804cf750b6e0194804842318ca2faa6d9cdb31e062fec48f8c6f06fe376c56a8d2319522de44ce8cd315e23c8c0ab8c051b7536ce6d98bb91ef535765bc8bad0b6e3d146ae826f0fee054464c4dbb975a16dc0328dba9bb729f46f48de712de3d6c616899d1e0631bc1bf8d8f1d1a2fe46ed8f7514622d2c5cf8ba31aee35a457e4a319d1a2fe46ed8f7513aa28c47468bf91bb63dd47818c6f06fe26746c789d5161e2fec4fe8165153e28746a686471e1235da518cb0f1d1a2fe46ed8f7502ca28c257ed0471a1627441cd8afd1aa63b1a5e9cb271bfd2c3e7818c6f06fe26745f48d8f1bd2379c7468bf91bb63dd45878a7d12de3d6c6168bfb123e263c4ea816500622bfc5e988371afe411c1cd8d0a961f2f9c7e78d770c262a7a6edc99d1e0631bc1bf8d8f17d22fec4fe8ddb17ce3f3c6bb8613161e292c0d58fc11a9a0b9c7a98dc117ae272458a4ddb9e0631bc1bf899d1b1e2bfc21c8bfb0d562f4c1628b0f0fd62b441498ddb12a6347c2958d8f156606ac5498af11efa3f044018f631aed2c3e53e8de91bce25bc7ad8c2d161e375e51889d3139e3cca518c9fd14fa37a46f3896f1eb630b47818c6f06fe26746c78f9f1d0a) (ReplayFast.packedGroup 6 0x25cc3098c3f02ca2a7c3238cba9e53315457f85ab156627c4541896d1e523d7c76e8e91199a2e246548e9b133a37ea794c619120a11b44f88aff1e52419c7968c5d157e286a833c9e51dba27c47a94f5f9ebe419c76e8ba11d9e2bfa4d5c83b0c8226aa833cad520ce37b44ce8d8ea0cf27c456a85731e5227f483389e91d093db66ce8ba915fd33767a0866519b92afe4cc8e8f1bce2afa4f8c9f11efa2e645448cb9151e3db47978cad1e693cbe7978f0715fe2ea45598a511d0633946cf4f7d92662bfa4f8c9f113ca2bfa4f8caff173241844f189f10a8631cc6168edd0b56267457f897319722fa46418f7d156e3cc47d3800b1e8a32a27becaff15663df45f88bad19423a5476085731ac127c64b989f112e626747fa8a0093e3331462e899d1d1e379c4cc8aff15be2e645448cb9151e27c40d5857302ca3f0456a8c2715e23da482649f198aa26745f48c8315fe2e645448cb9151e32ec650864717e227c47988b551e7a3db461b4fb18ae63ec465d4abf984e05944c585bb1afd32165bb8c8516f53d4e7948a7315aa2bfc7af8f5312e62e84767899d1b1e2afc830899d190e3ca45398ad515fe2b7c7af8a9319622d3255fc9730c262afa767cba9156616ac2208ece9ea7184c0738a23133a363a55fc0e714452d366548f9715e12a4e5d08aff1e5229cc56a8f5f15b129ce4fe85730e32419c4f48e84982f2ea460b4f9783663e5a794cc5513922bfc612906113c6274c4ea896d1a1625a47968ab3185a266462e801d1d1e379c7868c3f0cea3ca478a8ca9133a3e9a61fcc5515fe26647478de71e1a25cc30985ab003a2acc7a38d5b186e267461383db1b1e18642298c311d362f5c5c48c3e9e1b16ac00e8ab317423bbc80a86751e193d7e62a8e8d184a41844f18c5f19723d7c57f89c913a6275479c8d0b1e5a24cc5d08ab3185a266462e8eef0b563a3c33a90151bce3c327afcc5f17ce3d7c5394f0d9d3618646134cb998be3e0c65c8be899a7309462a4a7395aa404c4f4906698bf267462a8d8f18be25cc3098be7144629cc4b64c5f92e6184c5f3906113c626746c789fd18be30b45398cd31d1a31545f386131b1e288c7968c5d1d1e379c4b48a9f1e723b74786857504622bfc4cc8a93186e2acc2d58c2707b6114c30c8b4c9e1b3a3479c8edd13922f9c3098d8f15fe2acc2d58f0d03563f045788d4d157e3c547a982b11d2a3a447798b930cea2f5c3fb8a45152630f46ad8def1b4218645298b6b198232a44ea89d318563dd2786caff17ce3c344f88f0b152632a45708b9299a73a146e081ab1f820b9c6a64c5f98aa2f9c3098d8f14462fa46128c5f19a615cc7864c5f9a16317c56a4a2393fa274c7018d7b1b8206ac5118fc11a9934261ed8da1166a3422809c9fd0ae63a125c9cb93003a2a0c11890132021418674690611542278479688fd13fa1b3479c8a1d1d0a06cc6a6899d1b1d2a8657f86cd154225cc1ac906113c23cb46bdc9fd13a6039c7424aa193c64184662854318e627845d089331e5a23f44fe86cd13a62a8474289f317ce1c6456a8ad9195221fc6bd4ce594de3df2830d06117ae339462e8e8f1bce26644cd8ff30ec223f43668ed6a0c33a3462a8ce518ba3a3c6f3899913363fcc4ce8d8f0ec2418457f8ba917d2320c79d89e1194a31e45d0893311fa27f436689f917ce352c74282e713a635345f8896d1f2e2b124fcc93317422ea47678bc51af533966728adf13f22d1c7d24ce59d1a31546728d8f20c231ac6528a7918f2278457f893318662f9c6f68ad519622b6457881b312da3bec6544c3398aa2ea46728be91906363c47e86cd13fa27846198e8505ce27cc4e98d4d17e238c44b68f9717ae2b166548ac51e8a19ca50dce8f1c56381a830c99d12e60d64366906119761c3c50d8c3313e635ea549cc5516b62d544b48c36996324cc5d08ba915662adc6588a931b3e32b47a349fb836627ec6e04d6188062b52555c94915413cf65558f3c9ef7379c7bd837f18de35824b1c963145e3a3a7bdcf7b1492379c4ce89e317d23a3c62e8f2d198a1cfc2a18c7318de33ec4b98ab11efa1ddc2188d5700160c646058b73123e0edc67890251be63b8c63a8bb5147a06c47f78eea9aaf26745588f7d17d229247bd8de71d1e31747968c5f1aad2ac64ce8a491ef6379c7478c5d1e5a33142a18cfb15622f5c55b8a369563379c7478f7b18ba3cb44ce8a49198a150c5f48a851562317c4f18ba71d9229846f38e8f1ef631747968a49150a1cfc67f4a6193c230b2764cb8908063b225d3c665207d33ee39f8be918be278c5ce89e1185a34042208cfb1efa2e9c5428a6099f72e7467d894f19a231c46ce8d19175237e27bdcde71ef631bc1bf8e8f18ba33142a1899d17d2278c5248a5717ea3df42c884311ee63b8c4048f51185a207c3a08a0920be31942278db51f9e2832504cf7b18de0dfc4ce8be914ae2fd47b98ee31492379c7478c5d198a150c4f18f51185a1d0440f88091efa10c42c88b730a5636d47e08fcf12e53dce4518f729ea33dec637837f133a2fa452b8bf50b2229246f381b31ea228247e08c4e94af379c7bd8c6f06fe3a3c62e8cc50a8626745f48c8313c6295452b8ab717e226447bd8c6f06fe26745f48c83156e2fc452484031bce3a3c62e8cc50a86278c4db89b516863b8c4048b7d1ef6))) (q (q (ReplayFast.packedGroup 6 0x342c52a8d3d13a23d7a6bfc22f13a235fa7a0cf471e8219d252acf7b14aa2bca6bfc39b1afd34f67bd898f131634f261ec9df187a3dec4b78c730a8635dc6628c791cc623f46434d77987a2f7c7478f7b12de31cc2a18d77187a2f7c7478db112c62cac4b64d779aee33146288c7912da2a1c5418d5b0b5619d46208ccd1e2a32447cb8cc2950f23f46434c3d987a3a3c7bd896f18e6150c5438cc518f225b473189e4987b3dec4b78c730a8630f448f8e8f1bd638ac41b8af70cea32b43b9867308ce2e8c83b8c87175632445b88f6b1eea2cac6154c3d998a30f463c49e5990e27f436689d3143a3a14772c1b31dc92a1e5258a870e4627945d085751e0a081c64683251882304c62d801114b6297c679897114ee20f41ce8aaf202a37e24f2cf7b12de31cc2a18cc518f130f6747896d0aea2a0c634891f1e26321c61e89e51e9130f64e98d7718a211b42d5801d187a19d46208f1507ca330c6b58cc90c5227ea595c91f15ee32b43398bab19222cac41b877308ce2e8c64384b70cea3d847da8bb9195e2b8c5eb82b512ce28ac6988bf5156629ba715cf7b12de31cc2a18cc518f137ae6d889638aea247c4b689631bd6321c6358e2b20a23dd26f5cba11506404433a8deb13ce389a6d8cf7b12de31cc2a18cc518f12e8e5d185f90fca36c2747ce8f173a3b6401889cf1aea37f276ccb9d18d23b644f28f489db33a3c0188b9d13ce35dc6288a851d1e3b645478c2720ba36fc5cd86651ed238a42439079194a321a82ecf7b1436273c82e4c279ef6309c4e68ebd0cae27bc7f94b9d9d1e2e745f380310c423e0c4e7901314552e7676c8b9d150a33724ccc9991e19258e6378962984f26646134c2b98de3304615496d98de25b462a4ed393363b4a648d061192131ce6378c7298f331e47464cc9a0c23322643cc6f190d3fce4cd89991fe530de61b8c549d1331bc746896f18e6150c6628c789d1f3a346378ed91ef625bc63985431d1e31bc76c8f7b12de31cc2a18b9d1d1233147c18c5d1c0d3a265ce8a8519b93a3e6bb8cc518ba31e45cc8e8e9bfb35dc6fe8a171d113a3e5428f4102ba3a3c3328cf71d11285e50b83a71efd381e5428f4102ba3a3c3328cf714553a3e4cc8e8f1c0e401458d8e2b184e27544d54e719ce2002a50dcc6f12de31cc2a18a1b198a317276cced9006230ba5d5cbab1dcd30be76c8bdf18de3a347bd896f18e6150c542815d198a317463c8b99185e33b4656800b19ee34ac79a8bb91aee32147444d6b88da03fc2488d6a9db33b644f7891e9f37002c5cc8a891f353b667468c6f150a247c5148a271ef625bc63985431db23a945f38a9f1eea0edc0ae8cc518ba31e47478b990aea33b47158c6b190e4044816846d0cea0c946568c5b001634146958a5b1c813a967528e8d18de3dec4b78c730a86331463c4ea598de15d45cc8a85123e0574752800b195a40448258c869db331bc7468f7b12de31cc2a18ed9198a31e2637cc6f20c30dfc746906113c6363c6168543198a27c463c8f291eee25ca6c7c99d13e2363c63a8a231fea31847948c5f1f62363c4b98f7b0c2631d454f8999184e114c5258c1914362ddc81f8ad494473a3479489730c2631d451189fd13e23ce47968dc118f22d7c4fa8ada9feb27f479489730c262d7c4e78adb13ea370281fca851e82199481f4fb1933a247c7468f2912e63ec456a8ff515fe2acc59789f113c63ddc63c8cc50a8631cc6d18ecc98eb3ca44b986470af63532766cecd1e59368e6378d8f1e5225cc3098c5f150a368c63a80a7186212646548ba71fb62eba7d8cf291f6225ca794cf291dde3cb46128ded15a93bbe83089e31dde30b42a18cc5184a2b546f6ce8d13e231e44e78031202637b44ce8d8e9ddf3bbc6808cb913be2b7c57f8ba9183d3bbe6808eef15fd307e3328b9d183e3a0c6cf4c259d1a3ca44f8906113c6309463c8cc51e5a150c65c8b9d185a34047678afe984b309401889ef939e27bc75e8b3b13ea263c4fe8aab1bfd309662a8f29184a41844f18be9123e41844f18cb9173a3f3c5ce8cb91a023b3c57f4fcf933626646438c2d0a8633147e7891f133626646628c5d1d1e379c7f98a511332266c6628c5d1d1e379c7f98b9d19722fe48308b25150a2d743c38dc518de368c63a4dc5990e34047678afe96bb2d745ce8cb91b8a343c4bd80051e862f7c7b64a5194a2286a7e7cc5d19523a3c6f38ff315fe294456c865714362f7c7a14be99a163cb46168c5d13362664747899d1bce2fa47f98fcf1a022bfc76786571696273c7564a5195fe2acc32b8a51139200c475e4a51973a2a3c5288cda97f33a344f8906113c62f5c15a876f08822fe44cd8999190e30b4637854318ea331462e8c791d1e379c5bd90611df62fe25bdcb7b1fe62d7459286631b892fe6341844117f13ca674689f120c2278c7948bdf1a0230b42a18cc515ea31e2794d06113c63ca42a18c2d17862bfc55985ab1752305c7248e909d9b266c4c78b631d9a2c9c7004bc39d1a2f0c4f88f3914e62b52794ce8d13e2331463c803115e927c662a8c2520c2278c4f88f29185a342c7a98c5513e2309483089e31e5230b4685899d1b1e29c45ef8f7d144625ca7a9c9df1ea53d7e1cd8d7e9e533ca47af89731dba27c43098f531af625247804f2993e23cb462e8a831e5231044ce89691ebe) (ReplayFast.packedGroup 5 0x39c45dd823117be30dc5aa83db1a1236845e08b6719ee3534698857319412a7e6438a9f14aa2e6458d4cdd9ef625bc6398cd319ba342a54fcc3d17ce233454f4a4b8c32114c5258a9d003a16ac4b08c9d1bc60c94609878f1c7a00447c58bc6951329545f38c3d0c262a7a66eca85173233727cdcf9b00162e64544891f1452289c4ff8675064a15d40ae83b718b634147898d2b158e321c52d846d1c81258600e8960993b16ac00e84530c3232724ffcb9913fd30f67bd8c3d12de31cc7478cd31a0e342a61ecf7b1d1e30f47af8e8913a225bc6398cd31a162f9c634896f18e6334c6858be717423d1c4e98cea98d331a45ea8d5293a33dec4b78c731d1e3d7c6698d0b1d1230f45f38a551a7a27444b78c730a860e6c6bf8eb31d62321c5a58b4f178230dc5418231202219d4711832497ab2f7c5ea8c8713a63a12675c32518b633ac33a896f18e6150c5458b5914361d9c64d8bb91d663ac45a78bc1186e08c45274b5996b2228c7594f479e8e274c5f38f409c4733ac62d8a4f949e2bbc7114c9b995a304c64d87730022291a7afcc3d1ef63d7c7478b7712da31a448f898f165e2f9c54185751ab60c9462d83b7146615d4541846d14c928ce4d98c869d0b27f43668e849367274c4fe8b630d9a26cc5198be10745356e541891f1e26321c5ea8d5a96ef2ddc4b64f4193fa2f7c3f28e850d9a321a5bbcba1123e27fc192857515063c4c643846d14cb0edc62d891f131e2cbc5b189b30746084c5638a651c8127fe2ba8a83123e40447898c869ebf25bc6398543198a31e261ece8f1ef625bc6398c3d19a63a246858f5f13fe3dec4b78c731d1e334c6858b771e822f7c3f28c871906274c4fe86cd1d0a28747a44f419ef625bc6398b771d1e334c685896f18e6150c5d08a8b1dd232b46098c9b0ee600447a08c37169e37bc5dc88a314361d9c52349ff98d227fc5ef8bd513c927fe7448d5398d22a2c4e98d5314362e7c3b389ff195a304c64d87730022291c2c78a731455354e4e98b591146354c7728eb29e8f25bc639854317422a2c4ff8e9b1e8e286c30c8c371146321c6358ff31642406a6f7c9d31906354c7a48eb29dd325bc6398543151627fc74d8f471436186461b8c8718d63fcc4518b212035291e5238ee91bdd3d260d98e6c96ef2ddc4998f4896ef3a3c7bd896f18e6334c68589d316ee32b4339867517422a2c5d989e71c4e2ea455989991d2636746438bc517ae1b3468b88fd13e635f25bbcf7b12de31cc2a18ba11516334c6858f4713fe3a6c61b8a1b0c322d3c6438c6b16ee3fcc51583171e7e324456c8f489ebf30f452a81651ef625bc6398e8f19a6)) (q (ReplayFast.packedGroup 3 0x3d845158b6914aa1c8c61e891f1ec227f45154b69803605b46414a2b840e2a2c5158b690cda316c0738e63190e15d448f898f165e2a2c4d94a55987a295461e80e71a79295652a80e7160927f661e89d313fa25f43098c8305ce370269ec91f165e34f461e89d316c627f476986131af637040d582e7133a3e4470a4b05960a30f24efc9df19a5320e7368c8299a73dec6698c7912da3e6c65689fe98f33dec4b78c730a86331463c4cd39d123dec4b78c7319a6342c66e8a9f150a2e647bd896f18e6150c6628c5d1512292c628861917ce30f46778a850cea304c0088ad31ff634c45dc824b190933be677900f1d36) (ReplayFast.packedGroup 2 0x30f47bb8c3d13be3a245458b691ec13a267bd8e889ec33dec7b08a5512de274c5ac8ceb173e286a4b7ca8b1ec229544e98f7b12de31cc2a18c3d1c062d6450d897d1a36320c11884ed186d2a2e61e80e71ec229547bd8a8b187a2d6c4e98eb316b22ee450d8b9f0ece326c5ea8ee89ec3247c52a8c3d0e46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040080009000000000020480000020000400400420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040080009000000000020480000020000400400420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,29,34,46,58,77,103,106,113,156,159,175,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b38,b51,b53,b56,b78,b79,b87,b93,b102,b117,b120,b121]) rfl
