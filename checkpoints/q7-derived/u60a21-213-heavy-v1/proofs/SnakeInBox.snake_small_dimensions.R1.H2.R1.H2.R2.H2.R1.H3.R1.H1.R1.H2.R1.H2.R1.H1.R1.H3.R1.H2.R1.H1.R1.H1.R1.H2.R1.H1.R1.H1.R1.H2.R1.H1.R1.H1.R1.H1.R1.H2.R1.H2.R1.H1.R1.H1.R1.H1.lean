import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 85221748859011)) (leaf 43432789811215)) (.fork (leaf 1010214688548219814063071363096) (leaf 35738221977645))) (.fork (.fork (leaf 67626072629275) (leaf 41877512257)) (.fork (leaf 4506001) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 737863646672391243276268879882)) (leaf 52231030431771)) (.fork (leaf 136905775308983) (leaf 66527500509225))) (.fork (.fork (leaf 4571585) (leaf 1208304440598833875863278518376)) (.fork (leaf 99517413531813) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 86322064891931)) (leaf 53330676293649)) (.fork (leaf 1247920940039705221736103870584) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 106115691307167) (leaf 68725718491165)) (.fork (leaf 4309265) (leaf 62129856716879)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 33538661785629)) (leaf 69823350956087)) (.fork (leaf 4227417) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 130307497500845) (leaf 4506023)) (.fork (leaf 1247920940039705215139034103928) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 72018481422339)) (leaf 46843117578)) (.fork (leaf 53795217) (leaf 451160662759))) (.fork (.fork (leaf 51809779796) (leaf 4211007)) (.fork (leaf 52883652708) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 87421711769627)) (leaf 4555235)) (.fork (leaf 4456905) (leaf 4211027))) (.fork (.fork (leaf 44535523156041) (leaf 43085619283)) (.fork (leaf 4506061) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66524279119897)) (leaf 445254361817)) (.fork (leaf 53008689) (leaf 57252663))) (.fork (.fork (leaf 4571523) (leaf 125907840344261)) (.fork (leaf 4309361) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 139104127393965)) (.fork (leaf 99517816021045) (leaf 4465183))) (.fork (.fork (leaf 47834058006599) (leaf 4227345)) (.fork (leaf 4309253) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1109271653573455062323789299776)) (leaf 4530727)) (.fork (leaf 58203051) (leaf 4587993))) (.fork (.fork (leaf 54696447) (leaf 1064700371882249584611865968782)) (.fork (leaf 101716973658265) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 633)) (leaf 1049843277800734667185996464168)) (.fork (leaf 641) (leaf 38521659407))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 475322802985)) (.fork (leaf 4407703) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 124806046703747)) (leaf 66527500640329)) (.fork (leaf 117111747322053) (leaf 4440549))) (.fork (.fork (leaf 128108608430249) (leaf 127008828055651)) (.fork (leaf 940910596906454227163330347068) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4456849)) (leaf 31339772813337)) (.fork (leaf 58399683) (leaf 62129722662957))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 110512261177481)) (.fork (leaf 98416693764227) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 5021876)) (leaf 4522491)) (.fork (leaf 4530727) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 4407727) (leaf 4325657)) (.fork (leaf 57449295) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 7129)) (leaf 4227333)) (.fork (leaf 4588027) (leaf 50467438656))) (.fork (.fork (leaf 140202833862871) (leaf 4440451)) (.fork (leaf 52229017165851) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4465183)) (leaf 4210959)) (.fork (leaf 141304358969569) (leaf 5014111))) (.fork (.fork (leaf 4424185) (leaf 139103053717709)) (.fork (leaf 1010224360840251973481320841240) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4301323)) (.fork (leaf 935920755438411884356153589818) (leaf 68725987057749))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 478410187567)) (.fork (leaf 1143928535060736335292688089166) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4563499)) (leaf 140202833862815)) (.fork (leaf 70927023349823) (leaf 57826173))) (.fork (.fork (leaf 107213323526147) (leaf 4391281)) (.fork (leaf 48934106505241) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 141304224768237)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4489725) (leaf 43354087511))) (.fork (.fork (leaf 134702591025205) (leaf 681)) (.fork (leaf 141304358985975) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 106115557138605)) (leaf 141304224555201)) (.fork (leaf 140204578660475) (leaf 4260217))) (.fork (.fork (leaf 476933612333) (leaf 52228882915351)) (.fork (leaf 54532587) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 585)) (leaf 4473301)) (.fork (leaf 53331750035473) (leaf 48933972287513))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1158778375661147563935220793428)) (.fork (leaf 95111849811981) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 65427854876743)) (leaf 114912724066449)) (.fork (leaf 136905641205941) (leaf 58384765))) (.fork (.fork (leaf 42145980485) (leaf 62128917192781)) (.fork (leaf 970605443289509498214958530568) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4407695)) (leaf 18144022437905)) (.fork (leaf 4358441) (leaf 4243797))) (.fork (.fork (leaf 66527500754985) (leaf 68725987057741)) (.fork (leaf 4407731) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 69827109511223)) (leaf 58383297)) (.fork (leaf 4571549) (leaf 120406925860891))) (.fork (.fork (leaf 48453926946) (leaf 14844413698051)) (.fork (leaf 35737416605737) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 4506029) (leaf 792339655980340863884071403552)) (.fork (leaf 30238247673863) (leaf 42951385169))) (.fork (.fork (leaf 623) (leaf 131405532487823)) (.fork (leaf 4260193) (leaf 4260159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4358443)) (leaf 955748349207967563039883952259)) (.fork (leaf 457201197817) (leaf 4243813))) (.fork (.fork (leaf 4489723) (leaf 812149115899509319876720771140)) (.fork (leaf 1059748007188411278803332268172) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66528305913909)) (leaf 1153833264669796396540917596242)) (.fork (leaf 123709890896077) (leaf 112705109844037))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4235779)) (.fork (leaf 645) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 693292363247137775041065943048)) (leaf 140200686117039)) (.fork (leaf 14844279480323) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53926305) (leaf 172)) (.fork (leaf 615) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4473257)) (leaf 106114751766697)) (.fork (leaf 136901614297269) (leaf 54155709))) (.fork (.fork (leaf 130303739125805) (leaf 18143888236557)) (.fork (leaf 35736342749201) (leaf 106115691323567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4260209)) (leaf 47833655336967)) (.fork (leaf 127008828317795) (leaf 139104127590573))) (.fork (.fork (leaf 16079800114231795843) (leaf 43488321625)) (.fork (leaf 1129071441495703231432567619656) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 136904835899561)) (leaf 56138415)) (.fork (leaf 437334549187) (leaf 69825498701903))) (.fork (.fork (leaf 67626206978075) (leaf 46732801155093)) (.fork (leaf 54876693) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 47380054034)) (leaf 134705544077493)) (.fork (leaf 4325729) (leaf 125906229502117))) (.fork (.fork (leaf 4571561) (leaf 66526963769417)) (.fork (leaf 787387293610801321311109234718) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4268551)) (.fork (leaf 130) (leaf 4292929))) (.fork (.fork (leaf 123709622509781) (leaf 55990941)) (.fork (leaf 4555181) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 577)) (leaf 639)) (.fork (leaf 673482905652448238364382035976) (leaf 442032743119))) (.fork (.fork (leaf 99509627953203) (leaf 35736342700049)) (.fork (leaf 138003407855771) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 836910939368709853920291733522)) (leaf 56892171)) (.fork (leaf 58022805) (leaf 55810695))) (.fork (.fork (leaf 4506083) (leaf 460288582399)) (.fork (leaf 4301323) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1208304440598833875863278780520)) (leaf 39035280089091)) (.fork (leaf 58384725) (leaf 4505999))) (.fork (.fork (leaf 54352341) (leaf 99513654550581)) (.fork (leaf 792339658304644129070137081888) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 473711993635)) (leaf 473980461859)) (.fork (leaf 69826572574823) (leaf 4538781))) (.fork (.fork (leaf 56548065) (leaf 72022508003331)) (.fork (leaf 58384717) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 68727732084829)) (leaf 4588001)) (.fork (leaf 4587981) (leaf 4522489))) (.fork (.fork (leaf 55450203) (leaf 54335955)) (.fork (leaf 35737953558581) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4260113)) (leaf 599)) (.fork (leaf 29138736029701) (leaf 58384719))) (.fork (.fork (leaf 4424109) (leaf 4424073)) (.fork (leaf 827006209981051255601953816590) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 53762445)) (leaf 931005867666333555936184696888)) (.fork (leaf 911196409186092210184164016208) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 17044108140551) (leaf 117110136316053)) (.fork (leaf 66526426767385) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 125909315919971)) (.fork (leaf 101716972740661) (leaf 455858856691))) (.fork (.fork (leaf 42334217707533) (leaf 133)) (.fork (leaf 123710025179351) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 990414902064898750246649167888)) (leaf 53332555767885)) (.fork (leaf 4276505) (leaf 47830433718279))) (.fork (.fork (leaf 4358521) (leaf 35737416605713)) (.fork (leaf 665) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 437468783299)) (leaf 841863303177095435342177665044)) (.fork (leaf 128106594902153) (leaf 4505987))) (.fork (.fork (leaf 70926889525313) (leaf 66528440164439)) (.fork (leaf 668530540958600925356459376646) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4268551)) (leaf 461765157637)) (.fork (leaf 50601672770) (leaf 4555189))) (.fork (.fork (leaf 43756789853) (leaf 4309291)) (.fork (leaf 24740152582149) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 841863304062557166928214392852)) (leaf 53582199)) (.fork (leaf 85214097530891) (leaf 4292961))) (.fork (.fork (leaf 58384665) (leaf 66528306044981)) (.fork (leaf 139103322218701) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53025075)) (leaf 4358525)) (.fork (leaf 464852542219) (leaf 89619526868995))) (.fork (.fork (leaf 62125695672337) (leaf 4522391)) (.fork (leaf 123709622493385) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 70926889590881)) (leaf 70926889394241)) (.fork (leaf 95117218521101) (leaf 452637237995))) (.fork (.fork (leaf 53565813) (leaf 4473289)) (.fork (leaf 464718308107) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4506057)) (leaf 653)) (.fork (leaf 68727060930605) (leaf 62127843418185))) (.fork (.fork (leaf 58384741) (leaf 112705109794829)) (.fork (leaf 124801482793059) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4407803)) (.fork (leaf 4424105) (leaf 4407683))) (.fork (.fork (leaf 141304224751841) (leaf 70926889590897)) (.fork (leaf 58006419) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70926084202601)) (leaf 439079592649)) (.fork (leaf 44535388905489) (leaf 39192829977))) (.fork (.fork (leaf 4227393) (leaf 57269049)) (.fork (leaf 70926889525345) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70927023824991)) (leaf 55056939)) (.fork (leaf 53823291506) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 112706183635021) (leaf 62128917192783)) (.fork (leaf 62129453998121) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 46173003905)) (leaf 4358529)) (.fork (leaf 4522451) (leaf 58384657))) (.fork (.fork (leaf 70927023808577) (leaf 48185458718)) (.fork (leaf 4227449) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 56924943)) (leaf 57731273269289)) (.fork (leaf 931005867408065628105368862776) (leaf 70926084087873))) (.fork (.fork (leaf 4489697) (leaf 66528037642343)) (.fork (leaf 57731273482279) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 23641312026627)) (leaf 72022507970563)) (.fork (leaf 4473267) (leaf 470624609051))) (.fork (.fork (leaf 53330676293657) (leaf 141304358985919)) (.fork (leaf 713101822022495500225963294736) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 732911281978543932467369508872)) (leaf 112707257376845)) (.fork (leaf 137997098901619) (leaf 124808731320451))) (.fork (.fork (leaf 17043571204103) (leaf 99513654485043)) (.fork (leaf 99509627953173) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53332555702301)) (leaf 85214231765019)) (.fork (leaf 4374789) (leaf 4456937))) (.fork (.fork (leaf 450892194535) (leaf 69825498701855)) (.fork (leaf 812149115899509316028228730888) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 54680061)) (.fork (leaf 48856629288) (leaf 53614971))) (.fork (.fork (leaf 53330676293661) (leaf 114912858316945)) (.fork (leaf 69823350956063) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1247920940039705221737177874552)) (leaf 120407194820635)) (.fork (leaf 647) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56351433)) (.fork (leaf 69827243729007) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1129071441495734758279226654792)) (leaf 4596271)) (.fork (leaf 136904298930329) (leaf 54893079))) (.fork (.fork (leaf 35738356211743) (leaf 55777923)) (.fork (leaf 53778831) (leaf 43431850270727))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 119311441272983)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53332689936415) (leaf 53328528777233))) (.fork (.fork (leaf 38790127635) (leaf 4538835)) (.fork (leaf 139103053652125) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 89620063739907)) (.fork (leaf 112711552868493) (leaf 62127843434569))) (.fork (.fork (leaf 4243837) (leaf 4276553)) (.fork (leaf 4522397) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53332287234073)) (leaf 629)) (.fork (leaf 4292907) (leaf 4342033))) (.fork (.fork (leaf 56367819) (leaf 827006209390692394298373619726)) (.fork (leaf 86322065793051) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 871577492225609516479219892256)) (leaf 871577492225609516479488393296)) (.fork (leaf 68727597867061) (leaf 432904823479))) (.fork (.fork (leaf 107211712913411) (leaf 4358465)) (.fork (leaf 137997233119347) (leaf 4325753))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 125909316690019)) (leaf 99513654485013)) (.fork (leaf 443643552467) (leaf 141304358985967))) (.fork (.fork (leaf 95111044505613) (leaf 698225385127853240133640929290)) (.fork (leaf 4407759) (leaf 57072417)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4506085)) (.fork (leaf 140204713140347) (leaf 54712833))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 871577492225609515379708264480)) (.fork (leaf 4587989) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 139104664461493)) (leaf 1084509830362490931464203714614)) (.fork (leaf 461496689413) (leaf 112711552966797))) (.fork (.fork (leaf 4424193) (leaf 435857973953)) (.fork (leaf 101716973494325) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 137997098901595)) (leaf 62129856913457)) (.fork (leaf 124805644050563) (leaf 54628696190))) (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481186525208)) (.fork (leaf 58186665) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 812149115899509319876720754696)) (leaf 822024830477183337389646970892)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456929))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 38655893521)) (.fork (leaf 80814775779332) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 53975463)) (leaf 54122937)) (.fork (leaf 123709622509721) (leaf 112706183602245))) (.fork (.fork (leaf 120407060602907) (leaf 58384695)) (.fork (leaf 128104447402121) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 97318389293101)) (leaf 4260161)) (.fork (leaf 55528894341157) (leaf 139105066262651))) (.fork (.fork (leaf 4588005) (leaf 113811198828687)) (.fork (leaf 455456154355) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 56515293)) (leaf 452368769771)) (.fork (leaf 464449839883) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 66524279119913)) (.fork (leaf 66528440279095) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4456841)) (leaf 114912858317001)) (.fork (leaf 53330676293663) (leaf 12645390409731))) (.fork (.fork (leaf 52228882915343) (leaf 61029808365607)) (.fork (leaf 1064700371365736244199323451438) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 54139323) (leaf 463241732871)) (.fork (leaf 583) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 453979579121) (leaf 140200551833775)) (.fork (leaf 66526426865737) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 46734412161093)) (leaf 106114751766673)) (.fork (leaf 141304358985951) (leaf 466194883345))) (.fork (.fork (leaf 4260137) (leaf 141304224751809)) (.fork (leaf 871577492225609516479488393248) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 110512261243017)) (leaf 250)) (.fork (leaf 31339638497305) (leaf 99513654517813))) (.fork (.fork (leaf 66526426882073) (leaf 4243715)) (.fork (leaf 457066963705) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 58039191)) (leaf 4473241)) (.fork (leaf 61029808365639) (leaf 55417431))) (.fork (.fork (leaf 106115288719541) (leaf 55024167)) (.fork (leaf 55401045) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 140204577906811)) (leaf 970605442699177659059233914888)) (.fork (leaf 70927023611969) (leaf 460154348287))) (.fork (.fork (leaf 4276601) (leaf 53401953)) (.fork (leaf 55253571) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 121510330736797)) (leaf 1158785629363639204299945443412)) (.fork (leaf 34636696870935) (leaf 136904298930389))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 15976151900248694787)) (.fork (leaf 106114751783085) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 105015105872015)) (leaf 53332287332425)) (.fork (leaf 52212482138) (leaf 116008879808643))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 18144022454295)) (.fork (leaf 4587977) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 18144022454287)) (leaf 101717107974313)) (.fork (leaf 4407767) (leaf 54319569))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4227441)) (.fork (leaf 139100905971885) (leaf 52642485)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 72018749874179)) (.fork (leaf 4497955) (leaf 123709622395033))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 140204578693311)) (.fork (leaf 70926621139049) (leaf 105015105904783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 34636696870927)) (leaf 114912455172233)) (.fork (leaf 444985893593) (leaf 134702322573365))) (.fork (.fork (leaf 141304358510783) (leaf 122606218076311)) (.fork (leaf 4432411) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1158785629363652716749034913876)) (leaf 42336097181701)) (.fork (leaf 693292364427837485998026178580) (leaf 29140078338053))) (.fork (.fork (leaf 40132468775) (leaf 96217938927759)) (.fork (leaf 4227353) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4366867)) (leaf 123709622509769)) (.fork (leaf 95115071037453) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 140204578889951) (leaf 1109271653573446052925511303232)) (.fork (leaf 732911281978543928618877485064) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 112705378295877)) (leaf 69827243728959)) (.fork (leaf 1188499817268455153417153937504) (leaf 136905775325399))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 70927023825007)) (.fork (leaf 124808194449539) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 117110136348821)) (leaf 58384685)) (.fork (leaf 57662313) (leaf 437737251523))) (.fork (.fork (leaf 435992208065) (leaf 476799378221)) (.fork (leaf 437603017411) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 54499815)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709085556881) (leaf 4473299))) (.fork (.fork (leaf 55614063) (leaf 4555265)) (.fork (leaf 68725718556749) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 57629541)) (leaf 70927023743073)) (.fork (leaf 57105189) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 55530505183301) (leaf 4424117)) (.fork (leaf 68726792233005) (leaf 55237185)))) (.fork (.fork (.fork (leaf 4538837) (leaf 4522465)) (.fork (leaf 4424129) (leaf 66524816023605))) (.fork (.fork (leaf 53205321) (leaf 54483429)) (.fork (leaf 45501833335) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 27 10 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 10 3 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 137996964618331)) (leaf 136904835801289)) (.fork (leaf 4522423) (leaf 55530236715013))) (.fork (.fork (leaf 4374829) (leaf 4506089)) (.fork (leaf 4424149) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 99517815234611)) (leaf 4325755)) (.fork (leaf 69827109511271) (leaf 47782756376))) (.fork (.fork (leaf 44964896879) (leaf 693292364427729395758477246472)) (.fork (leaf 4505993) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 66528037642313)) (leaf 124802288115811)) (.fork (leaf 1079557465668652625655670014100) (leaf 53188935))) (.fork (.fork (leaf 139104664330421) (leaf 742796666782183246296282071052)) (.fork (leaf 767577834835439090877182820374) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 67626341195803)) (.fork (leaf 655) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 62129856897103)) (.fork (leaf 911196408632676376074215096368) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 112707257475149)) (leaf 454248047345)) (.fork (leaf 990414902064898750246514917392) (leaf 463107498759))) (.fork (.fork (leaf 4456857) (leaf 85221614641283)) (.fork (leaf 4391241) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 106115288703129)) (leaf 136901614280857)) (.fork (leaf 121509793800269) (leaf 123709890863261))) (.fork (.fork (leaf 123709622493337) (leaf 47245819920)) (.fork (leaf 4210987) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4374849)) (leaf 579)) (.fork (leaf 45636067449) (leaf 96218744414351))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 4440477)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 56630151028807)) (.fork (leaf 4555177) (leaf 127008962797667))) (.fork (.fork (leaf 4210971) (leaf 106115288703145)) (.fork (leaf 4440573) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 99509359386645)) (leaf 35737953542169)) (.fork (leaf 106115691372719) (leaf 56627600613383))) (.fork (.fork (leaf 136903762026649) (leaf 121510062301261)) (.fork (leaf 121506572230797) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 58384705)) (leaf 30238650343447)) (.fork (leaf 4235779) (leaf 4473271))) (.fork (.fork (leaf 4538769) (leaf 4342113)) (.fork (leaf 105015105904807) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1010224360840251973481320742936)) (leaf 4456879)) (.fork (leaf 44) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 62127843418129) (leaf 4538755)) (.fork (leaf 4424161) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 103916265447477)) (leaf 4440493)) (.fork (leaf 4260169) (leaf 467671458581))) (.fork (.fork (leaf 4374801) (leaf 141304224768245)) (.fork (leaf 98) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 125908377215173)) (leaf 4276521)) (.fork (leaf 827006209980988204657079271438) (leaf 4456873))) (.fork (.fork (leaf 42334217805837) (leaf 4506063)) (.fork (leaf 123710025162959) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1188490447982663666200514658400)) (leaf 123709890928845)) (.fork (leaf 4325697) (leaf 226))) (.fork (.fork (leaf 4440533) (leaf 53746059)) (.fork (leaf 57645927) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4440525)) (leaf 62128917192777)) (.fork (leaf 112707257344069) (leaf 26941055115281))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 452771472107)) (.fork (leaf 141304358772929) (leaf 4588003)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 46440415236)) (.fork (leaf 56908557) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4571573) (leaf 1188499817268455153417690808416)) (.fork (leaf 56171187) (leaf 2163392811492445440261135065858036871672676356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 55040553)) (leaf 136904298930377)) (.fork (leaf 4473239) (leaf 4456897))) (.fork (.fork (leaf 58384681) (leaf 4243739)) (.fork (leaf 473846227747) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 713101823203226734181224775704)) (leaf 95115071070253)) (.fork (leaf 439213826761) (leaf 17044242358287))) (.fork (.fork (leaf 136901614280873) (leaf 4522493)) (.fork (leaf 4456887) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4555261)) (leaf 673482905652376172523805573128)) (.fork (leaf 99516339658901) (leaf 41743278143))) (.fork (.fork (leaf 94018647187587) (leaf 1247920940039705221737177612408)) (.fork (leaf 4522421) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4555257)) (leaf 470758843163)) (.fork (leaf 16079734143533146123) (leaf 679))) (.fork (.fork (leaf 72022507954179) (leaf 141303956119745)) (.fork (leaf 52822711) (leaf 105014032031887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 35736342732825)) (leaf 51944013910)) (.fork (leaf 99515801968661) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4325659) (leaf 55827081)) (.fork (leaf 80823433846787) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 85218258296859)) (leaf 85218258313243)) (.fork (leaf 110511187435657) (leaf 134702322327605))) (.fork (.fork (leaf 4227361) (leaf 56711925)) (.fork (leaf 46732801122309) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 464584073995)) (leaf 53942691)) (.fork (leaf 56187573) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 122) (leaf 467805692693)) (.fork (leaf 5014110) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4309293)) (.fork (leaf 58384761) (leaf 56695539))) (.fork (.fork (leaf 62125695672361) (leaf 136904835899593)) (.fork (leaf 107211175518211) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 56875785)) (leaf 4342049)) (.fork (leaf 100617059377319) (leaf 134702322065461))) (.fork (.fork (leaf 4563499) (leaf 39033669476355)) (.fork (leaf 85214231748619) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 62129454243913)) (leaf 4456953)) (.fork (leaf 1005271995260933923337441165334) (leaf 139104933028021))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 124805778268291)) (.fork (leaf 54494462076) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 443777786579)) (leaf 4342043)) (.fork (leaf 70926889607261) (leaf 4243757))) (.fork (.fork (leaf 4374809) (leaf 54431396159491)) (.fork (leaf 72019286728707) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4489665)) (leaf 455590388467)) (.fork (leaf 62127843385361) (leaf 85218258280459))) (.fork (.fork (leaf 54663675) (leaf 42414448713)) (.fork (leaf 134705812644067) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4440501)) (leaf 130304007577645)) (.fork (leaf 575) (leaf 97318524526737))) (.fork (.fork (leaf 57285435) (leaf 70927023808625)) (.fork (leaf 68727329169461) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 931005867666333557036501762104)) (leaf 4424093)) (.fork (leaf 130303739076653) (leaf 65428391780451))) (.fork (.fork (leaf 31339772813353) (leaf 136903761928345)) (.fork (leaf 1168690358493065901385463300184) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 99509896421429)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 56335047))) (.fork (.fork (leaf 4374827) (leaf 5021748)) (.fork (leaf 4424169) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 732911280207620468745741565960)) (.fork (leaf 55073325) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4358513) (leaf 931005867666333557036501631032)) (.fork (leaf 443509318355) (leaf 127005338443943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58384737)) (leaf 45631544647683)) (.fork (leaf 4571529) (leaf 4424081))) (.fork (.fork (leaf 4325757) (leaf 673482905652448238364382052360)) (.fork (leaf 66527500755017) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4309321)) (leaf 61029942616163)) (.fork (leaf 4432411) (leaf 4243755))) (.fork (.fork (leaf 56628540137479) (leaf 106115691389111)) (.fork (leaf 29140078370853) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 643)) (leaf 985462536780692576485103419406)) (.fork (leaf 139103322218653) (leaf 4334095))) (.fork (.fork (leaf 99513654485029) (leaf 18144022437911)) (.fork (leaf 434515632827) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1129071441495734758279361364040)) (.fork (leaf 53959077) (leaf 4571565))) (.fork (.fork (leaf 51407077454) (leaf 56498907)) (.fork (leaf 57088803) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4473303)) (leaf 436126442177)) (.fork (leaf 137997233119323) (leaf 734096635537178628))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 136905641074869)) (.fork (leaf 56531679) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 657)) (leaf 671)) (.fork (leaf 4506031) (leaf 53328528793617))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4374825)) (.fork (leaf 48934106603603) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54843921)) (leaf 4596271)) (.fork (leaf 1143928535577249675705230868558) (leaf 4260121))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62129722466349)) (.fork (leaf 53331750395977) (leaf 4243717)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55433817)) (.fork (leaf 4555201) (leaf 4309289))) (.fork (.fork (leaf 4473321) (leaf 44025258081)) (.fork (leaf 693292364427837485998026178568) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2af62038a4a957703ec5254ab98f3e292a55bc4d114952ad60d78a4a95670c945254ab19492183c5254aaf94920b945254aad949611f45244aab9496057c5244aa99496201c5244aa7949615145244aa594961a4c5244aa394920eb45254aa19496029c5244a9f949621bc5244a9d949616b45244a9b9496226c5244a999496088c1234a9794961a2c123493f927e292a54aca4b046e2922549c3b714952a462dc8a4a951f0a945254a8d8bca0642545c59d08de12e433782030f0e048439a87ad0726018a544ca5301f92a1e372896d04a92a161a8838e949b0bcc2294a3d947a28e4458802b098a0a141468211029217c4521495d8d9a292c4ae895914992a0652f84770e7a219426a8895148d2a0e3cc85b7090a29fc26b83a7150628e44588a3d140e08440a48a710be20acc52183b5051a0b9c262822b01fe04bc5404a83850a0c5c4b5828c950315dc53b4a7f940e143453c4a7d9412198406a8a7694f714345048a798d8e29de4b4832094eb238447388eb11da18fa538ca39116226444c68211029217c45204a73923e29cc48e89cb139e29c42a64a73939a21e2538c8e30c0a07ac537c86509aa2252536ca370ee6248448f804f06861ed421088790d7a0cac3e8835e94d724741ce802914c929a640285430475238e41a88e311b623743da842100da0f5a471ca370ee6033435e806d0f6a238c2104a6794be299c23b886509aa1cf4523889503d601b44e7842094cf297c39e891b14cb272c2a64a5f8b4e06d4531c71103d620d45308a6311ba238c52f4a6394c6098432d8711057207ac43c806d13561082531c0cd07ae1dcc51b88db0f69298646f88e514bf28dc3da8a5d8d7a1dca52dc941110129661428317074d295e0e586b094ab2384473863f02d1294e1ce82df01c619cc45584ed0166205c063876494a323844738a370f6a013c3b986bd149f0d7c2104a4d83da0142524c8311491292e2b78a498ce20dda523ca471232273443c4a4793961532522c38f13121a0a521c98b131e29061c78a1b0d0528fe4b5828c947b214c51dc7f1147322c41684a378bca139a51ac5f3092528ce39684929463052c2494a2f8a5a124a516c213092528ae33e849294530e242494a27805e124a512c8890925288e2e384929443076c2494a1f892609240bb4a1d89261d740bb4a1b89260bf40bb4a1989c2156250bc1c10ab1285631c855894270f3c3534a1181861a9a507c61d0d4d28363538551078d282e3538239078d282635380b1078d281e353887d078d281635386fb078d280e24983050175280635386ad05f127fe35383cb05f127f635380c105f127ee353876105f127e6424855893ef104c2ac49f58f4e15624f9c4d90ab127c6317855893df0ccc2ac49ed807e15624f5c3190ab127a62ac82af048d279e2ac842f048d27962ac81d9048d278e17c808d0d4d278617c88510d4d277e17c858f0d4d277617c82830d4d276e3eb80ba93b3142c05d49d7860e02ea4eac0130175274e05d841d0eb1274605d81c30eb1273e05d833d0eb1273605d80470eb1272e05d88a10eb1272605d86b305f1271e05d83d105f1271605d80c505f1270e05d876905f127063018558937f0b742ac49bd8e7615624ddc2f902ae02ea4dcc2f9100202ea4dbc2f90a7602ea4dac2f9021200024d9c2f90f5e00024d8c2f909ba00024d7c2f9037a00024d6c2f90c6a00024d5c2f9066e00024d4c0ed02ed269e3ca8176934b132c0bb49a3863a05da4d0c88d02ed267e2e58176933b20940bb499b849e05da4ccc17711a6124a4cbc1770c46124a4cac2f102ed264e0bb881b092526460bb823f0925263e0bb83bd092526360bb88830925262e0bb82ad092526260bb87010925261e1b58246930b15fc123498384ea091a4c0c6d1048d25fe41483c692fb158c1e3497b84a60f1a4bcc6af078d25de1e683c692eb1d8c1e34973893e0f1a4b8c3c70f661a9a4b7c3c709ca1a9a4b6c3c70e3e1a9a4b5c3c708b61a9a4b4c3c706ea1a9a4b3c17702021d624b2c1770f521d624b1c17709b61d624b0c17703721d624afc3c70a9e00024aec8c1048d256e09a824692b31f6c12349578a2a091a4aac1f7048d254e333824692a30da4123494f848e017c2ac494d848e208c2ac494b8ab6091a4a4c247049615624a3c247079215624a2c247092e15624a1c24702fa15624a0c247016a156249fc39f048d24f624087589277058c3ac493990161d6249bc5490eb124d6119875892671a5c3ac493187621d62497c0a90eb124b64398758925716cc3ac49298bb21d62493c7590cd202ea492c759108202ea491c57d0eb124863ac86cf0175247e3ac80dd017524763ac84b70175246e3ac830f017524663ac801b0175245e3ac88b7017524563ac82d50175244e3ac8731017524463ac846d0175243e3ac841f000124363ac87b10001242e12382b50ab124260938246920f1f2c123490583ca091a481c355048d240600080670eb123fe000882d0eb123f600085690eb123ee00082590eb123e6222800091ef143c00048f58cc60002479c00107ee0be2478c0010f1e0be2477c1a3000123b6000802d05f123ae00085c505f123a6000870305f1239e000842d05f1239600087bf05f1238e00084f305f1238600081d705f1237e000834f05f12376000805d05f1236e000882105f1) (q (ReplayFast.packedGroup 6 0x1e62521c21114722d3c5214a7794122ec453b4c35966a2352619c8c50b22025a618c47f030130be21d86b0985b29fc2424c0d8b9a30325a2cb450ced30ae28e86d303bd2f9e5f3879898531d9435a848c984f025c1c78a390b2128fe198886b118a28fa5dac65515e530362978944981f29f43cc8c0f1312262c6108c0d074e0acc26b8bb4984b29ec2424c0f8dee203c53e846912d6303c5aa82b3176b29ec5da4c0d943e1a0c14687990e5218b41c18c0c98470fd43418729070530862348211050a0c5c1464c1387be304c2864c1f96aa14341ef82e70b6e0ed424282b30efa303c3304ba989462ea25d3c16d174d28f651e80149503082c5404bdf97be08d25d8cbb10aed29062348a409817302c60ec86b118a0a32605c77d181619825e3ca0706421e6414680d5118a1984435862c970f06ac27f83d305de1a7437e834908c22e1c5e3827d0ca61354267825516fa297c5b04c1b84aa3066267865297072c2450c8b130f222e0c1448c1785e6132260ac4110005268659f85fd13420662609c28d0f32304618b8be69807300c5e74c0f943a0e3c14687990a5618b4606c3f5118a21aa605c62d0f31302639a8392980f02ac602c10f05f5300e5998bbc970f2e1c5404c0185e616d25f5c98f143a287c1c7868317d61e625ffc469070614ac3948a4297fb0fd4520c3830a561ca45204bfb8462165a5cfcae5173d2fe6179883e96ab2d541464bf796aa0a325fac27d0c092efe5df828c97e711541f34bf18dc2190a5e9c5f917a52fbe3f582ec97db08c443a4beb969e135c29583a707ea18225f4c62d0cc12f9e1d384d6970b2e1440b4be596121e425c0cae317012f8e185827297c3044402b87ea94972c945254a4990ee228a525c35b0cb2292c0828a4897bf233451ec26b176304bc5d88a3d04552f3e04d8735179e1e1a5eec5f90d092f6e1ce82df04fa2f165e2852497b317e419f8bd78a3a0f9a5eaca790e8e00d25e9c21900c52f4618b8a3b012d2f3e28e87e307ce04842fc8bcb043209440314bcd95f6090a5e5c88b15e217225e4c69d0df92f1e432847707de1fac5e2c0570eca044435a848d07712f0e1dc811100ad2f061858130977f28741c78a598f3228e452c84d6970f2e1c1054bbd93922804501817e977703544074bb9902e2ede33980b309da22aa5dac48510ed2ece3638484976303fc3cc4baf86160baa5d6c54d174a1d925d5c1a513d52e7e032889d173e19425d4c553174f21fc0e785eb06f62a025d2c1ab09fe0f4c35a82ef091a1a741dc86fd02220d2402b81450a4a213c13e80290c0a0e7443280fd09aa291c3e88a4f10f222540f588e297471e1c39a4ba188fe05e24bbc8ad12ee13ba5cfc6e105412e7657181729737081c5ccc76503061ad43a84b8f971e236c3da83d714ce0fbc33988ab09da02cc40b80c70ec92e5e4cb8350928b1ddc4a28264972b2b945048a0705d6185c14f88710dea131c56a89b7137627aa5c9c90316320b3c5c8c13f125a08125c7ca370ee6033453383ef0ce622ac27680b3102e031c3b24b8d94be21e25c5c6730eca22ac5c4c0c709da205c0594b87915613b40598817170b031c3b24b6596ca23625c1cb3504a21eb456f811c97032c043aa4a4f91d2293c5304b7f958e098c3668344948f174c19584d510ca18145234b7d935e238a5bdc809030d2de64df8a1907aa0aac3774b7785e623625bac6e110cd2dce0c7877b10e2190c22e4b718c3e2dbe185837c96db202417f4b6b8dc2069a5b4c6430f6e21c4404877b05fe063c576854a96cf16d45b2c2f300212d8e46c82f3119d2d864d989af10f223a4530842106be291c3e8860516be174a537c89510f1244e48889130a9a21e43028a6e96bf219426a4a5f912a07aa540c4c315021e240ac8a5e95032a040b481eb16bb26b44714a798a1a29e25adc38f051a28e45acc285062d2d5e5a7868296ab08441428317074e135c3cc4b5387ea14ac1c74b518356026c39a87870cde228c43b84850a1a29fc1ef82e7076a0cfc28e83e70bf21a1407a896d04a92d3e45885f0947328e40a44a3b9476023a5a6c73d14bd298e3d28a62969717943f34b49810a21325a3c58904f52d1636b83ea968712fc0cd4b41862a009259fc8bf0bfd2cf616d8738967711d40aa4b398ffe14e259bc21d0d112cd61cc809e9667217c2d04b3185221ba2597c40501f12cb644885ce965710f40944b298f9a1402593c1e90cad2c961ac806a964703243b74b21894a062a58fc8c90c192c761718742963711ec0ae4b19900a150a58bc22f0d212c5623c8a489627056c5244b1190062922587c53f14912c361148a4896171a3c5244b0994920dcc2ac4b07949202042ac49f993f22922582c4bb14912c0e0cb8a4896030c445244aff8042292257ec8bb14912bee2fd8a4895f30b645244af788e6292257ac15314912bce12d8a4895e3292435b8a4a95df29240c48a4a95db29241818a4a95d729244638a4a95d329243058a4a95cf29241708a4a95cb292433c855895c729241c0855895c320ac5244adf8aca292256ec25714912b6e2f287a295b317942694ad78bca0ca256ac5e508320be2569c32f14952b4601e8a4a959f22645254acd8baa292a565c2bd14952b265258027048d2b1e5258601048d2b164308a4a9587168c5254ac18526292a55fc6eb1495) (ReplayFast.packedGroup 6 0x27b44a68ca105da2aec4bb4bb9822e2ee427f89ef13da253450f87c90d621d9435a848d0772044402b8cbd136a29d412a8653099e026c39a87870cde228c4f78bb90f921ac443b8485171206544da8a7504aa194c267809b0e6a1e1c33788a310ee12145c4898314ee0b9c1da833f0a3a1b4c4a689ed13de221c4f889b1135a238c59f8cb3195616ec65c8bb909fe26d453a82550ca6133c04d87350f0e19bc45187650d6a12341dc811100ae149436c87c90d622b1c50f839d14d60b7c01482b301c630cc3f582ed157601441ec8a6499732ee427f87650d6a12341dc811100ae1f243588ac70c521d5c08b8a5703d6278c4ef8cb9168e330c55d897699870bb454087eb1156038c2768a4701661f443a88a4f10f2225426a840d19760d140288b27154a2abc55e8ab3172e1a6c0c18b3b053a039c201809d053e0d1c0b88c7b168212ac598808b00a61e840ef4cbd856629cc07187eb05da2aec4bb4b89971229ea659c0fd073a0b7c0718bb909fe27bc4f6876514a61ad43e4848d0d620ee408880570fd60bb455d894d022e25da619cbb910ee294c24287c914f61ac40ca8b8992d6317a52bcbb909fe26b447189b113de27b44f8894d169209c45388887197216ec3b28cab0d6a03f4246839d14a60ee416f87c90222038c3588057158e14943f586d905da00a455d805114ae24bc4e5854c94e326d453a8255135a238c4d88a7d181e29c450f8b8914f625ac61b4b89890a0acc6078b8911461be433783850f0e109c39a809b136a29d412a84cf0ca6327c65086b105da2aec4bb4a71914616ec3378cab0f0e03f439a809b099e194c5294a7d92d60a344da8a7504aa3304658865307ea133c462809b10d61cd453e8787101e19bc5f7c6f7114532e65dc84ff13de27b44a68a1f022e221c3ab81470eca1ad424683b90222015c65c8a731982038c5f789b514ea095432984cf01361cd43c3866f11461bdc4078a7d10d629c455d897694e31ac43e48a79132629c44bb828d158630ca65cc2b3171212144b58a7b18be260c65c4b89936a29d412a8cb317112ee64da8a7504aa29e407a898d13261a1462f85f914f6329a5c4c9ad11c607ac4d889b514ea09545c48879112a135450f8765177226d453a8cbd04a93306539876517732ee40714cbd94e60acc43b88a30cde1e1c39a809b099e327c32986b1194232f41764cbf8cde1e1a521c93f03a128ee51d8591062e290c1464cbd958e2aec0288cbb87b2325a65cc0d112e612aa5e8cbd1051932de2f281b2996b2c1c56e89c10d76063a659c65310ee133c4518ba3813619bc5d14b89943e246448f8a4f0eca0acc3e888770ba6228c26a866f192e1e1c07187350ce6026c5c44a7d94fa18b43cc4a6d8f360494539876504fa159c29282ef00ae1a7408886fd07720d2424681450d6a213c27f8a6b01ea03f412a88e114d932662db833f0a3a0f9c2fc8685143e239c12a80f502d213fc5c78653099e026c39a87870cde228c43b82b314e632643b24cb1931a26445204caf87fe2a8c2cd4c7d964631f2656c91b192e038c33988ab09da02cc40b80c70ec932ae01c843f0256293c654c32b10f129fe28683df05ce02b40e2813d04ee007c29b879b0dca1a1412a85f914fe329e1f384850a3a16dc19f4ca590ee2d4424287c914f62e3c0b44ca3819a0f5c3b987b511b628da5aacb5517ff317c5ab4a79936a282453a8a7704aa0b9c07a86850bf20f9c28e833f0b6e0ed424282b3177e29e2610cbff1841328654088ab09da02cc40b80c70ec9327e0d587c9171e05a44da8c8504aa327626781e299370fd44b08965131a26445388a410b22091404b8acf02f5326635a827d091a2f0e5e18524992f21943028a649713133c4558653171125de591893f12ed3046591893f03522b0c0e84c5998b2304453f4c9593060c340684c9393f22ca43a54c9193fe27ec50c85710ddd2d664c98a7116b20a32647c1ab09fd32365c78168991726d453a8a7d04aa203c19182a30b3a177c237807f097132264fc8b291021321e02c8aa50e49291650f8a1d1473084451c8b4f14892ee60638bb8990b2ea43b24c8388220c02640c9e113be273c4e5866503e217a458b845e98ff01342c581f096cb2d943aa4c7d8e1e2e0263dc3c115de207263ccb230e1e31c2639cb29158e31ca63bc67507b531d6371855f01dd31ce3ba8abd09d131c6571875516ca29a25d7cbaf06f931be6338b6714d12dee17f8b7b14d12fc659a8a0113f62f2c4538bf1034d31b63e486b098d708442c84c6993f2152c085874a98cf27ec4fe81be98cb2c241ea8a190f21318e0a2884e98c32ca44fc874a97b30bcc3a94a8785662f7c0e2813d04ee007c29b879b150e1a145418bd898bf286c52cc38f14b20a3262ec34118b7197c1534c5992d60a3261dc9ef028230ea5a6c3ef169a153262bc01d0ac222725dfc79909ae2efc1d34be187722f841764c55861602725dfca1f177e26244c58683051a2d3c5f5c31704220a12607c6f7181e203a5dfcbeb177d314e56988d4989711a46254c4f935e313a628c9b3189f306c5c74c4d87ea0e0c625c52b0e522912624c6f3108d2f1e4b58969178d311e33780de988b06ac3e48b8e98870a1c004899498831df42424c3f9282144261ecb290e9530ee4fc8b290e9530e64fd89fd0c6d30de61083a709ae))) (q (ReplayFast.packedGroup 6 0x15b45238cbb15fa2bfc34d8097019e01dc1894a478ada26d4646809b03561f24329803707261ac4563826307da0d1418980230c82255c59c87df166231142dd80630ba231ba65dcb290a9529864da8c8d0ca600dc2ce846f097201fc2ef89d1194a0acc151879914720a1462c8747006a203c5e383f514c2313e2358683169e14ac186838e94c326d46468653006e167423784b900fe177c4e88ca505660a8c3cc8a39050a31643a38035090a21dc451866f0f0e1cd404d8203101e2f1c1fa8a2109ea0a7c18d84af14c229cc627868294e72d3c539852b13060e3a52dcb4914b62cec5304a5b969226d46468653006e167423784b900fe177c4e88ca505660a8c3cc8a39050a316424288771146080c4078bc707ea0e0c52d8cbb14b627544e88a2109ea0a7c0818b490c621eac57f89b5191a194c01b859d08de12e403f85df194a0acc151879914720a1462c8747006a121443b88a30cde1e1c39a809b035613fc1c98203101e2f1c1fa831b0fc2272c5be81eb136626bc4c4838f0eca14ac35a8469091a207c1dc811102d2015c5ed8ba50a4a03f42a6827d195615b45b08895081a14a464c84bd004616ec59c80930d3629042c18121056e291a65dc683169e1ca42958629071e2b244c18b9715a620cc0904a85940227ec0908ae1161e10ca52dcb49136a323432980370b3a11bc25c807f0bbe274465282b305461e6451c828518b21d1c01a848510ee228c33787870e6a026c101880f178e0fd41c18a2109ea0a7c18d84af140227ec6278683169e1ca42958629071e2b244c38a5b150929ce1c18a0113f62d3c394852b0c520e3c5648b9714b72ac4569812115c210ca627c1ab09fe2f1c1fa8b07139624945be81eb136a26cc4d78989071e1d9429586b508d2123440f83b90a5204440b4805717b62e9429280fd0a9a09f4655856d16c2326425e8023112a16ec049840d137a063c56e869a99331afc3f6802294c326d46468653006e167423784b900fe177c4e88ca505660a8c3cc8a39050a31643a38035090a21dc451866f0f0e1cd404d81ab09fe080c4078bc707ea288427a829f063612bc58389cb124a2df450089fb136626bc2d48713082a0e3c090852b17962b842348b4f1672207c341876502d22f6c5d280fd0a9a32ac2b688bd0d7e063c4de85ba948f12cc0314ca5939626d44c6838f191a194c01b859d08de12e403f85df13221d943418ca5169e203c29583f5178d32964e889cf139a1bdc15188a3056619bc48e81690f0e153439a809b1749290659a8a0113f6041c587870696cb26f44e88ae316322d941c388b30e9e187c468829f10e213d426389eb144a28825b2cb2315c631c43aa8b650c4e1fcc43884c70faa27aa609c96b18252d965918ae316322d943a74bf78ace0bba5aac993132226345aa4b89964a1f3a653cb1f040125d65a3846512ea17ba62dcc5b06c129e64da8a7504aa29e407a898d13221a146538a7b17121a0c5a7896b17ed329e65385f8974f031c5d34bbd96661d7c5de4c77911e31da605cac9132e17d45658a8494ff25b453f4c458ce622ac27680b3102e031c27f87c90d6a1ac42468abb17c12d464b38961130a122c2214cb1912a140a61bc96b0eca29f450f8c3719620acc5a884ff0d6a12340b483b90222015c292827d14de1d944cc8c37143e32c41598b5109fe1ad424683b90222015c622809b0e6a1e1c33788a310ee121460583f5148229f44f78ca502d22f6c07e852504fa291c4c18ac913de27b44f8894d032a298448289ed129a328c53383ef0fd60bb449f8abb1932252c3278855022625da530c5bb025620d45308c4f07de1fac1768abb0066296c55d892912ed296e49f8a5b0d8225f40e887b902260a1c42a83bb0c9e29ca652cca50d6129be47488f11236325c47184d503d627345374a5b927e20e452d8b8790aa193c4a54c4f94ce328a494c7b9084e0a1c1c281fb0df2072c028892f1252248a628c07114db13c42134c998066253452d81470955296e2b982870776296a658cc4501361cd43c3866f11461bdc4078a7d19620fd45e38c0b090a16dc64c833f0a3a0f9c0b485f90d0a29b2539ca5b130a252a622c76514fa06ac27f86b5091a0ee408880570a4a05a45ed827d01fa291c3e88c4511d62942622c765035613fc35a848d0772044402b852514fa05a413e89ef13da27c44a68999188a29cc35883f51482314462781ab09fe2f6c07e8a470fa2293c43c8b8705da2aec56388e303d632ac44a85bb09aa32ec0ca80510df20e142138abb127e00cc4564a738eca06ac27f86b5091a0ee408880570a4a287c13e8b8f14e6194c1598037099e167412a846f097201fc2ef82a3178e203a654cca90fa129f64f789ed13e2253450f89990f3229f44d689ed19662ee43b280c7102e02cc27688ab0ce6328407182ed148e294c3e88a4e94a726b447181eb136221e444a8bb914a610344f78117197a1ac450f8cc10566295c3cc8a7513c6277c4a68765193e031c04d8817174e1cd4059878709da19bc45588a30ce6329407184d7147e0e9c4bb8a3b155e2b0c55a8ac1012e060c34d85e301ce0a74201809d053e1f84257817104822bc465c8913196929f64b58a7d14e20a341598c0f114619bc3c38735013629d46428c9f06a61ac4645862d10d623141fa8195148132e63868370997b) (q (ReplayFast.packedGroup 6 0x30ce596884294d72cb40fe4c8b965e0e92607cb490f5529c659f85fc92272cfc0114cb99632081251dcb2d0a3128fe596866a993f25bc3a64a5796321f9265ecb1908ad294e58c851e99432c6409f4a47965e14f25dccb2f044d3116597868c975b2b940324a85965a18da56fcac715bd32ee4fc8cba991327dc644499d92a625da64dcb351935290e5918a4298732cb461c4c67965a319a634cb2918d130361628c0c97032c8c5c0495d965225725e5cb35179531ee5a38c7a951b2a5c5464b9795922e5a643cb47190d32be58f8cae94e72cd43ad8aad09292e4e4ad8b9298fb27d463e4c3b95fa30ea60fc96b183d29465288342989f27e457e8cba969f24fc56088ac97f704843f1878698cb265c4ff89fb16f231945fd83a0996b10442934adf9652014410484e894832b7c5204c97949e13544da8c9704fa05a2605cb250dcd29ee592840294ef29dc17385b7076a12141598bbf14f532ce1798686979b07d41388a3894df10dc3c3863b0cdd2e9606780d701dd2f6e4e689cf14d231bc5b0c61f19572b5418586f4994709846514c638d3a1bf41a48c6294cf007c13b8a45827a304e0e28bdf97be02b41738c13050a29141ef8a670a192ea65d4876494c30b9c1da4a5f8bbe306603f8a8789723216237859d1897312c1a98c8494ff0494478c8f114fe2d545434a6796aa0aca478cbbf14fd312e01b86530646312a5c7cb8f0ca6133c4d988f104a929565338a54971f2e3c52ac9b102d1312e6258b8f14a9312e64682549843182461083f4935f26bc60c8c4a935f26bc52f8254946f28dc533cca307de299a625cb8f146f26b40b44a5d94ba28da5e3cca901fa0e7416f827d14a932a665488f191c2239c475834294bf2384473804e995b329465684d4994b329452f88f111c532964748a5110f132364da8c8c94a3294465280bb0fba0be2652cca50eb21ccc05d4ca580021fec17c4a5194a23294000853305f132963ac82d70175294605d813905f132a647588ed1952294252ac8eb11da295262ccb470481293e5be81eb136626bc2e988950fa2293c43c4a398f3228e41428c59090a26d46468653006e167423784b900fe177c5be81eb13a2288427a829f194a0acc151880f178e0fd42c88877114619bc10187870e6a026c1c981ab09fe312c5308cab0eca1ad424683b90222015c292816904fa2d8444a8bdb081a06ac27f87650d6a12341dc811100ae14944da816904fa272c4d789b3174a153453789d70fd619cc45584ed01661d4417b81d506360bac5838bcd196627bc5a489191652075450089fb197620445768aef15f62bf42cf8aff164e0bb434d8183012e121c60581c9151e1b8c59c826f0e0e04825e6c76513ae2ca41758b07179a2bfc2eb8cbb0fb2059a5e6c4af05d606ac27f86b5091a0ee408880570fd619cc45584ed01661d44659836f06360bd42d28097179a12bc4928cb4979b1a6c5e68a0113f62d3c567826f012a11925a7c12101962f2c570843316720cd455884650d02018a5e6c2ed15c627cc5e689cb136a26cc4d78b4f04de2a4437180ef125615345d28168969f2c1c4928a0113f604840658bcb15c20cd40c789bd15b12f365e68a0b140e28044fd8b41108a296c09080cb066a2f2a655ca61136a323432980370b3a11bc25c807f0bbe274465282b30546203c5e383f5189618a417b88870f3228e41428c59090a21dc451866f0f0e1cd404d81ab0f9213fc1c982030b22288427a829f063612bc3f089cb1946299c5be81eb136626bc3588ac7195626d464681ab0f921ac45e383f5169e14ac1c78ac7140227ec0ca8983189e29cc4ce83ab02422a145e5809716720cd455f846510b6018a655c6830eca1ad424683b9022205a402b83ef17b62e9429280fd0a9a09f465583ed16c222542068bad136a32343e4872f0d612eb65d68aaf188a2af455f869b012e2b7414e858312b21c3c1a283d90b752eb61f68ac7124a19043ba8cb50d35302e49f85c3022e1cfc1a583f31495275e6518a67136a0fbc0b44a5b959e09bc2324c3d96822112659cb07155e32cc2eb809715862ae4176818313e6081c61e4cb3955e2ca45838cbb0fb2059a627cb3b01962e5c569812094c326d46468653006e167423784b900fe177c4e88ca505660a8c4078bc707ea312c31488870f3228e41428c59090a21dc451866f0f0e1cd404d81ab0f921d1c4e589b3135e00d45308b3b189e32cc4e88799136a323432980370b3a11bc25c807f0bbe329415982a3101e2f1c1fa8a39050a31642428877114619bc3c38735013606ac62584ff16fa26cc4d78a5b195603f45ed816894b72c1c4e88a2109ea0a7c1758799136a323432980370b3a11bc25c807f0bbe329415982a3101e2f1c1fa8a390b220a1462c848510ee228c33787870e6a026c3a3803514b6298462789d7139626cc4d78887103e18a4605838f0a562d3c3418169175a328c53383ef1676026c0d584ff16fa07ac4d9891910f21d9444a856d17b62ee420686bf148e27dc2dd4bb9967614a40114cb38d622b1c65989b5191a06ac3e486b1136626bc3b2895902d22e942a683ed16fd32ce3418b4f0a560e3c3b2898312b205a45cb8ba5154a153413180509897312c1c14c0b96522cec58389890d062d3c29589831816025c57f8cbb0fb2059a64cc26312ae0d1449e8c98948f) (ReplayFast.packedGroup 6 0x26ae4d588e29c432fdc36c8c631786387e53c8c7989fe30a25c0cadd13ea27045c08c790c4e141c6fb4e1d971a2d7270dcb5f123a38664e58db29c2f2bec6e14e15939636c46a68add194e33846f1c85d1bc5384e57d89ed041e081c6e18b631925384648e8c969697248448f8a510c7e07245a54e0f932226342348bfc9c1b383448e89cb17e9383648f8b5f1c17273c4e68b8d11c5382636c891d1b62346c48f8cb119462d7c5ae8bf49c0f27cc4fb8be1146e295465188e296e724945838b7294bb013c21087b510f216ec11086ed0c56297264ccb29167e32625cfc96f165a2e7a5b4cb2913f22da25a5c04f169531762828b1912ae31cc62e871c98e327d45918c7098a7013c21087b510f20cac6294e05809e10843da85bb0072297263cc9f5160231e263bc98518ed25064a0865f0aaa22025f2c997021e215c5f24e03928202bc0b788809c0325044258819110133de492849d04d233da6ffc30b0752336a6fec9410b320eec4404c9f953213e430c8c9e9bf7250427c869f110137e64cb86e107f62f926fbc9250dc21dec67b4df5953205d464f4df3928208f44404df1932e0a245f24def932e02445f24ded932e165c5f24deb924a12bc67b4de9924a1b1467b4de7924a034c67b4de5924a0f7467b4a5b958a296a5a8c675120e2d425c1c9970ae22e0a58ec9c5163a0a3a6f1c9c5163a03ca6f0c93f16460d2a6efc93f1646191a6eec93f164622b25bfc95916522dfa6edc8fd162e0e526eccb27010d375e59383789bab2b1c59486409ba72b1c59480509ba32b1c59483449b9f24fc59188ac9b9b24fc59184ee9b972b1c59481ca9b932b1c59484e89407277c590864a96672ccc50184989b8f2ca44fc84889b8b2ca44fc881093732c5c4dc845e9b872b8c5918754973b2c8c5ce4dc196462b8c121490f96462b8c248495f92be2ccc48788849b7f013c21087b50ba6314a5d6c96f021e1f1c5d64dbd92de104427e8bac9b7725bc3708651175936e64b78123175929fe3b2818314fe159c3104ba78eca2e9c0c14bf78eca29fc5fb4bc985da2f241a4846095030bb454080b309d92fd60b48bf50a992d365a6816898c7318c0b44db782d209f416f4db582d20fbc23b4beb97d60a325d8c321006a1b1c3a34a6186420acc5d88a6097530c8401a8bb10c252ece5d9832097772eec1904c19856610dc60c8877009128f61598035147a0ed25f9c2b307be2982524ca490565297e52f82a30565321609081df190a1f8c06f4a87950e080c0904c138242304c5f94a45948a16140ef4c4783be311c6424a6784aa018c53387fd01e9327612a86b1193a2ea25eec25517ba03d26d9c54d01c618126d8c0290a9931ae635809697bf2f7c27184369b5f18ec21b4c0980c630246254be997d21e62478c03507be184a617c8f1185d252e32f84f712952a3632f83e1151936b632f83609b57197c44f4da98cbe1bfa6d3c4f103a5369627885dc9b4713c410a4a21821e1c145104a0f821e12845074bb5821e2ed24f5c10f07f227aa6d0c10f0b55367e08788d69b3b10440c28a0e9b37104407489ea95ab104434a8ad49b33104428d4d9788220afa6cac4110b81364e20886449b2310441cd4d8f88220e82579c2f300d22bca6c6c2f303fd362e17987449b130bcc3554d8785e6085a6c2c0af0236252a491c0af0e2e248a6c1c0af04da2a326c0c0af10f535fe05785be9afb02bc0a74d7b815e071a6bcc84b0f86252a5cbc84b086a2e5a6bbc84b089935d642581ee9ae7212c08a4d71909616f26b7c84b055135b624e81e715e535ae24e86df13d535a624e816115a9359e24e821e9acb0c2c27a8a209ac70c2c1c84d61861622a26afc59903f6248a6aec5990a41356e2cc84709ab316643504d5789f2145c49148ef89f2164c4774d5589f207745cb4d5389f21dfc5464d5189f21aa26a7c69b04420a5a6a6c69b073a1032531c69b10ca298a651c8790b760cac0954cb190f216ec6588ca29a971b843e08a209a931b844178af29a8f1b8426389ea9a8b1b842d88ad49a871c245cb4d41823e2e5a69fc629172d265605f89949a7b126c4ca4d3b8856252a69cc137124534de22789229a6b12c45464d3380b62a32698c119144134be1588a209a5b10c45104d2b8ece283a694c56b15e5349e1ab8af29a4b151c56a4d238e6a026a690c3d305dd347e3b5848c9a3b038c16f4d1b873a03f2540c8ab1501297621f8a5c98a71f4452ec35f14b931be5968c6e969f2c8c5a74bf1967e2fc262bcb2d18ad312658f8c4898eb2c7c63a4a5b968e296a5c8cb1917212cd659a8c529a332cd40024d1796720eba68acb3f00a5344e59f82ca965f2cbc13f4d11965e0fc2687cb2f0db5343658f88589a172c6440a4d0996321d3a683cb410b0134165a4807a9a072ce40f94d01967204ca592cb2501ed33fe58c871c99fb2c7c3714cfb968e119267ccb35086533de583818e99eb2d1c3514cf3966a1c1a678cb35023933be59f85e699db2cfc3904ceb967e1172674cb3f114d339e59b80d899cb2cb419c4ce3965a06fa670cb1f0b05337e59684de99bb2d1c4574cdb93c6029266ccb470aad335e5a380b699ab2cfc45e4cd3963e03ba668cb1f0515333e59f8198999b2cfc25e4ccb967e0c4a664cb3502f5331e5a382cc998b2d1c2f74cc3965a01f2532cb2d06d9)))) (q (q (ReplayFast.packedGroup 6 0x3ab46468be71842221c7578be71842045c541833f17ae275c4fe8a0113f6348c5e98cbf17f629245e5879317da3ac420585d119be2d045a78be115b62d82758c42918cd3abe0d58c6d157a1b346e94ead985a25ac5248df11a06307465f8bcb1a461e4c0d58bed09fe31b46148abd1d5233945a08b4f17c21e1463586cd08d2221c6e94eab9752292465f8d23035631b455e8e9997622f9c610888712b23a646e94ce395060cfc6468a0113f6338c6168be712d62f447558ce505422dac5e58bfb1a4606ac4ac8c6c99c7384464689d713fa28044fd8a491be232fc5e58d230f2606ac5f684ff18da30a44a88be10852338a755c9d70f0a39c2671c5d119c533964fe89fb19ca102c66f4ea9822e29b475086f91ba53a964828b909d4f246c4828957158e3a9c48d8919120a255c5638939127606b46e881c9021a0a9c6b88a971bfa252c2c38ea49d4f295c2f0863d114a35ec6b880831933374c64c8aa110763982752c83b12253a8e4b189611225301e6038dc09d4311a425a82d317f93a7e6fc848f19ad3a6e6b38c2d17ce0fb449e89130b523a6a56dcd67103e221c48d891d158e374c6e88aa107da24f44898073107616a469d894112d634f26b3cc2d17ce12d41698e9b92d62ffc5f54ba393a230845f38c29185a13fc5248ba303553a564da89cb149e2d7c5fa8c29178534564828b909d1f2744541833f17ae272c59c8a4f136a2f9c5fb8c2118c6193444388c31d1e06ac6918d151d1e06ac5f38c21110e2744541833f16723a545e18b61157a256474c8dd29a2b35346a78db71b622df45e18b6112ae345448d891916fa2f9c610864d136627a474d8bd29a2b13ac68a8e9d17a534564fe89fb0f76345411280a11ace300456d4d1592ae2744541833f13fe27ec3778a19120a28e452b8939080237446158b490f42345274ec91b123226cc74dcb9318a606b45294e9992d6257c5f54b7d93662df4702cca311be23944748e049d2b19345eb89b5136628045be8db7192e346c48c891b1946241474a8bd313d21e4c5e78e9718a606b465e4e97801e394a74ac905123624643268cbd035a0724749ca8f153527a63dd89e89d1f323427f8e8f18d93a466db8c2917853a3e52789b513662df45f38c2918422f0c32688871b6e325c68d8d4d1232328c4ab890518e624e452b4be397c62f2a5d4ca07175135b65f38beb136a293c6a68db7178630a427f81ab1a4632fc5be8bf718c6230c6a789b3139636c448c8ca31842207c4e88a83067e2f5c59c84b3017a1fd43c08bd31b5e2f446b689e900f218947478b0b14722d6c3c68ce7167a0c344894e8f97ce308440f8e8f0f1a2d5c2b6846b122535b669189051b3d27a65f68d9113fa27ec56dcc6719be0a5456d4d9f97ce308432684631b3e30aa647cd23191e30a26f8ca83067e32344798a8717f638e671c8a4897c72c3c5f14d9f8802256c52b4be386362f8c0758d9f182e0ff458389b315fe3a3c140878d1472144c6f889e91ad93a3e57f8ce718b228b4746c51314712ec62868e87140e2ec2745c955071a12aa744ca4f13ae26d45e18be11b6e25541c68b4f1a993a1e64688f317de297c65f8e389bff28044fd8b1319f12a6e2458d329adb35b454d8dfe9d0b2b8c58389bf0e1e37dc6f28b8111a2366c33d8d089777281c5dd4e8392d22eca740c775157a374c73fcd0d1b461be273ec20f121d39ee50b80611b79339e50089fd19cd37865608de09cf3388448f891d1c16272c6d84e77952233f273ac96b18be1432739cb550a1939c64aa895916c22f82737c5a9096a34fa736cb03121d39ae22c8dc695ab273c4e68ad49c1735347054e698fde243a5b0cc2f185129565158a331a2528be51a8a2f1a25336e54d82f3045a336a51bcbb71502275c51b8a5516021c3c6388a6913be2d82733cacf198939962db896914c22ecc5df850c92bf1cbc0ca8bfe9a07302465f89d11491240e48188cb1721346661a8d191a060efc1608d5912bd340e61a8d19077e340a545c9cb1699312e5458c4a9c8b2b4c7224e6397f63022665c56d1995312655e8cd293b31bcc4f68b011126370c5d08c15084a1c6c67489d9189139866fe8073170d397e4ef88630c4e370c487829515b139764c38c429c332d7c1ec8e189cb7237c4728dbe94bf274452f4e598f2e37d272bc887130e16a42208d3f154a374a72acb851501394e4838a931a6529de2db8a7716aa3092728c0891a15393e4f189df01ce29ea726c30d1a7d31362348c4c9c9738ec71f8e4716aa2922724c9cb16be390c5c28d4d176e033c6d94e4794122ea64b48ba89c8b346459a83bf12bd390e68e8e41970a2eda70ecca51c3a237c4728dbe9c7f28242868bb192d22ec271eca09177538ee53a8bef14be32fc6608e399a462f125ddcbe91775378e44384691b022d4c63580191596350a653cadd1396329c6f18ce09c6f282471b8bbb92d22eea71bcbe91c1f383c4c98c1c9c6b388448f891d1c6a38cc70e4e35923a38ba719cd4d1c63272c6d84e2f94c6272c5fa4e1b923e247470d89cb1c3a2d325e2c1ab183613fc5e28e1099c32b746704e2d9c4a2d6a715c4ff178931e65e18bdd18f138a64c8898d1c4f31ac6138e2594362d5a70ec9b11c39388e6178c29178624745af8e1b176e2e146368a791357272c5fa4cb1996226ac2dd85d30255) (q (ReplayFast.packedGroup 6 0x13fc0d58d2305561aec7928ecf16c227dc5b48f171a26089400383e516f21bbc51c8b5b13ca28bc52a8a311b8a003430b88cf190636546cb8df71b0e32cc5348aed15e22b9c5708add163a2fec5928ce50cca2f447908a029e4b2ea435d82ab130a30b44b58c2909fe06ac69189bd177e2a0c19f8be717d630844ff89fb16e633ac5788ae109d631945fd8d8f16b61bbc56983ab13ce34fc74e895f16c13c8e61e890e97c726f467b8a9515c22b745fd8d4d04de2f8a790c3c319b13b3e4c28c2d177e2a0c19f8bd717ce3084443896b17d6257c4ac8ecf17a2105c5e98f1f8cea3c3a672cacf130a0eac668c5f51a7d2cd64098b349d1f2dcc6758af11e3b07345ec8c589d87204c6194f079e0a26f44e58ba9185a2f9c610888703aa25ac5f58a4f16be32344eb89b513fe27ec5e18db717ea3c1c6a68ec305561aec4f88f1d1e0a27c45d486bb0556293c4da8bc31b6e3c1c6a68c2d13962d7c5fa89bd177e2a0c19f8bd717ce30840ea896b1a4632fc7478bd319a226d44de8c2d17ce308408b89d71d3a33ac5ed84eb0ba22fb45f08e711e36339278ec1ab18da3c5c5b48e9d044a18440038d1316722de437783e51dbe28e44f28be1145e29545188afb1b8a003430b8c831b2e37dc534866515e22b842e883c319b2345a78dcb41169d3c263c68ce69e0f30b44c289bd17522f9c610875712d6275c4ff89fb15ba0aac35d8b731bee33dc14e88d10c2e08945e88b790dde2d6c4f385f5159629a46278d3f0e1e06345f08e71012a12aa78cca3119d92bce15b8bda99b7336c5794e9d96d233aa747cbbf15060cfc5f38c211df22ce43648bfb1a2b2b840658b729e0b2ea47828d15185a2f9c610888712d62fac7478f031d862d82747cc2d1a2a2f9c610864d1d1e24144ad814719713c165d48d15185a2f9c610888712d62fac7828bcd17a23c0c7858b609e0b30b45f38ba91a2a30a427f81ab1e0a30843268e9d1e3226144e0896b185a2f9c5df8a83067e30a427f81ab1a463c1c4e58c21110e2fac75f88c31a36353c6d88add1bee379467b86171b1e0ff47848c2d177e2a0c19f8bd717ce30843ab8bf713fe27ec62789e713e61bbc5e48b310f763a2c5e94f0996c225647678dd31ba22f4455283ed14822d5c7848bfa9e332df4482895b028e32e276ecedd17d53c5e6188cf715da32ea78ac9ef19753b761b384491d5d2f8e5628cd29d1f272c58f8c2d12d630a427f81ab1a4632fc5df8a83067e2f5c5f38c2103aa3afc5be8d1b1b621aec74786bb13823afc4e58b7d1a3636c458f8d23185a2efc541833f17ae2f9c6108b310f762f4c5f18edc9d1f3a3c35d89c11d7e272c5be8d1b1b622c7c6168be718423b7433a8be29d1f2f4c66889e993d213ac6754ec392b23b0a5f1cbe31d1d334659c8cd097c73afc4e58b7d1a3636c46168bbf15060cfc5f38c2112d63b7459c86c906120d945fd8bd115c2032c5f14f138a5e3c462fa8bfe9e1f30b45f38c210eae03444b984aa9e1b26146168be718421d5c068897309553c2e4ac8ece9e13317c1d58d3e9e0f308459d825f01962d6c5fd89871d693c166168ba91a2a2f9c610864d1e0a24144ad814719713c165a48c2d12d62f9c5f58ebf11862df46a78add12be2d844e086bb1bee185c4f78c4e9b3f363c6f24e9d9396348c5df8a83067e2f5c5f38c210c9a293c5af89b51b6e2fd468d8d4d16fa2b74482895b028e3a745e989c10d761bcc6cf8b729a2b30b44da8bc31b6e346c68a8b7c9e070d9c2248a38943f2bec65d4d15978626d45278b5f13962fd45f38c210c9a256c0a38d14943b30a427f81ab1a4632fc5248a1d143e3ab2780cb310bda335435c8c2a9dff11ac1868bfe9d872af47614efd93a238e277dce6f17fd3b4e2338cd5126e32ba76fc91b12323b7c6578a8f1da53be648d891903aa3b5c76d81c89d633ac47664ef79236246476b81c9151e312277acdb71a9938e62db833f191a23cc6238c2b1c713bce0868d710b0e3354538856d1de316a46214eef92b21b346e94b7196e23442776c0891a1d3b4666a8a710ada3b42770c9d11dc13bae4b18961199d3ba670889d114913b9e6468a4f18da388c0d58d23197e27445244ee59d823b2c6144ee39d7e26d468d8db713a2272c5e18db11dc324747664edf9582334a603c33517f52d8e6e38b631cf930e66038c389dbb246c48c81d51d7e230c4d98ed714ba3b6e5478ed9920e2a6a76bc165195d3b5650c8b5a9da705940e44cd1866a112c20b8bfb1b5e2f445488749158a3342768cb570b52317a767cabf15be374c5ab801918bd3b365248c291d9732fc27f8d2303553b265e981aa97c72744541833f140227ec65f8bfb17c636ba763caa31a653b163d08a389d87257c6e94ec196aa2efc5244adb92ae2b6a75fc9b517ee318a75ecd23149232fa65ec46b061a1e0c7134a5394a6250c65e4ebb9d0e2eec6108e0f17ce30a461684ff0356348c65f8a49143a287c6264eb9930a0f6a75bc3ab1d6b2b4c69f4eb3951e0722758ca1f143a2fac757cb5b1d3726245ab4ce392aa12aa5bfc3ed16fd3ab65ab8b52927b1b345bf893d12253aae6468a4f136a38446db8c971a9a3aac7088a83067e2f5c59c8c8d01ae20f403b8ead19c6340c5e98c2d03562f9c6368c21157a359c443881f1d363752756ce87177632344eb8a0113f6) (ReplayFast.packedGroup 6 0x374c56f8d23032a036c65f8a1d1c4e3c6c4b08965048a0f140ea89d1127616dc4798b5116963b4468a8a731be13c6e646841718de33ac5b985d1039a2bb45788bc917b23c6c66b4a738d92204c5394ed196721c5465786151b5d3bde4ac89cb149e2d7c4da8e111b6e2fd46a68ef7157a374c56f819501b6389a797c5d118dd3c0615586bb138227fc4fd8df71bca190c6c78ec59a262de476249a1970206ac27f8eed841e2e62755cadd017227044e8893b11e627fc4fd86bb055637dc6f28b730c86363c59c86f303760b0c6898b79191a37c451c88130f4238e45358e5303c21f145a58c1895e706543978c429e57051c4828cb898973b845fa4f299e5237c2646c5b7067e2f5c64688f317a62f146814d19963e27044e8893b16b229246108245154a2a8c55f8d1917a237c46258f289d1f2fac16984b51c593bde35d82ab137a274449d8a4f196a353455e8ef71e522dcc6758df115da2bc454a87b71d1e334c6328a210f1a1cac60c4ef796723bda65acadd053a2dca673c95115762b7a6b3c9d70e1e2f844a88abb12ed321635d89c116e53c165768df695b7081c649493b985a2f9c4b5893b15b63abc5e88f0518421d5c5f585291b2a317c6068b569d5f2fac2bd85131d5d3a362bd8e8c95b73c142948adb1e0a14a46428bc31ace2d82642c93b16923c146168be718421d5c4da8db71a362df43f6898512b603444b984aa92773c14294893b137e3c146168be71842207c5df8a83067e25ac5f589ff13f62b6c4fb8c85178630a427f81ab1a463bfc6738c2d12d63c145f38beb1dfe32145e18c2909fe06ac691893b15b627dc4e589bf1842207c5df8a83067e3afc4fe89ff15fe32ec0068617196a3cac538891315e62cf46d88eab0bda3bb2755cc2b1e563aaa673cbd11b2a339c4d08c5f16b62cec5ab8a191e2e3c0411286ee990b24ec56d89f7139626fc7828c2d17ce308440f8bbf15060cfc4b58beb149e2d7c4da89ff13f636dc5fa8c8512762b6c4fb8f05185a2f9c610881f177e2a0c19f896b17d63cbc6738ed0990b2f4457f8cbb001a185c6418d8f1dfe26147688b391e52398c6858089190a2cec2d48ed4990b3bfc40f89130ada09745ab8c851706317a76aced50ddd2e0e5698e4c9d5709744894e63937e141c2148df715ba353441e80d71cc52b6e6168be71842221c4b58beb15b62f447558bc31e162d82755cc2d17ce25ac6108f0515b62f446ca8b5b06ba2fac79789cb137e2cfc40f8bbf15060cfc5278b5f191a26d45fa8ed11d56359c56e8c6d19ee06ac1fe8f2495b72b6c5e18d6716c12b6e4e58f05185a2f9c610881f177e2a0c19f896b17d6293c5af8c8d136a36dc5fa8eff1ace3b4463681ab13e22bca49dcc2d12d63c145f38beb18421d5c49d8adb138230b44b58f0517ce2fac77f8c21103e2efc541833f15fe2e0c5e18c2913de13fc65d81ab0c2e233c6918f2b17f235b45384b83939630b45f38c210c9a293c5af89b51b6e2fd468d8b7d12b63a9249dcbd11b2a317c6068b5695b7272c6168d6712d63c145f38beb1dfe2efc541833f17ae308440f8a4f16be26d456d8b6103562f0c6918db717ea24ec7688bd100ee15e43c08d951a9a2f4c5fd8b8316b5359e4c28c2d12d63c145f38beb1dfe30843ab888712b2359c6e980d1154a26a477d493b9382272c616896b1e0a2f9c5f58eff1842207c3268bbf15060cfc5278b5f136a36dc5fa8d1b1da22df459c890512b63ca452b8bfb127610544894f338ae237fa56dc9cb1e0a30b45f38c21149e2d7c64689b509fe31b46148bc31b6e2fd468d8adb16f92ebe6888baf1975339e4de8a4f136a2ce403b85790f02339c5fd8d23181206ac21484ff18de30a415b8be295e7348c4de8bd716723ca45fd84b315e610a45e94f259a4630845008b390af21e045fd8bcf167615c45ad89831e493cc65268ce099cf270450089fb10663c5c1fe8bca9adb270459c8f291e0a30b45f38c21103e2efc541833f12d632fc5fd80bd0fea035c6b689131b5e2b7459e8df719ce0d743c68a389e5b293c41e84b31e5a3532797c8b50fee2ffa793c6f117f532465898c910ae2363c6f64c97961637e24d0cf0512d630b45f38beb1842365462f8b570fee272c40f8bbf15060cfc75f8a4f1342244c03b87810ada325c6d88bc31a9a30a456e8c4f09fe185c0d58b6b1a463c9c5fd4f2d94822fea795cb3b082a37dc5708bfa9e532b844198f291d9d2f965f28de89e5333dc1fe4af3937a293c4da84b301ae2f4c5798d4c9e4f3c146168bbf15060cfc5eb8be71842207c4b58beb140227ec5208bd11b2a317c5ad8b57162633cc59c87ad13420dfc5e94a0396da37a26b3cf05185a2f9c61088871ace37426cac5a9130e22d47924ecf940227ec5708b0f19e53c164928f049e0f3c1c5f54f25959634fa668cacb19a12f8e5e18ef49e0f09c40fa8eae9e0b3c145d48c2d17ce3084443896b17d63c1c5e68f0317a23c2c5b08f03191a30b44b58be717d630844438bcd17a23c2c63681ab1a461aec15589cb177e2a0c19f8bd703aa293c5af89b513fe27ec5e18db717ea2f8c1128b7914722d6c7928ce516722fec19a81bb17a63be46a64f25985a2efc541833f17ce30844b58c5f145a33945f88bfa9e0f3c144de89cb175230b45df8a83067e2f9c610896b141627fc4fd8f071852))) (q (q (ReplayFast.packedGroup 6 0xaac35d8eab1d3a3c5c5b48d131a9a2ce411283e516f228e45178a311b8a185c4678df71b0e32cc5768a9515ce2c746698b25964a2adc53f4ee99276293c5af89b51c2236dc5fa8ee9197e348c0d584ff12763b8448d8919174627440ea8a1d149e3ce400686171862320c5b584251bc626f44e880b9143a27dc49d89d715ba37dc41985071be2342c5348089056e1c3c71c8c8d17c20e344098d6d147d378e6a68de317ce2ec41558f030d7633ac6898b3907ca3b4279cca1d174627dc79c893b1dc21d5c08b81d5149e275c79d8a1d174627dc4eb8add15fa313c6348b491d1a28e45e88a25144e3a144c28ce317c13cee6a68f3b143a2e8c4fb89f91276275c5db8afb192632ec6348b9b16ca3a3424385d117a23a9c6574f3b9e6e2f8279ccbe717623c0c6e28cbb08b23ce26f1cc8312763b845d189bd022e28744fb89d71bc632342148a690ba23cdc5f04f3995de319451c4f37958225544bb4f358d763a72671c09519c53bee68a8df09adb1f1472981c89bc7274449d8ef916720d943648bd11d9f3b3c6f84d6795861a046e74ba392762e8c6b38ee30fda2df26b3c9cb1acd3b0653581e11831359e49d8ee316fa2e8c7438bbb183a293c5af89b51ace24ec7718ec116f9359e7078ebb17862fd44ad89851ace178431e8d75134212ac4b980d09c2b384c70a49a188d60c346214d6792b63a92760c64d120a256c65c4e95896637c2529c5790fee335248fc9d1123d2e8e5d1893b1dc6051c5be4c6793fa282c4fd8a0717da366466f8c67052a341a77bc4491a952e8e4e58ba293730d9c2248c4c974724ec7718b7d174626e449d8ee316fa3a1c5dd8c1d143a293c5af89b51dee3aec5e18bf51e06294c31e895b130a35d4255897301a126e65d8890517ce3084326895b19712e8e4e58ba297071e740e44ba3974624ec771814716f92e8e49d8ee316fa293c5af89b5174624ec7718b7d16923a1c5dd8c1d149e2d7c4da8ef71c1e3aec5e18bf514a622940258da3170626e25d1cbb117ce3b946108bc30c9a2fd44ad8ea49a3317d45ad4f018d7627044928b49143a27fc4fd8f171d3a089420b86ef18d628642fa8b529707241435d89c1136a2f0c6db8a1d12761eec64689ef13a228745278f1707fa2e0c6a68add1407280c6274ef78c9a24ec7718b7d12b6241465c4a5393a224ec7718b7d137224ec3918a5293731aec4e08925143a27fc4fd89ef1e2e2da411286ef1a26279450c8a3908b21e8452a8dc5001a364c6cb89b900e9294e71c840114a52e0e49d8a0113f62e0c6f88bcb167207e4768ced1195d2e0e48d891910262a443648d531dae0722785caa1153e34ea479cad31aa93ad66108eb516b53a664c38d429e5717446464e6f93a639ba751caa91af139be7088ecc9d4f0d94646491f923e3b32768c74918312ff623481950e5e2ff250ec93b1dce28745a48ed112d614a44ac898512763b8c4e58e87177630747538b7d1cde3a8c1538dad01a225cc2554ed1943a24ec77389d7136a3b444de896b1e562cc433a8c8d1d3224ec7738a1d1da225ac7958675191a27443c58e3916622f344de89b513fa282c4ff89fb140e27c40448d0b0c3e00445b78c011b1a343c0708bdb19be17446834e9997623a644798ee51e162aec15b85af17c227d45ed4f2b9d0e2eec60e8959130a2d247958ea3054e36b4068897309553cae4ac898516921d5c068897309553c2e5f38c2117d62f444438f0a9da324ec7738a1d12b226145a48ee31d0e2eec5be8905028e3b442348c2117ce25ac5d88c1d179a31ac7958abf0c7a35c478d4a1d92d624ec77189cb1dce3a1c5dd8c1d130a256450e86cd0a523a9c5be8e6f1d460a9c6d680d112e612aa50ec93b1dce26147438bbb183a274452789b5143a2e0c3c58675031a232c71c8ef715ba3c045d88e991a322f9a77bc8f31dee3c042348e0f17462bc45708bc318ca37c46db8b531a9a2b4c0ca8d55157a108c78d4b8392b226147438bbb183a293c4da8b831276293c4da8e95022e24ec4eb8bb71d562ec474c8ec11dca2acc55d8cbf1ace2f8469189a09d2b3bdc74a4b839c1e2e8c5e18db7170630845f38bb105561aec23489c112b226144e8893b13fe27ec56e8cb51bca2dcc6358d8f03762afc06d8b791be2374c6f183ab16a52e0e6a68abd1e3604341538af31b5a03444b984aa943b24ec7738959130a3b8c4e58ac71d0e2eec5278b5f136a2df44828f2b0c9a178431e88a51c1e2e8c6b88bc317ea246c5798dd31bfa2a845c34ea393a224ec7438bbb1c1e292465f8d23035613fc4da8a4f17462f0c6db89d7176e3c6c5598abb157a2e645f08d4d041e3b563878b809cdf14a43668959130a3a1c5dd8c1d1276221c40f87571ba637440688aa5135239bc76a8bc31d46287276ac98512b21b344438dd3154a39bc294875701a237444d48aa1103e2b1c5278b5f136a38445fa8995123624f470180731a753a9e29486cd130a272c7438bbb149e2d7c4da89051da2383c5d18bc31d4e2fd2768c959158e1934443875714ae374c6e880d111fa2a845598939135234ec6ec8dfb0fd123ce49d8a4f136a3a5278dc46912b2374c56f819517f93a565d88e991dca2af45f14ef7910e045c0ea89c112b23a1c5dd8c1d17ee272c49d8ebf149e1aec15589f11dee2f0c7708db11d2a353427f8abd0356) (ReplayFast.packedGroup 6 0x303e40984b3186524ee59d84151bfe2fea50eca0113f6032c0dd8bca9dd325ac4e58ee897472db46e24d73907a35ca774cee90a522e8c4de8ee9166228744fb8e871776307449d8a4f16be26d44ff89fb181e2e8c4de8ee9166228744fb893b1b422f0c7728bb11e061e2c77e8be5001a320c0448d0a9b43045c0ea8ba3137a3ba45988a1d13ee24ec5278b5f13ae26d44fe89fb1b6e2fd47708675191a36846a68bdb001a320c5f68a690ba22f8476f8b3919be2d044aa8b4e97b724ec6468ee103aa2e8c50e89f713ae2f6c59c8edf17c22bec62c8cba97b728745d189f7127632347708117137a275c4da8bdb0ba23cdc5f04c0f88d2308475d8be717862ec46db8bf51e06303c5bd8d4d0f163bec77e8cbb001a30c435d8d8f084a3b12766c9d112423b32607c93b0cea32326d0c9bd143a27dc56e8afd056e2dec5348f031d1a23440c38df716da36846074b7b93ee313c15b8b7a9dd328745d189f71d0e2eec60e893b149e2d7c4eb89b51dd211a47078ebb178636dc5fa89bd1d123c047448ba31d0e2eec60e8ee91d762f0c4da8a4f16be2fd46db8e0f12763acc7448ba31d0e2eec60e8ee91d762f0c4da8a4f16be2fd42148add174626f449d8c8d14a6185c2838df69d673534759891b123220f47694eb388523232780cf011a9a3acc4c289a3001a185c6418b6b14d217445f089551d9e3b7c1c58d7d1b1626840418cd514e2269c7784eb3949e26d47438bbb183a3aec5e18db71e02353448d89191c1e24ec646883d1da53b3e59c8ecf18cd362e1c587f9134235d406849a3974626f450e89f71d0e2eec60e89d7134631ac03b8be518b22f844aa80951dbe362c5a74c5993ee27e457d85d11d57324c6348b649b1736a42984d418b522b2c45a8d549b5736ac2984f01967e2e8c4de8a1d13ee24ec4da8add15fa26147808e8717762b745d189bd13a2307475d8469143a27dc49d89d714a6223c00686171906363c6fb8a6916761c3c5f089551ada20cc5a98df1061a2b4c6a084aa9e03323415b8bdb14d216bc46881871bee2db46d08c4f181f31a45138c0e9a8336b46a04ecf93a22ce406b8ece9347287457f8e8d19753b4e4478d730e320cec6d289a11afa1b547694d739866330c245870b0391294e50e8afd08d22e8c4fb8e87177630746278c6916923a346118c6b0ada294c42d85790b0e35cc6ba8c8713462512744cba31d0e2eec60e8ee91d762f0c4de892513a226d45278b5f17ea36dc6108be708d228744fb893b13ae2ec47818e8905562e8a744ce89143a2f9c5d88f03174626f44fb8add189e185c35d8df69d1335347448efb197600346418a690ba22f8435d8f011d3a2ce420b83351dbe31ac6f887f9012a35cc52d4e899d0e2eec50e8c1d1d762f0c7818e0f127627445248cbf1a4606ac27f89b5149e2d7c5fa891b12322e8c4de892508d227dc4ff89fb191a3a2465d800d0c2e233c6188c831b1e36446cb8d8b17b210945348ad70d762de474e86ef1a2637dc51c8eab13ca28c45198af1145e33641e186649e33319c78c8c589df7287478189d11276275c57d8aff17c231ac4aa8095169e35bc3fc8edf167209bc77d4e89949e26d45e18db71a9a28744eb8bb715f62bfc57a8e8918d62e646b783650ff23aca755cd131bee06c45708d169e672fec6914ee997ee2e8c4de8ee90eae207c08b8a1d13ee24ec75f8a4f16be26d47998ee11b622fd44c28eab12762e8c4de89d10eae207c12281d50b6e0cfc527850708521f546468ccf0c2e37dc54a8ae115ba398c6f88d4d082a204c61a8aa519a53aae755800d0c2e233c6418d8f17f2342c53480891dfa35b451c8e3913a2207c49d8a4f0e1e17446a68c8d107a3bac5248cbf191d38e65e489551c722fdc4e88ba31d0e2eec60e893b15ce3a5465e8963167a1db460c80431e1138e66a68ac112ed3aae4c28bf7137a28744fb8eab143a27dc4fc893b15f632ec6498c6916ca28e42e88a25144e333c6464eab979225545f28b491d553cce5d189bd13a23ba440f81d5143a27dc49d8a4f16be275c4da8bc31b6e2fd47998e39001a185c6418d911a1629a40448efd04ba378c5f08e951a9a2b5c76f8b3901ae3ca46334d6d93fe27ec1ae8a190ddd3aae068897309552f9650e8cbb1b8a2bb4577845914720d7450c8be49d0b2b044aa838d1b9d333e49d89d1143a293c667898517ee27dc56e8c4f1d0a2d247554ccf9a9a20f47758a49197e348c0d584ff18512b6e57a8ada9d2b26f44e8893b15ba0adc6fb8c8d167620cc74a8cce9bc724ec6f18a4e9c7326d45e18db7137a27440ea8a1d13ee24ec52789d7140227ec71c8be11ada3a346cf8d4d1df23b7c6468b3901ae319c6f8879310662f2a6b6c9d1143a24ec5278c4f1b8a353422c8edf1472035c50c8c911be1367e50e89ff13f62b7457e8c69147228945138d9f0ddd38e650e89f713f224ec5278afb1976324c6348b651bc71c3c2e88de29e6726d45e18db7174626f44e8881f143a27dc49d8a4f0a0e17b42148efd191a097477c8d4d15ba2bf46fb8cf70c2e0ff46278c69169228e466a8f331d29378e6a68ef919193ace6578ab705d23acc6694ef9907a3be279cc955012a373a573c2b70e1e3234755ce8b17913ba65d1893b1dd22f0c7728bb1143a3c0c75f893b1dc236c44de892503aa27dc52789ff13f6)) (q (ReplayFast.packedGroup 6 0x33a2704c9b11396382258ccb1914f214143e98c6d1c962bec72f8ad9001a3bde65d8c691ded2b664ef8c151e0a2b62798c9c10d762b747988de69c4316dc19f8bd71c4227445244e5b9cb623a45c64e21923a38847068bc3185213fc5ee8ca91c62346a76fcbc313552fb64e789cd1cb6238a4d5c9ab16bd3c3649d89d11491322e41e8d029c2f2c2450c8d9a95b3277c60a8d9115b2385a782cafb1e093c3e6108be6925b2e846dc4c3f93e23382638c6bb18e13c167828e169643370c782c295121d31c65348c711e0a2342760c4291d8138564e08b0713ba278457088331b4233dc47a8c691a5d293674e85d718d5394e4ef8c709d832bec2e88c7099c3278c4ef820715ea2b6c4678d87196629ee53d8c0b01322c7265bc9c115c220cc6fb4e7f8eea121c55e8e7f1b912e2e08b8dce922324445c58b851c3a2edc6d98b5e93cf26fc1558a68943b26fc5c18c8315fa00346494a9b96a6006463548f7923224325c1c42914d13a5e50b85611759301e6a78ca9183639067208e1d1c863532720ce4114c52e2e48881ab09fe30a45e18bc718362e2a4f4c9dd13c22bf44fc8add1382368463488f51a5e33dc01d8d6a91eb27041ae8a19175f27ac6f44da1938227744f089f9001a185c6cd803b1bed34860d584ff1a42346c7218c1b14ea2f1c6318da0921b2e145db8db29e4b2d7c720ce411b692df660a8add13821aec6f24b8b97162d3275fc14d18452efe71e8c2117ce25ac71f8ea118393b8e676829919dd2f6e71f8be71842045c2668dce9cb7396c5c64cb19cb632c249dcb8b1c3538ce710891d1c65280e56e89c10d763c0c5014e879dd23a1c5dd893b163e2f6c5e1896b183a3aec32689d1124a2704771893b17b62f0c4b58c2d185213fc0d58d23177e2a0c19f8bd717ce3a1c5dd8c1d1d76193458f8ee91d7e27045be8bc3185a3ba43ba892b019e2d847928ba896fb36c468d8b7d0fa614144828ba916c23b7435d8f25121a256c0a38baf19422f4c47e88f50f7607244f48e97180d3b8e5fb8ee31dca3b3448f8b7d0fa614144828bb11dce1aec781895b028e32844f78b691e2e08945c18ee9120a2f0c7438bbb12d6307475d864d12b6051c65085051dce3b943e98bb10172045c742888f1d262f240e48afb11ee2a6c0188cc2970732343dd89e91a2635b419a8a391be21e8474b8b831df93c965e1896b17ce3b7435d89c1185213fc0d58d23177e2a0c19f8bd71d0e2eec60e8ebb03aa3c9458f87bb13d22ce419a841717f62f445488ac519f93c965e98675175f2f0c4b58c2909fe06ac6918bbf15060cfc5fb8e871776307475d80b9022e2c7c5968e8517922bec4f98cbb001a185c60a8d911bee2b645708dc117f62d04761c6c91d8524ee7748ebf149e2d7c4da893b1dc62df45d7893b1dc62df475f8a4f16be26d4792893b1dc62df477483d91dce24744828a4f136a27fc4fd89d11dc2270435d8f03178636dc6a68afd15ba33dc6fb822507fa218c09d8617143a32ec6f8894d13ce27cc3778b310f761c8c6468cb71dfa2e444098ce100962ce41618da51d813c966d88bf51a9a2f0c7438bbb12d6307475d80b90c9a051c4ad890513a23b3448f89c10d762b746f38c17143a37c47928c8d1026223c6508e53147e23dc0e44baf975e241477486bf17622f9c610864d12b6051c5c84baf9b622fd46a68bc31dca2ec416484411dce27444e08add17ee26144ad89ef175e37dc1ae8833147237c44828ee905921104773898513de256c5e18e87177625ac60e8ebb017219346508b17149a223c6074a4d991a2bf463488cf149a361c0068d9717ee2f0c7438bbb12d6307475d8757022e116470a8bc90066373c6ef83db1e162c845a18c3e979b003c7294e1595fa3afc52788931c292ebe30b862715fa2f0c7438bbb12d6307475d8757189e2d242558b41111e00cc6468bc91126370254dcbc31d0e2eec4b58c1d1d761d5c326814712b6261448289fd13fe223c6508a9b07b612ac58b81c916862d243ce8efd13de1c8c5d74f258d76270456e8de50f761bcc7928bcd18cd24ee7748c2d12d62f9c5f58c210eae24ec496893b1d7e293c5af89b5130a051c787893b185a051c4ad890517ce30843268b909e1f36c45fa8d4d185a25ac5e1895b17ce2fac4e086bb15ba37dc30b8f0f1692257c5b089ef189d24b65d482c9130a256c77f80d112e612aa792cb3f0de62b745b9493b985a2efc541833f12d62f9c5f58ee91d7e230c4da8b7d1a36353c6db8db1178624c461484ff15ba06ac691893b185a25ac4da8b7d1a3636dc5e18c2909fe06ac69189c115ba2efc541833f17ce308459f86bb1bce33dc60b8225143a2fec7928c2d136a2df468d8db7178630a427f81ab1a462efc541833f1d7e36c456e89c11dd21aec6f38c17143a2fec49689311236246459887bb0e4630b45df8a83067e2f5c4da8b7d1a3636dc5e18c2909fe06ac5e988131a4630ac5f38c210d4a02e475f88c31366394c52e87c5191628fc241880d1e193c966b68b5b19ca2f447838cb492772ea41318b6115fa261477f89ef12762cec1ae88331d6a2fea49dc96b185a2f9c5f58eff0a52348c4e08c21103e2efc541833f1bee379c30b8c17197631a47468a3917a224ec7928ccc97b73ba45278b5f136a36dc5fa8d1b09522df25f2cac317a136866d88ee11785) (ReplayFast.packedGroup 6 0x2932477ca91022635bc54988ef0ff205946864d8995c220cc70a82511bce2bbc6c48c1717793bee7108a7909fe16dc19f8efb18522f0c7048e5f1dee386c53c84ff185227844ef8cc114ea2f144938e3b1c6e045c70e896312ce348c3528c3b1c462d54482864d12ae24cc71f8c4517c22c045eb8985028e328465c8f31078a348c5eb8bcd16a22fec5e984a70f762762798cb4b0f3a30ac3918f311aee2f4a77bce5f14f213fc6148bc31c1224144938e3b1c6e193470e8e351dee05044f78a7909fe30a45e18e351c12249c71d8e37022e386c58c8be115f62b640068c609df7272c77d4c4592ae2aec4bb4c3b987605044f7800d1b2e07c43328b170a462d0c61580e51889397e53c84ff18522f0c7048905124e38ec71b864d1c362d5470e89dd13c20cfc58389c11cbe2b746b08add160e264c4938e3b1c7a30744c8898d13ba278457e89ef1b4223d46348eac9ac3388c4ab89331c7e1aec67b8deb084a35845e08baf12ae249c71d8e37022e2aec0198dce975f2f844f688f5175e320469787d5145d397e53c84ff18522f0c7048905124e38ec71b864d1c3a38d477b8a7909fe30a45e18e351c3638244938e3b1c6e045c3268cc114ea2f146918cbf176e397c4f789c1160e241408b89dd13be27845eb8e9317a62c645f08f0505ea34c46b08bc11d89397e5a58e5f13de29e427f895318b233845cc4e5f97c2256c72f4ef79c46255c282814719712c664a98a8c9cbf24144f98ad915f6397c58c800d19723bdc3f68e4a98bb2afc56f8dd30032310a690c0b90d4a28fc34c8bb898b32ad462c49ad9232246c31f4efb9df6388470e8b5f135a238c53a89b113a2292465f8d231836348465688f71c0a18fc4828c5d0c9a390c5c689d117352e3664e8b8d170a2eda721cc5d110e193471089ad11c626c47058bc30db2230c4e88a49197e348c6908e05120a29d460d8e1d16be301c7218c9d157a33c44864b8d92ae2d7c6d98e191719317671089ad11c626c44e88a49197e348c6908e05120a3bec53a8c1b195a38745af88f70c7e297c71e896b170a30745db8db3035a317467f89d1173533fe64e89571c3233fc2f0863d114a35ec6b880831932240c4f68c371caa339c611490393822b7435d8df70c86111c02a8b0713ba278447a8baf189a1f545178c809933255c5638f0f1c7e2efc64c4c5d9c4226b447189b11c162f0c36c88c313a2292465f8d231a42381477d8a75183632b470e8b5f11ee18fc5c28bb71b6606b44b58905180e390c2548165193a2b1c55e895718ba240c1f685e10c7a012c6218dfd1b46261c7518d0c9c17388453c84ff1851390e77d8e211c3a2d7c53a89d1149232fc6918c1b195a23dc721863f1c1627044e889051c3a2d7c5c28bb71b6612a40d68a970c7a35bc46e89d1138238c246ece5512a62a3254bccff12a638c472a4c598e7e3732481c4a9171b06b467f48db95c22c3c6934ef793a23bda77dcefb1a4632fc4e88a489df7272c7108efb135a238c4d888db1c4229d460d8d1f17861b644618c0713a2388453a8c1b1c3a2d7c5cd8c9d171a240c6d98b85176d2e364ab8e1d16be241c52f89df1e1e25ac5c28bb71b6638645c68e55160227b462c8ac7120e2a5c46e85e10c7a3cdc6fe8d71154635e456f8e5c98b324cc62c8e3f1a062df45904903910e19344ab8ac7120e240c7638cf192ae0f646784b8d92ae2b1c4838a9711ba2aec5c68b9119fe12b449c894b1b912e6e4f789e89df73bec6918cbf13a2292277dc9cb1c4226b447189b111b6388453a8efb193a388453a8c1b13a22c7c70e8b5f138238c472a8b9b121938c657d89f31cbe38c456c8d2d001a31a246dcd211c093bee5638a8f120e2a5c46e89571e6e3bec46d4ec588b232026adc9ef19bd39161d58e449c43272c7104e5b962236ea79bc907152e237479b48db958e241c54b88dd151e236c79bc5e10c7a22946fe8f371af124ce3f684411971236e547850511b5331e0518cc69c43388465f8d23135e2e3c47189331cb534d672d88e29d17261433a8e8a9bb726144aa838d1d1631446e7499d951e2e94549867e99172cc42148c8b1de5354e4c2852901a12e364a9890711ba178431e88a51bfa35bc5c68d53154626725c6cd6f120e2a5c1338b8d1af1236e48388db19fe32e407288cb1bb6356c69a4efb89522b1c4ab8b9119fe12b449c894b18e52a365608976971b2a7c4bb494b821a0a9c6fe894a9527241c0078a931aa534c63138b8d1a6124ce7928c1b1a4232a2481c907152e237413389030c7a38046bc4d3196ee34c25cdc95315822a3c48384a917362b0431e8d6f13392e6e67f8b9b12662a342988d0c9e6f099c6a94c59920a08345c84b4f95ba27dc6828cdf95fa31a2682c9c1001a185c6418df70a0e29a2678ccff127237225deccf9177a33c25cdc9531205287615b89f1173628726bbc9ed1c6e1d5c71e896b183a29e450689df14122c7c44784ab169235dc06d8e29053a32126bbcb491322263448e891718da225c65d840f001a35dc60a8d991a0a243c5a38c3c948f1f145234baf960e2b744e08bae990b2b746424f3191261bcc7984a7b8d7e19746ab4d639ac6315453d4e3193ba27845848b8d9432351a516cb0713ba278450c88f51b362bc46f64e778d9239da674c4a7160e2b8465b8d151bd623d43218d65145a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce45e8898b131e389a725cc2d1cde00cc71a49679dd2293c4da80cf1355312e7748a4f136a1dd44d54edf949e26d4774812d019e2d8476f4e6f97ee293c5af89d7136a2f845e48e6f189533062b08dba9cf72c5473d4cd19306334271ec2071b8d2a4e5498cd69d7f377c4be8c769dab14bc70dc29b190d37d60788df49c6f223c4c94e3b96023702493c52f16ad38d64aa8dce9cb326045668e589327163469ac5db12892e3e57f85d7197523a653c84ff1c3a2acc55e8b991a9a2edc68e493b961a18cc73d862519ad39ae4f78e6a996332946584bc596be2f1c5db8db494bf2fcc5f3850c988327cc57d89f913963a1c2e889bd14d2061c5b68c6919762d946494be993e62bec6fb861718d12eee5f78bbb1c422fa46204c639186387e36c8bc31c3e2fdc6314bef97de32fc6918a5f12da2f1449d4dbf91ca237c4748dbe984b2f9c4da8c251c4126be4d78b8f1a692a4e6dd848e9df723ac48d8c7998f226aa5e3cc2f170a30a46368bc3178e2f7268fcd1f12da306a710c5b7067e388477d8a931c3a264c7118e3514f213fc61489271c7638dc08b8e1b13be3b5475f8be09c6b29e427f8c29178638d470d8a7909fe30a45eb8b07137a38744c98e231c7a2f844fa89271c7638dc12286a5110e330453a8bc51a4632fc4b3896112ca258c4ee89e11c962f4c76d8b4b14e62fec5708833196e37a446889eb0faa342c58b80890cea291c6154e4b957a277c21485d118e2392c0968eee9c7b249c71d8e37022e2544546499393ee2c1c4c989271c7638f460e8991131a27744f08ec115ba368447a8cdf1d593b064fb8bd714ea29e427f8c291786249c71d8e37048a33045e28d231c3625844b289df1c6a3b0453c84ff18522f0c71a8ac1124e38ec71b811712aa25da760cbe11d822bec5e98e1514e62fea549ce21152629d460d8d23197e27445244eb7930e3ada75fcabb12a225da54dc469153631ac50d8ebe95272a4c6818e211c163bec7868cbf1a46274452f8a7513be27a464e8ed51b12254455d8dab022e25da6d5ce3d12d6307455d8c8895273bec70582b715ba38844ee89e113e226f45838b8311a237dc01d8d4693d327dc4f44ebd98d62b3c5a98a9b07563a62729cad31d313b064de8ec09c17272c7058bc30db2230c7298c0713a23af25e7cb3901ae2f3a729ce531df62a4c7108a7513a22c1c5248cbf1a46306c6d58e1d16be23dc65689d1149226f40ea89f513be2bec7608d031db618fc5438ab7187e2e9a543ce15187e2a1c5d382e91ced36ae64e8abd1c3a2d7c47b8cad110e07544fa8b85176e36cc3ba8dab1a063b6c31f81651cee34345438a9518e6278c4ee8a0d13be2824593819d174e2bdc6b182f506de34a44878b0f187931ce4ac8c729b5738745af8b85176e36cc6d5895918e536ae4f189df164e06745d38af71ac60bd45904e539df62a4c7108a7513a2292465f8d231836394c70e8b5f170a2edc6d989d1149226f44fa89df15f63b046818e15187e2a1c5d38a910d92204c33a888f156e31d46d58c329ca732744ac8e1d16be27445248cad11ee2e145db8db31ca6340c3ba8abd137a27d47798775157a297c787896b05562efc71f8c8b1ba53bce7798ce91892297c71e896b183a1fe46b88f1a9893312476b8a8f0c7d3bce3ba8abd14be3c3c4b58bbf1c7e374c1bf883d1de533a659f89d113ba278459c86c919d22a1a729ca5f1e1e11a44ef85d1085231c45df895914be277c6388e3f1ca638745af8b85176e36cc3ba8abd158e32b44b58dd31d0204342118ef3155237f43bc84ad170d3a0674089351cfd394e71e896b183a26f47298077160631aa638c9bd13ea31c273fc9bd1cfe2e9c57b8e5293a7162c4f889bf13f205044e981f10faa2f045d54a9393962a4a644c67517fa376a4e9c58b028227dc4fc89d31a16187c46881871782351c5b68511191228ac5128d4a952736245498d031c162f0c36c88c31df6388453a89d1149232fc6918c1b180e2b047548e1d16be23dc6568bdb022e3b6c31f8c3f174e1cfc2668de097b738745af88f708d23c3c5c28bb71b6630fc5d38955090e26f465689f714be25ac71e8c1d1582249470e8bdb12ee35bc7248e3f149a2a1c65b88d110c624426b7cd6f0ff2274453a88ef150e32bc70a836515fe31aa754cc9d12a23aa408b89769d5338745af8a5f13e2254456088f7195a26f44e88e3d14ea27744f0846912d62e1460e8bdb176e36cc3ba8ea9167e00cc6e787b914da23bc37c8a8718ba33a43198c6a9b13388453a8e5513a23af460d491195ae29a25edcac114be2cc41558bdb1d0a376c4d087b895272a4c6918cbf13a22922549ce0b17861b644618a5f1df6388453a89d11836301c5248e5515263bec7108a75183626f470e8b5f11ee32b44e889f71222045c6c48ce1150e2f3431f8ba712aa3162488cefb13ee388453a8c1b158226f470e8b5f11ee32b448889d11c7a11a4787896b170a30745db8db3085236246708a87174e293471f8e49133a23bc4d6895518b12a4e64e89f11caa25445608a93022e25da549c42912a22b044de8e1d16be23dc6568a7513ba27845c28bb71b661dd47548b3f0066373c4778a87066a33a2754ca5f1c7a3c3c4b58c1d12a238fc7548976949b121c5488ac10d76293467e87f90cfe35bc54989ad12aa3162526cb3904de) (q (ReplayFast.packedGroup 6 0x2f647968a4117f60dfc4098bcd181e29ac6488b41087236bc0218c7b19ae1e346b24a6598a225ac7378c2d17ce29946288e6f175231946b3829d190929965e88e6f1752275c5f08c2d185213fc0d58d23197e2a0c19f8bd718ca0adc5e98f0f01722f246b38c85167206ec1618bfb1b5e204c5e68c9108720c7c5324d6596163592607c37f181d3a367748a4f136a3a32628cd6718ca0adc628896b185a2f9c5018c0917ca2ea466381a917a20a746424cc79e1e0bdc5f38cc719092f96616896b17ce2fac78787570066255429489851dfe12aa501c4cd185a3c3c501875701723ba45f2837f18661cdc7454be5985a2f9c4b58ba9190a0a745f24c33998630cc385848b1921331e65f8a83067e2ce414e81bb05862f445fd8daf15862b3c6634a03985a2f0c61484ff0356348c78780b9022e2a0c19f8d9116c2313c30b8cb714062fec5d48467181d32465238c910391314663282b7191a359c63b8c21056e31446464c7797ce25ac60e8c7708d2133450389bf0cea26146448ee7189e003430b8d8f15ba32dc5018d6d1bee37c45f78b531676303c1868ad31aaa0b1a644cabb1911297e4e88a5e97df2f545f74c6398c6301a732ca171cc937c64e88df0947b27442db8a3d1ce623c2530c9d114c1383e7078bba9a9f318c6a74a5d98c6297270fce1f1b612f265fb8bc8944327445104d2d93a234b26b2c9d11ac9352e4e88d4a9833274460c4bf393a22fca60ecc1d177529264e88a48950727445414c7792aa133408b8ddf0eae25f463b4c91949e26d448c89aa948f293c4da891b135531463ab81170cea25541c6898507b625f46ef4d91957625446e74d6793a2359c6c88b4918ca0adc541833f17ae275c7388c5113a2293c4da8f251e1e1d5c4438b4915060cfc5eb8ee91d162f4c0d584ff18da30a455d8dcb178624bc4d54c5197c239bc61484ff03563c7c5e94e8d84c626aa78fc9851e3d359e5dd8d9118ca0adc4b58c2d183a39bc7738c8d157625442668dcf022e32226c8cc65056e36447088d6713a2319415b8b4915060cfc5eb89d71e1e2f9c3ab82f71d1a2f84737896b18523b7475784ff17522f440d58bd308ce216c2bc894512f2321a6b3cc2d1cde3234713cb491c4e26244c18d670eae3a2a6b3cbbb17de2554266896b183a2d24503846918460d9c2bd8bd518d6119c6b38c510955389e5dd895512d630745a48e271332291c5dd896b183a2d242898c4d0eae3a2a523ce8b0eae01c42348a6d1ace31aa713cbbb13a2307462187b91ace389c2bd851302853ce65618f389d1b2f9c4b58ad79d5e2f926c8cbf7179225ac6c88be71d5e2f926c8cc2d191a2fdc5dd8bc312d6307475d875717922d247454c65977631944fb8d911a7e39bc56b8bc312d6307475d81171d1a291a56bcbbb1a7e39bc6328a4f136a36dc6a68ac112ce2b5c4c5896b1d5d2b5e5f3896b1c962ec460e8117137136465dd89d1149e26d45398cbb001a364456b8c9112d6045c5b687b7001a363c30b8c671b0e25544bb89d1149e2b047198cb313a226d45278ac11a9a36dc5e18aa515060cfc6168be7185213fc0d58d231e4e105c35d8cea9e4f2ea44df8d6d16b6260c7268cb71e4d32ce5248cbf1a4606ac27f8be29b0f2fdc0ea8b6d0f6e233c5ec8d87196600344eb8a4f136a2f845e48e6f1b6e3534614896709fe2ea40d584171a4633b47588f19081228d451881b117ea2ba458e8b2497eb274465f8ee9082e33b4541833f149e2d7c4da8f19081206c45878bf51b5e2fec495872b152233f2758c9d1001a363c30b89ff13f62de46a54c6793a22fdc08b81d519062a0c19f8a4f16be275c4da8c671672291c5f08bc91cde36dc6168d4d17ce30a44b38bd109fe2ea456281ab066a348c5fd89bf1522342c63a858b17e932462348f0f1c1e25ac6168c1d1cde3aec0198bc31b6e353456089671c962ec43dc8da90f7a324420b833518d637c452d852f1d6132465dd8f0f12d6307475d8bc312ce2ec465d8b6d0f6e1aec6754d3f97ee319452789b512d630b47878be7022e3b747578ba9148e2f2477a4c6597ee275c52789b518ca2eec52789b512aa34fc6a68db7178625ac60e8ebb022e2d8455d897698cb2f845e48db71a9a312c5b04a8d977625ac60e8ebb022e3b9c7728abb1c9534fe4aa8d3f022e2a3269fcbbb1e1e25ac6168c1d1dce3aec5e18c4a9d6317d46214ef592ce3bd25f1ca4f1a9a26d47484a479776307452789b517ca2f9c7258a4715822f8a5f2cbe51315291e4e88c2d1c962b0c7148a49197e348c0d584ff185129ce5fb8bbb149e26d45578aff14e62eec4e88aff155e2bbc4eb8a4717762bd457f8aaf15de25ac60e8ebb022e392c5f38c2917a213fc0d58d23137e29fc7588c5f13a2260c2fa8acb1a7e2cec5778aed15060cfc50089fb1e2e0ff467c8ce517f53ac64e88bbb12d6307475d82f715060cfc7748b591d622fac5e88c2916ae14bc27f898910d206ac5ad8d23137e319450c8ba91922024c7338bfa948f2f0c5f08e1112ce25544c58be712d630b47258033176230745248117022629b46d4846900e21ef46358a470bea260c5658a5b19f612ac3608d551be22ce40c9874116762fc460c8327188d291e5dd8c1d18ca2d4a539cd4d1b6e2f0c5e4896b131630745f38ebb022e392a5a5c9850d81262e3048c21022e) (ReplayFast.packedGroup 6 0xcd45e88bfb1e26296a755c6bb124a0aac4df8b4b13da27fc4fd8afb1d5637fc78b8a1f16d2310474e82250c22001c00686171a262de43778d971bee0f9451c89e515e2345c5178a5514623c843324b5596ca272c74382ab137e2d2c4f68f0f01722f9c5aa8ee51786312c49286bb1dce3b746ff8b6918823a746f88d13191a2ce45e683e50cea204c5358c1919212d9652789b51e4a3c3c05c8b4b13963a1c5b289cb1d0e2f9c5f58b5515060cfc5eb8d23197e29245d48eff16e217b42148c2b17a6223c4c94b718a52348c4e58e871d922d2c4f68f0f0eae2a0c19f89fd13fe2a144a28b43132630ac0448b711ca12d960d584ff18522f0c5b28ba91dd217443878c8d17c6312c33a888f1dce37fc7618df09dd33ba452789b518522f0c4d5892f13963a1c5f38beb1e1e221c5a589d7176e3aac773895912be312c6e58b8115663bb26ffcec9169620cc5708cf717d20ff46ff8a389d57272c7438ec9160e2d2c4f68ae315f63aac0068b6d1906305463b8d091b861f5433d8d9a9d572d2c57d89cb1d0e2c1c4f68eab143d2d964e58e87160e2d2c4f68ef51d1a2c043878add18da2d3c6828a1f16ca324a4c9cf0f0eae264a542c9cb1d0e3b245a58a83067e2f5c4fe89fb1682223c5e985d115093bd652789b51de93b3655f8dca983310e460c4e3b912638ea764c9cb137a3a1a6b3ca83067e2f5c6148b6109fe359c7644b2f93fa27fc3d08b2e948f272c541833f17ae291c5e18ecd185213fc0d58e87137a317c71b8f2f17a62d2c4fa8c651e3e38dc62f8e87122a26f45a589f5148e2f0c4b58ecd185a2f9c5f58b491dfe257c5d48f3516c13c7e78f895916c22bec0448d0b11a2061c5ba8b6d1ada31a451c4c6595060cfc5238bc3185213fc0d58d231856176c5238bc31d0e26f462f8e371e5e2a0c19f8c2909fe06ac6918c2b17ae31945e94e379d0e291c5e18ecd08520aac2f68e3717513cbe5a589f51e5d317e7438b4b15060cfc5eb8a47178625ac7668c2d185213fc0d58c5f17a617445f38c3917a226f44fa8d23183a3aec2148b8311a22dd465b8d6d17f633945ad4a8594d22d9e5b38a8498bf291c5e18ecd185a25ac5f38c3917a22fac62f831f1672307475d82f71daa3c4262fca47178625ac60e8ebb05ee2ce4766831f190e30b461484ff0356348c65f8be717d62a0c19f80a3053636bc5ab8c5f1b2a3adc5d481f917f530e674389bd169627d44fe89ff187217b40448d0b0c3e23445b78b751a1e34446b68a33147130e67438c3915060cfc5238bc312d63b3461484ff0356348c6158bd717a6068459c8cbf183a3aec35280b9120223f471b8ba90c661c545fd8daf102607845dc8973147538de541833f148e2f0c4b58ecd185a30a427f81ab1a4630ac5eb8bd317ce2fac60e8ebb0eae3bfc71b4c3996962c0c4fa85d10f0a10a461c4c65948e2f0c4b58c1d1d761a9448088fd0dba13ec5dc4ecb9c5230a45248eca96972d2c6324e6f828e12aa632c9cb1d0d359e4b58c2d17ce2fac4af8f1e96972d2c4b58c2d17ce2fac6b382ab17523bfc2148c650bda3c3c3ab8b3115060cfc4eb8985095625545f08c2909fe06ac691899318552d2e5a58d67166239bc5468aa515862b045d88f0f022e1d5c4aa842918ca377c4c2897d07b52ec65d884cd085232325d8cee717622cc456b4bb1976225ac60e89f7149e26d42348e0f1d7631ac5e18db71a9a10a46468e27189e185c5b58a411be226143ea8507181e105464b8719008a2d4c4d08b9697630aac5d84a8d9ace2a347378b2d11f62f0c4aa8b8a91f739bc6b384cd11f6384472587b912aa25ac5988ddb055626845054a8d8852323247dcf0f022e38d25a5cd6716963a344eb88fb17c2254455d8a0b0556359a47dce8d11f60aac5d44b4b9ace2f0c5e48b4b12a22aec2148b8a9897293c4da8db7189635325c5cc8d12d630742668b8b1d75282e5d88f0f022e25da6b3cd6714162a3452789b51c2239bc4a88abb1dd226ac49780331b9e1ee453686f912d62bcc6e548fb9c22292465f8d23035613fc6144a8d9ace282c7378b29151a2f0a505cd67185a25644b58be717d6257c5a589d717c230a427f81ab15060cfc5eb8f1f17a627c45054b4b985a25ac5f38beb12be25647878757022e2aec0198a431696317c4c1897d0d812d2e4ac8f0f110e257c6e5875716ae26a45a548ff91fe23ec69d4c77830e26f45344d679ace275c63b8be11cde2d844fb8c6f030e320c5b68d5b1a7e29cc65d4d5b96da27dc6278d5b144226f456e8a271bc931be4de8a6898ef27c463b8a0b9ace27f450589fb140e26fc5c18c6f002230046c68a850836341a63bcc6518ee25ac4c289551e1e045c6ef8757181219d44be83da98ef30b46468ee718ee19d456b4c7793ee359c7078e2718ee29cc65d800d190626f45344c77984230b463b4ad792aa045c6ef8757130a25f41ed4c0992aa3c3c08b8dcf1582293c4da8f2517ce2a0c19f8bd7191a2f4c60481ab09fe31b46148ad7178636dc6a68be5198e2ea26b3c9f11acd3196541833f17ae275c4478bd3035613fc614803317c1359e6b38c65056e2a0c19f8bd713ae26d46288be1179239bc4b58db7185a3c3c5f38c29017213fc0d58d2317a632fc5328bd9185a3c3c05c8579063e0dfc6194bd997a22c147468b61189e185c46782eb16d6))) (q (ReplayFast.packedGroup 6 0x2e946d487bd14da01c42348d7f140e394c54d8c6b1d7a2afc5658ea11d322cec0c68975128e114466e89791289251e71081171842383c52f833f1a462fec5f38975128e2f5c6d487bd00822f4c6808251166e165466e8b410f2e2ecc50b8b15175a15740758c0292eb36a43de8974928f36a43de8b3912e9394e5a58117184230945f68dbf12d6383c52f833f17ae25b45ee84ff1852279c3dc8c43130e2f0c5798c1d1afe2ca46058b5f1b6a2f845fe8e5300e629744a38aa51a85394e7108a071a46045c610896b1c1e1ee4621898714da2bcc6f98c1d18462f9c52f833f1afe044c563895917fa2e1c7298aab15322fec7508bb311e222e4138893a93cf2c145818a6317c236d2503cb4b022e3084612896d18363c944d74dbf98f2045c53686f9157a25ac78d8c1c94bb30846128a5c98f32d2c08b8af31842383c52f833f17ae30946d48775106e34e44768c791b7d297648c8a5c9d43261c08b896b183a35fc75085a91a852fb608b8bed15e72d2c6108e0f14be0cfc5eb8c251df632925f6cb4b12da25445368df302262b1c49f8985170e2aec08b8c2112d6309470787b91652297c19f8bd717ba13fc6148bc317da26ac48c8af3128d2fb608b895114da37cc0898ac7127e26145c3896b1c1e2aec3dc8b291b7e2bcc4a34a5d935636fa741cbe71d052e9650d8c231839250e4c68d951842297a756c98d13223ab2714cbd11c52297a502ce21140a2ecc5308b5917cd24a62b08dbc928f251c4a189289d3b249474e4b3f8952343265acb3f196928b64e0835d14592c7e58f8a911749395e4ab84b51cad29465288a5c98a72944629492192422fb2599c9c916962cca5f3cbe70a1934860d08d2096e72cfc5b94a3793e228da49ec263127939464f88e5098e30aac63849fb93ee32ea76ac5cd1da927f61c68e349cd327b47344e4d93063932727caf91c9d394e1d58e52943f27cc50f4f0593e63c1256dc9ef15b527d64fa8dbe981732945f64e1f9c3e346a4e2c9c5138e302a52cc96b17e629642864c2d88d2383c60f4e21969638825b2c263025a3b2670f8d4c93eb353448c8e1f9396387a73ec9ed15ee39f259ac3ab16692d2e4b58b4a9d0f35d41ed4b4b9696272c74389f51d922d9461689fd13f6281c4f38bef0a523aec5a0888f191a10a42e88b6717053aee5b28c2d140e279c5f789cb1d0e30745a58ebb16ca30b450389e717de272c7438b4b0eae28041ae89d514722fa405c8b4b13963a1c4fa8edf15f631a461689671786247c5a589cb1d0e27d45238d051ae63caa5f4cbe90e1e2d3c4c28ee712b21b342554a0185ee1d5c05c8b65185a28046f88a0713ce2fbc5a589cb1d0e27d47648c1d148e293c7468afb13662bc456e8ef51786247c7708e1f1a9a363c50c8de71692144c52d8eca9b1f28e4634800d1b1e27fc6b987d5188232324ffc9cb1d0e3b246168a4713fe27ec3778d7308523232746cee712b21b344c284aa9d773aec5e18ef51d1a2b743878ee713660d745a78a3897d3272c5278ef51a9a2f0c7708e1e9bcf3c5c6f749b396962bec4e58e8713ea3b245838ae3136637a46f38be916da28e450f8c931446081c66d4a01940e2d944f38bef1d9230b460e8a0113f620cc5708dff19ee3b9c1fe8e8d0d9a2f2c67c8bc316722ac45878ebb1d960bdc55f8cfa93cf272c7438ec916ca30b460e8b4b140227ec35d82ab13ce2dbc2e88c8d111e2a0c4e58e8705562d2c4fa8ec91a162d9461689cb1d0e2d2c5b785d1191a223c4f382ab0d7627d47648c1d149e23440c38b75196e37dc5b68d6d1be22bb433a8a3918d23b9c6258b771785342e6858b65185a2dbc2e88c8d111e279c35d8c1d149e2b846f889b5044a3cbc5a589cb1d0e27d47648f031e2d3cbe7738c4b17863aec77080b91c3e35343648f2f01123bf24dacb65185a2b846f88a9513963a1c5a58b6f0ba2323444789e705563b2460e8a4f136a35b433a8813147226645978bc31b6e38446a68ec30e320b1c6ac8c431aa23912541cde519ee363c1fe8d6d130a19d451c8be91dce25646258bc31d762cbc3ab8df109562f2c06d86331d953cbe36e84fb19852cbe4e58a4f16ef3aec77080b91c3e3b0c6a64b6f93ce272c74382ab0d762d2c4fa8ec916ca30b460e8a690c3e2344008818719062dbc5ba8df716ee2db42758d6d15da37044c28a39168231a452a8ee7165e25646258efd17861e2c75d87570bb60f6a4f3c6bb1696272c74389f51d922b744f34b65969627b45b28f2f13963b2435d8add1d0e279e6fb870f11a2279a787c67509553cbe7978bc3185213fc0d58d2316ca272c74382ab130a2d2c4f68be717d63c3c3ab8a83067e2a144af8f2f17862d545b289cb1d0e0aac4df8b4b13da32dc6ff88d116c229a44ac85d11acd257e5fd895f1dba3aaa4afcb6112b2257c3608eb7058a2ffa797cb6513963a1c15589bf169627b452789b51e4a3c3c17b8be715060cfc50089fb1b6e312c6a686bb1e5e2d247838f0317a231b456281ab1a462a1452d8bfb15c233dc1fe8bcb19f22ce45588cfa9e5f293c4da8db71a9a312c4e58b651d0e0aac4df8b4b13da2f9c5f58f251e1e0bdc541833f17ae3aac63681ab1a462a147978cbf0d760aac4df8b3f01722a0c19f86751db632447618bfb196e34543218d1316720f9466184391b5d3cbe5e98f2f082e) (q (ReplayFast.packedGroup 6 0x282460d8c9d170a39545d389ef176e34746a68adb1c2600344498c151b323c8a4c5c98b13de27e44ee8a0d13be27845048afb187a00346778d2d143227046a3890e9317262c540490f8c4e19b44874cef93de11646494c3d95f628344ef8a09182a3664487c90f1e0a30f2627c9791289265e4e58db29e2f1fa46ec4c1d92d63072616c96b185937be4198de49c5301846dd492f9ba624bc6e54f1d9946238a73acdb516be302a71ec9ef1c792d8e1038b62942328445ca4c1f97e6307c73a8c0d16ad3b8e0d8878d1e3a3b8a530c96b1c5229824c6cbd7067e2d644c68b11142a112412f8def13de270478b498d931a265c5eb833f1d3629640d8836713de313c0658cef084a11646188dc4989f2f5c19f8c13189e24745a38a6112da29dc64d83e304de299c7158e2e931b2f5c19f896b132e25243ab898d14be3b744c185f519a217340c684ab1a6a253452287231d3927264e489c319e53a7635d89c11d39313e6278b6d0f6e3b8a4cbcbd7067e29844a48b3905861c540fc8c13193625ac52f8bd119ca304c5eb833f1672298464d8bf31cea252417b8e9b12d6265c5308c9b14be307c5e88ed516ad326e64d8a911cf12cde4b5894914be29646728bd09bf32c441ea8df89d7f25542668757022e3afa680c1f504e23a6a4a3c46708d6251274dca6112d63ab452f8a591d362faa5accb591d0525d62fb8b591d05355e6108c2515a92a2e03089f49a83261c6a04e1b8fee29745798e0f1c3601dc1a68da71df61b544928a8b1aae1c4c6654e1b8fee386a74cccf5161a3a0a479c3ab11e526965868aff13f227cc5ca4ea196222e5254dcacb1aa936a67618bfa9263033c41e8cd494e329c44988ccc945327dc65d4cf599ae28a467a4a1f95aa097c6f64a5d92da252419f8bd717ba13fc6148bc314b9316e6108c2512da252419f8bd717ba13fc6148bc31b6e29426dfcdbf157600cc6ee4c4d92d6307413881f5189939a65818e6896272bfc7354d358bea34d2566cacd1daa19d43de8dad18192b3633a8c0d00e2369c5368af30ae637f42848839058a30845f385791c4214bc4c2898f063e25b44a4833f17ae2f7427f8c291786309470788e71c02348c5668d3b16262c6c5638abf12b22fb462d8d8507da24246af4acd863e25545618ddc9637252419f8bd7178e2c6a589c9b91842252419f8be707c62fec5898771159a2ecc50a8df90c2e287a566cacd02d6327a5f6caab05363372545cc21184a33542b68a8a9df72bcc70780cf1df523c64a4833f17ae2bfc5818bc715013bee0378d5e940f30845034b4b96963bea68fcb4b1a3d2f165a58bc4978f2d2c5e34c639696318a56acb4b15a932ae5a58caa9c4323c47104e479c8e38825eecb4b17b934ae5a58d2a9b3b2d2c6ce4a0f9696283a692cb4b1a492ece5d98e2094cf2d2c5334d459696351260dcb4b183532765a58c9c96372edc58d4c79943237e24dcc96b13723072503c5f71d05316e4b58c1d17fa2afc2e68dcb18b61b02662c781198925064138dba9cb728642b08e5a980b38844f789f918422f9c4b58c1d08d22ac45658ad118d62ecc6a48a17172a39aa70dc0771c352e565728b949d7b3af43604d4992d630742bd85131899330650b8b0d1981271e61088b91d052e5630b8b951386271c6a44ebd9b4e01c24faca17162a36e26b4cb4b1ad12c6e6108c251b6a2d7c60548e5984200747414d379c0a238a700cc21184a248a6b4c9cf139a35a26c8cdbf1b2125266108e0f14bd2e8e4e086bb174637a269dcbe11b6a2d7c6054a519a9a302a473c9191e3529864b58c1c924f286c4b58e8317d6249c5e84b5996b225a453048e1969632c453c8bdd1df6238447388ed14a12d765a58985178e31b45408a8912aa0f6c0a38cb1178a26c64d88e0516b9248e5a5896d18363c944d74e839d0638824c7c98f133230b66268c1c99cf37445a583ed1312339c4438c2112da30b4612833f17ae2f7427f8c29178637ca673c9a909820fb45638ce715be2abc5508abd157e248c4928b4b0eae264469d89490ef2034269dc9851aa61b0469d88ff1682380469b88df11ca2c6c4fa804f1d7a37cc6928bc31792301473e8a7e92472d2c550898913222bcc4b68c2d067e26145eb8bdd09fe30a45e1892514ba248c69c8d370a12250406887791af127165a5862705ea351c62a89bb138a351278dc9ab18153af6710898f131230947238b5b17a20f54783829d14322c2c74f4df39356302a6dfcac7022e044c53686f912d630745798dbf1be63af44ac8bfd130a3c6c6e88aa107da2e1c4848a069d7b3af45a08a6d022e36fc4b58c1d00e225645fe8985058a1b0275ecb4b1c42045c6108be71d7a23c463c8a6d15e637cc4b58c1d1b7e26646268e0f14be0cfc5eb896d17ba13fc6148bed184a36a43de86f908d2044c5638e53153631ac55f8ea1121225644c28dcb170e269455585cd19b93a867108b4b022e11a4610896b183a30945f68e0f14be0cfc5eb896d17ba13fc6148dbf1332313463c8be71d7a23c47298c6b157e2a6c53686f9140e24bc4ac8dca9d7b098c0f68a069ca7279c5858a1903ea0f5464b86270e4e123c66c8cd7053a1c545318db517c239a473e8b44940f2d2c08b8c211c1e297c19f8bd712da2f7427f8c2917862bcc3dc8a5d1abd36fe6df811712d6383c3dc8c43183a) (ReplayFast.packedGroup 6 0x38b65e38c6d151227b44d889851502051c01983db0956267c71689899c8e29f45ab4e17960e30944fb89bf13e2385c5ad898916ae274c59a8bd114ee0cfc5eb8c2114ea278c4ee89e11b3631fc5db8b85178e261c60d8d1915f2393c6918eb718aa2fec5878ae11a5131fe4f089bf13ba27c459a8d9b00761f5463f8c2513ee385c5ad898916ae38745af8d1d1b6628ac2f18987190625ac5db8d1d13e2274c59a8c1517a2309461080b914ee0cfc5eb8e1d16be29e44f189dd13be265c6418d2311d231b45d38e51146e35346c98e55160639b45908b4117a619d47618bfb161e2b845da496b9a4625ac5708de892d725ac01d87d5184a2fac4c48b5713a62f4461081d514ee0cfc70e8a7917f62cfc75b8e471692346465a8c6d1a9a2e9c5488ab718ea2ce43958b7314de2bb45788ee29457347401d87d5184a27dc4df89f11c2e2d6c4c48b57166a365c5e88c211c3a277c4f081f10cca28ac5628aa5183a2abc0448c2513ee26fc4f88e1716b626245ab89d3166a30545e88c21017229dc19f8bd714f229d44ef8abd156e2b0464e8c6d174e39546918e4f1cda2c84615839716822f4c3c58cb71b5130766a68cb5183a391a562c9e113e22cd46cb89df0cca2d0c0f88089162e38745af8c7f1b6634743ea89bf13a630545e88a77067e2f5c6128c2114f229d45628bc7193a31b451b8d231a9a30ac6c98e55160639b45908b4117a63b6c69087c5135930762d48e4c9937326c60e4ead9d5a30725d2c96b17493a3e4b58e8e97fb2ff460e4f0792d63c1a65eccbd18393abe4b58eae9dbb25ac76e4b5b92d62d6a613cc2718392d4e5a98c1c93ef25ac5f54c239846307269ec96b1a7926564b58994988725ac6214c6b98d6307263fc96b184a2fac4df89f11c2e2d6c4c48b57166a365c4ef89e118fd364e6128c21022e364a51bcc251842045c51b8d93806638d2728cb35182a38744ef8ab7156a353463e8e5491d338745af8bb7132e2b144748abb146d320e4e98a75183632745d38ab31589261e4b587d5184a26fc4f88e1716b6261c4e98b351b2e320c6108757110e29dc19f8bd714f213fc53a89df13c22e145e38b99183634644ac8ab31a4639446e58c2b164e1e2c3328b4301a1385e59a89dd13c2385a716c96b184a2fac235830d1c59274e4b589d3184a2f447578aff1b2627dc65d8617137a27844ee89f9166a366c01d8b6d0f6e0aac59a8d9713be27845168d4b14aa28bc33249d392d630945e88eaf15fe364c4fb8cbb0c2e274c4de89e113ba27e459a8d9b007637dc5708add152a253c610881f03aa29dc19f8e1d16be29d47238529145a2d6c2d4830d1c9a3ad45528bfb1a46306c6318b851c922edc6868913126e36ca4e9cd9313ba277c4f089d29b2725ac5e88c251d5e2bfc59a8d971b263c544f78617145a3b146a54d2d984a30843268b90966b2cd47238bd1184a30840ea8a77067e38745af8d2d15da2abc57f8b0515f22c7c53b833f17ae38745e38b65124d2c7e5db8d1d1a9a27046f2899710662c7c7998cd49a5b25ac59a8e4717a23094610888714ee0cfc5eb8beb1c3a278c4ee8d2d1612286c5858a191a4e2d5c1ae8add1bda2d2475788db176e2f1c4ac8ce7025a098c76448db92d62cd47238c2517a234b45858a1906ba37b42948eaf169227744f18b091a4e2b7412688db16662fac50d8b570f26308440f888714ee0cfc70e8b5f14ea34744cb8d4d0ada033c4988ccb179e2dfc64e4d2d91b625ac59a8e47184a2d6c2d48d2d001a086c6108a77067e393c6388cd51a462fec5698e4c99ab25ac6128e1d16be29d460d8c9d170a2e9c7478bb7156633541318996967f16a46128c2115a6393259ac96b001a2f446128f07166a2bfc78a4b3593962cd2720cb0b14320f546f64b3592d62f446128f0713821aec6f28af1166a28646f64b3592d6309459a8a77067e270435d8de515c2348c5fd8add152a2f4478384eb0436308412281d517ae38745af8a7916b634b475b8d19178e31b45db8a891c8236cc7278ba7090e2adc59f89b1055633aa59ac9c10d76379456e8e1d16be29d460d8c9d18c62e1455e8bb7158a36ca675cceb1672105c59a8bd2958b3094610888712b2346449748db960e2f444f189dd11b534664b58c2517d606543978e2c924f25ac6128a77067e2f5c53c84ff17322f1c5598e8f19a931c64b58bd1184a3abc5894cd5984a308444389591ba5393e5e885e31c9d38f657a8e3c998b2b3c6624ccb8ada332c3898cd494132ce46754bd192d630945e88a0918e2249c68c4c7192d630945e88c7112d617346128c210eae2fac4c284ab0d8206345624c7192d630945e88a7909fe30a44a6895b12aa31c44c58d231c4a391c76e8c3d12d6309476e8c2114ee0cfc5168b5b141a25ac6128beb13122d5c4f7896b184a3b745768459174528366728a0d17f632dc30b4c3d9362346c68e8be115f630f40068f1498e3256c4ac8a7918da2a244d889bf14ee0cfc5eb8bc7176e34744aa8a8114ea327470e89df1c4a391c1558a371a9a31c42e68c2518420bdc05c8a77067e2f5c2e88bd306ca19d4661897f190d38964b58c2518421d5c5f58d950a522d6c6068e24941b25ac6128edd13f52b166688b5b14360b145ab498b984a29d460d8b851652262c4b58c2517a22b0c55c8ac5155e387453a8a0d13be)))) (q (q (ReplayFast.packedGroup 6 0x17446e08c15001a318269bcc2512da252419f8bd717ba13fc6148bc31b6e346c69b4e61984a11a45d28b531cc225b44a4833f17ae2f7427f8c291a7539865658da51e72255449f8ac9130a2bcc3dc8e61022536962348da49aaf11a46ab8b0b18d6369629785f51b492c2e6128b0b17fa2bfc6a0896d12920cfc5eb8bdd09fe30a45e18db71a3638144fd8c2515aa0032585cc2512da252419f8bd717ba13fc6148675178624144ad8b0b1af230944ad89051aae19d4447898512da252419f8bd717ba13fc6148bc308d22b246f98b5317222e9431e899f1d0d35e6610895b120a25b44a4833f17ae2f7427f8c291cea2ff457f8d571a8219d4447898517ce2bcc2f0863d1bfa35d46bc8eb9127e2a644cf8be11766308c50b89a51cd52c2e5c88df297fb355c5fe8b1a959b11a4235830d1b4b2e945a94d579aae11a46d28acd18d635044c78b0b14320d746f64da5984a36944aa896d12920cfc5eb8bdd09fe30a46218b2915f634ea594cb291635310e5948b1b1a82308c735800d184a2b526d2cc25165235046108675111e26144b68949067e2f5c5ee84ff18522f9c70784ab0ae620e46d28c43184226144478675095635045f38469131e2b3463588f11df638846ab8e4091e330945948469159a31ac6108985111e19d42558da511e2263c50c89991a8225b44a4833f17ae2f7427f8c2917ce394c6128469159a31ac4b68949067e2f5c5ee84ff185232ec4e38d3a997711a45668c6b130a223c33a84ab19762bfc4c78a191b5a09e457985731a8229747078b3b08d22b346358985111e19d42558cbb131e2bcc41c8d4114ba383c53d8c25161625b44a4833f17ae2f7427f8c29178636dc68d8a5d1c0e379a59dcb3b124a357a729ce2107aa394c64b89c70c2e2a0478a8bc69887308c62188f3124634ec58d8d2313e62bec4fc8bfb180a39ac6aa86c3193e2ecc50b8b151729369661280711b4a29b457985731bfa20e433a888f130a25b44a4833f17ae2f7427f8c29178636dc68d8a5d127e360c6298ddd153e377c5c388f90aea28fa77dcdad04f215cc52e8af31c1e20f44928efb199634e259dcb0b0ada332c4898b3916763a7a594cc25184219d4447898512da252419f8bd717ba13fc6148be71c1e11a45948959095615cc41c85091b5a37946c08c4f1a7a2614447867512b212ac2848d8100e2369c2b98d5d1c1e2b3455f8ecd188624bc6ec8acb0746337269ecc6b138e34f46c08af31bfa2564563898514ba383c5528985121215046c28aab1aa92a9669c892f154a2a847304d3d96a634f450d8ce7137230944b68949067e2f5c5ee84ff18522f0c3ba8df2937332ec7298e209cc339846aa4d41984219d4447898517ce29745798e0f08d22d246a08e21189a31ac5668ba516a626e44ac8abf095620e42848dad153636042a0892f1a7126e66108be71a8238844dc8b1a9a832d2433a888f130a11a46a08acd18d6352465d84ab12b22c6a6a0cb4908d22e945a98d411a9216a433a898512da252419f8bd717ba2b742b988390a1236b46aa8d8104f22a946da8a5d15e6383c4ae893d1abd36d66368b85176e39d256ec675111e26142558959163532ee52e8af31c1e15cc2848d81197621b46af8b1b12b2098c6734cbb984a36b413c85091b0219d44b68949067e2f5c5ee84ff18522f0c58d893d1e3537964aa8dbf1635360e0388a6d0a12241c24589fd1546360a627cc2512da252419f8bd717ba13fc6148d3a9a8319d4447846918d615e46a086491072313c64349cb984a2b541ae89c1139624944f78ba512920cfc6108be714ba2bcc7078469001a379456d8cbb1e2a2b745708c6b169226e45fd85cd1c421e0420a85291b6a2edc5cc8869157233141a68da71abe1b545384db5984a36d45a68a6314e2386c1f44e2d91ca28646108e83162224a26f3ca1913820d746f34cbb95fe144c65d49b1984a2b540068ada9ceb309473a4e1797ce25143ab8c209b3b305400685131e2934de4e689cf1a6d39be4ad89851cdd38164e68e05139e238a50acc25142a367268ccbe71c4131e615d8c7893a72f7427f4b5b94362d6a612cc2518421d5c08b89d3130a34644ac8e1700662aec360897d1485385e70b89b113a6256468c89851c5a2cd460a8bd114f213fc6128c2918421d5c53b833f17ae29d44ef8d1b1512347460d8be1160639b45908b411e1e2f4a4d8c9b113a6256468c89851c5a2cd46cb8c1517a229e427f8c25185230843ab864d1c3a277c4f08905028e12ac0688b41168639b41b18be1162e386452b49d39c2e30944e98a7918da2a244d8890514ee0cfc5eb8bc71c5a2cd46cb8c1517a230843ab864d13be27844c2895b028e328470b8c2513a629e46368a891362051c4ad890514ee0cfc5eb8bc7176e38b459a8d9718421d5c70e8b5f13be278459180331a5a2d746d98b4306c6276c3324ca1950239b45a083db19422d0c58b83629c5b385c4e98c2518421d5c53b833f17ae27dc53c894d1c5a253453c84ff184a30a46108757110e27dc72389ed17c2261468c803315761b042558dcb0a5226a44c44e47958e253470b8c251842221c3268e1d1a3a346c4d889051c32391c5508ab3130a051c68c8f0b11fe295c6738dd11bf624e478b4e479c3a385c68e8d1b136238644a68c251842221c4fb8dd315be3a3c5ab8a7d1c8d) (q (ReplayFast.packedGroup 6 0x25144bd8a3e9bf32edc55f8ab9185e2e62720c8b916062c3450b8a1b1c8237e466b8c151cf935ae1ea8a3c9427232c50a4a1194262842571c96d17ba13fc6148bc31b6d26ee75f8e97141d26de4db89bb15c62e846b58aeb16412ede5db8e7496a311ac5a84acb8b9a24a44a28acb12f233724f5ccd1183d2b965728a1713d5335e393848f19ae33643658b449b7731e46dd4d959cea36545578afb13fa2f4c6ca8aff14c22bd45f9888f165a25b46148a7f09fe0e8c5ee8bd717be2e4a4fec9fd17c12f7e00b857917be263451e4b93990e38b42fa8e9891bf36dc68d88df1e3a2e4c78d4d9597a6297c4fb8d9516b227bc5e98a5f13ee223c4fc8eaf161a285c5ca8b131d362d5c1628947143e28f26caca610cea36546068b571cd62b540064f1d939e273478e4bd397a62bf457d8e0d1cf23a145e44bd39e2a2f4a6eece0d1bba2f2278aca4b1e2a2b540064a4b88920d9c7564bd3947a258c4b08bd31c1e2bfc56a800d1e292f4e5e98a6096a30c3474c4bd388ce2f4a707c57b0a263ab25e9c579197a33326caca5f0cea3b747578a3d14c2365460f4d23961a2e52678ca5f1dba28f42948d9512513b5653384fe95e713fc6148bc29c9b16a47264941962a250275fc01d16b1355e56f8e98989b06543978e989cdf31347374a1f984a287a766cd571d99369675f8da4928f31344a34c1f989a307a6b4cc251ad1239e61288e699a333446d24f1b984a3c6a6f9cc251be5279e61289e699cf355c6734eb79d6e369272cce591b49354e6268d529e732bcc79c4e2d9c5a3b5262ccaf318b13a466128e9093fb2bcc4fe4c6b9aae31ac6784e8595e63a1276cced91b493b6e76d8da49d4b31ac7524d959b2a3692672cce51b492b566128ad4995730946554d339a6636925e6cbcd1b49395e72b8da49c9b39346d24bfb97f6348a56fcd5715bd38366128e0c9a5730946954a0f984a283a692cc251a49347e5e98d1e9b6f30946db4a5b9c5a296a63ace0f18e92e466358b9092ef2bcc4bb4c1195e63042521caf3148530866108b50981b313460649c7938e292a6efcaf31bbd37765798ddc9bab355c6ea4dd39aae374a6e6caf31b9933ee7168cfa9713271c5c44c879c5a321a66ece2d19b933366168ccc9247248c66449499292330a4d7cc4d0955244e6168912997331ac65c4a3f929228fa4a2cc4d12892f9e62686c0942b31341ed4b9398d62e4a4d5c9ab12413a860068a151d41267e62684ab133e0f6a691cd231a3d3a6674c8be69a3f347c5e189af184a36dc7928d1b1952306a51dc949091628ea4d5cc25123a26aa710ce2d190e337459c8ab1173d24a66268c1e95c331ac4ad8147172137be4e08ae11bdd3a0e58685f71d2d3a664fb8b5b96b62d5a6faca170c4e36ec5888b369a8b30944e789cd1a8926066d289810c3637d2716c2f71b4931363ab8da4985b207c6d24923848a3692610c3c51b49252605c8da49aaf221c6d249c78b863692579c1171b49383e0ea8da498d719346d2cc2508d236946358e0f15e6271c5818d5712920cfc5eb8c2112462f4c20b8c2d184a252419f8bd71aae248c5e98e0f15e638b46264c2d985a3a646128949067e2f5c6ab892317a611a46d28c6b15e6271c61089291d053a663128e989253285c58689289c1f30945798d57184226144b68949067e2f5c5ee84ff18522f0c6db8d1b17ce383c7108529159a34ec4918bd30ba2224c7028c5b120a256c3e98cb90c7a35ec6ba8c95132a0b140684d3b984a2bcc4a4833f17ae30846ab892317a611a46d28c6b138e2c0c4f68dc10c4e33047414af3984226145f38af31a7625540198dfd1a7630946118b1b12920cfc5eb8d5712462f4c2348da518d627bc5c784691b4a31ac5038c210c2e33047414dfd9c4214a456684ab0ae601c42848dfd14da24fc54f8e34927f30946ab898512da252419f8bd717ba13fc49f89550066361449189051cea2f4c6ee8dbf1a6e2edc5608ab51636287462d4c2392aa36fa69dcc2512da252419f8bd717ba13fc6148d3a992b14244c28529192a25cc2554c4d88d236946358c4d1c813696612896d12920cfc5eb8bdd09fe30a46d289551a7630846d2895912b62534611898f1aae252419f8bd717ce380458d8d3717a62bec2e888e51b82189c72d8bb3184225bc7414da5984636942e68aa114322a9c54f8bed00e2369c14d8cdc97db308c6d285cd130a0b143604aa1984636942e689850a120b143604a19984a28646118da50b9a26145508bed058a3af250ccc23131e28645848d57130a25b44a4833f17ae2f7427f8c29178636dc68d8af31afe36047018d851246242c4828e751a462f4c7028df3176e27c44978aaf15862ae455f8be117322c6c57188e51cfa083c10389c4925f25b44a4833f17ae2f7427f8c291cea308c4c78da50b9a37744978be116362bec4e54c239b4a17344c28af308d2308c5d28b5315922b2c7308b0b1a86380c54d8c2512da252419f8bd717ba13fc6148ac913da355c4918bd311ca348c5798e031b0230844c28bc317ce01cc1d58d851be62fec54c8aa1125e2ecc58d8e7b15f611640068c6095372a6c324883909561b043bc89791b0a2a8466e4d43961611a45d28b53159636942e689850a12350c0c684aa961725644ad894d1cc2308c6ab8949067e2f5c7008b1b17a62bec47284591a6e) (ReplayFast.packedGroup 6 0x25be4b78ebf159638a2680cd011cfa3afc5818a9316b139f65db8a3d15962e144f5896d1cfa2d0475f8ead15a139f651e8e7d0c4e28546a98cbd19822d626a9cacb147a14a44ad89851aa625cc4d74a1593d625b45338bb709fe30a45e18acb170a31b451e8a150d9a38a44ac8e4d19ce3a647068bf29cfb2edc51e8acb170a27ac4b68e7d1cae26fc53384ff18da30a45cc8bc3142a2acc4d58a5f1e363a3c6ea4e579cae2f0c5658b6116b225bc7144e57976e39f451e8acb170a27ac4b68e571b6e346c6f989ed147a2b2c6438f1d120a1f4c3f6895b1971395e53384ff18da2e645598db71a3637cc78e89ab12ae110472b8d5717e537560ce8dd4937f26fc4f685d1085237045ce8aef0fde26ec0c38a6895a3299c530852912f631b2726cad11c9924ee6f98db71a3624ea565cacb1d5a2bec4f98eaf13f22d8c7348eaf0c4e30540068b131b3a352a734ce6916b22c3450b8d23162636ec66b4ead91722d62565cacb12de2d62565cb5915f63abc4f5896d159613fc5ee8a671d7e15847568b5914c23abc52f89f71d36286c7358b37001a39ec6094e9b96b2285c74d8b57162230346de8ded0a5235aa565ca6118522f0c4d58db71a3624645ac8a0515f627cc75789f9159606340a38cd11e3a296475089fa95972edc6148bc31356297c4fb8b5915f627cc75789f9183e30342fa8b57159639ac55c8a1116c62e62756ca1715f62b540068e6b1d5a0d7455f493b9e3a051c4828b911e35321e71d899a957f2c446f64e2992b638a451e8b591a022afc5308b03152627ac4b68a6709fe30a45e189ab17e6321c4f5896d14ce13fc6148bc31356347c4ad8e29147a2d645028d01127639047074c8794c217346434a93961a285c2b0841715252afe4c2896d157e2cc42e680db1d9a2f9c5f98979135633745e18acf1852304c4e94c8781b63b32707cc131c1e296249dcb0316b2256c7148a3d1a0224ea714c9850a521b346a98973135d2cc65ac8d01130a173406d897b17ce2c845988979147a285c7148c87094e190c5044e0f832a3ada4adcbb7129a2d645c289eb12da25644ad8bc718da30bc5b08a1714ce24645e1801d1b6e346c7078b930c4e250472d8c1313562cda5c9cbb716b224646db8d1b1c1e29842e68561003a285c73e8b9913563c741d18bf30ba210a45c98dc116722bbc5cf4e0f803a2c0c66086271c1d34065db8e75170a27ac4b68a9d1d5e34045ac894d12b2256c7388c6d185e2d8445c8b0314ce24645e18cc11b6e189c68d8e0e9a032a745a48d0119e1383e6e085d11e393abe54e8eaf1c1e297a76acb85176d23b65a58bd7067e27ac4768ed512312d2e48c84ff11da2f7248ccdf318522f0a6f9c9191be523ae48d84ff11d632945eb833f13d6299a48dc91b18522f0a652cca5184a2d2a678ca3d164225cc6a94a9d92da2a745ee84ff18522f0c4d58bb717e62a7453085cd16923b346788bc6953b29842e68b4913d625b454e8bf3130a3b745338cf1128639d45db8b490b9a2fcc7668b61178636dc68d8c2f1cde39c475f8929041e2d644738df91732285c2b08f1d074610a42e88e20925339d47388ebf129a2d242e68bf316b2285c2b08929031a334452c8e991446396c716829b1b7a36e474b8af70c4e2ce43c989b71bf22e746928cdd0ba227245678c251826256c4ac8bc5196124a65ac8b4912522b2c6728df918262c5457b4943935e2f9c0c68cd1058a3a6276ecbb7169217345f98ecd14be2e1476e89430a5224a276ecc6d1dba28f2766c98512b23b344bd8be7031a26a46688e98953b298454e8a3d13d625b44b08a4b1822256471189209823304475f85cd169226145f38b5912f2285c2b089ab17862d8455f8cdd15622b3c6de8def1825258653384ff18522f0c4d54c119cea17345a489851ce22f9c4be8c11179226aa54eca610b9a2d245908955153a25845a489630a52333403b85cd1cde248c48e897b1322245c489832d036e35746eb8b61128a2e544b28c1315f625f45ac8b15171229fa54ecbc913552e261d18cdd153a2e22590c9850a5226ba57bcaf7003a27b4107892d16412e565a485cd12ca304c5578abf15722d6458a8a7f9692261429489af129a248c5b08a7f13f2285c5ca8ada92472f0c4d5496592c22594567878112462a8c67d4a1584c63c6a714cb151c5127ae73a89eb142a36545b0888f130a19d4738899f135e065474c8bf31bba383455d8bc8942b2d6433a8a1514c20c7c4f58d9516c225ee4c2895901b626ba50ac96d13d630a427f8bdd1b2a2c0c45c8b61111e261433a8959142a26bc4bd8b490d9a28f449d8c13102628fa6ddcdbb1d3527ae4f58b3918422f0c6db8d1b11ce246c629870b111e19d44a449eb9cea2edc6108bc31b6e346c473891b18a638345f9870b13d62d645868a5f13ee39946ca8da517c22c0c45c888f130a19d45958b491c2e26bc16289591d322d5c5e38eb719e92cae45c8b03161a2a4c5958a3e984330845028981155a3b62610ce75176e30845f989eb1db636944f38be11b2a2d6445c8a3b16922d4451e8e41127629640ca8bc7179a304a51dcbb7161a308452f89f717e6223c33a89851b2a25144d782c512f6256474c8b5714762f1c75b8b3919eb304c67a8e7b0c49266e6db8a509237246c6f949eb97863834530831f0cea27ac60f86c31336))) (q (q (ReplayFast.packedGroup 5 0x346c76a8e7518da25b45ee84ff18522f0c78d8d691a3e2bec4f98ad5001a25b45ee84ff1d22346c44786751e3a2bec56a871b0a6a3b6c46f899b13621c3c6534f1d994a3c744828ae09e3b3c744d88a29176e324c5a4819f00162c9c4a28979138d35a64e789cd1ad225c46928b071a562bec4f98d450c4e2b54006896d17ba13fc7488d1b1e0a00747418387151638ec74b8dc713d6266c5118b491d6e309c2e68a5a960f2c1c4e089f315ca34aa5a5cabd1696374a4fbc95913ee2b7c5ad8dd296971dd478d4b5b832a2d6a5ebc957041a2e4478d4ae397ae2b8a78ecb4b1e3923865eb88e0984b2f5c6128bc493d727ac5fd4ca39696328a5eecbd717b9347e5eb8d1e994b32945a58c52976f2e645db4e7597ae39d46548bdd09fe30a45f0499b97ae32a45ee84ff133630a45e14b4b97ae2d2a652cca517af2f5c4f5c33f1cea27ac4b68a9d14ce13fc6148acb17c22f1c79c8a60953b2f1c5308acb153a26ac79c8bc8953b39d45e38a610b9a2a74565896d17e63a647378ecd19822f845e48c291be636dc27f8d1b13822b545ee8f1d08522dec6f7899b14b6304a766ce75178e29842e68e991d9a26145658e7116c22f9c5f08ac312fa290a660c985178e29842e68ac312aa290c4be8be69d332f1c53085f50a5e3a625e3cbc719822d845c28b21147933064f5896d1982299c27f8c29170a28f4590ce7515962f844aa803317862c845a88e0d17e5330666089751d5e25a45028b59161a2bfa660c97519822d6257fc61715fe38f45898cd6970b39d45e38acb13d625b45c28be118522d8427f8eaf15fe299c4ba8a9316b12e165c2803312aa25dc6ef8aa312fa241c4c28a131a652e165db8bc7170a27ac4b68c2f13d625b44758aff1d5e25d45498b5891d723ac4768a6709fe30a45e18db71a36285c6294c2f98da2d846178a671786246c48c8db71c1a346c52f8c531e0e25d45ac8a930c0e2abc4aa8dcc942f2d6450b860713f225340198dde93f32bfc4fc8d23171d2f1e73a8acb13d625b45e38b4112ea299c27f8c291b222f825e3c9eb12da2f1c27f8a6716b2285c2b08b0d1ad236e25e3ce75159630a45f080331b212b2e5db8b8513d625b45658bc714ce31b47148bb715962e144f5896d178e299c63684ff18522f0c4d58bf3189a2d047568ecd14c138a64b48e28978f2f1c6808a611d7e2b2c2e68e2912f6232c72c4bc795962d845e189ed178e2e844d58c2f1a0229842e68b93028e39bc2fa8c1e978f2edc5ac8561142e2b2c4f68bc712b6340473e87bb1d7e0ecc6dc89f518ae2bbc6098b390de6370464d8df492b717445658b5912b625bc5b08bc31275) (ReplayFast.packedGroup 3 0x26f66058abd137a0aac35d8def14d237ac4f585d1152a31d43648d1e960335143138ad50e3614d45808c7d0e1e083c65349ed9792273c605896d17ba13fc4f688e315c623846148a5112ae2f0c55e8f1b1d4a1de46354d4f9a9e266a4f6c9cd139e27b46a286271a4a241471d8151003a283a482cd1f139e302c47188e1120a083470f8c0b12ae2e4270fce1f1952328c5eb4af39c3e32a45ee8af31e35328e5ee8af291c327344708ca309fe3a4468d4c0b98162b8c68d4c0b981626c45e68ca9194a2f7427f8ed5176e255462c4bcd95aa2f346f789ea981730946054bc9979239d46db8d1a9dab25b45ee84ff1d22)) (q (ReplayFast.packedGroup 1 0x302a4f6c9ed1792302c5808d4f157a2bcc3ba89f7139e273460589f115aa32ac6a288d11602353c57989bd12da2f7427f8c291786346436689591695) (ReplayFast.packedGroup 0 0x157627b44bb89ed12a2302a55dc9ed1576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040080012000004000020480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040080012000004000020480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  exact peel_all [8,34,46,58,77,103,106,113,134,157,160,175,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b67,b78,b80,b87,b93,b102,b117,b120,b121]) rfl
