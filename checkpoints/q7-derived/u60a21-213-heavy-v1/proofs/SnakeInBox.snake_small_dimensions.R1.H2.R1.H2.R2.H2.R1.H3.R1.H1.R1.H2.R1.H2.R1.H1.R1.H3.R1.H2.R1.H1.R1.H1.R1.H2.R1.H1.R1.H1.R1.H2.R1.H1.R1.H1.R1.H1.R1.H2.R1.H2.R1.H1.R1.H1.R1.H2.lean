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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 69827109511223)) (leaf 67627683438675)) (.fork (leaf 141304358985951) (leaf 4260217))) (.fork (.fork (leaf 99509627953203) (leaf 38655893521)) (.fork (leaf 66527500755017) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 671)) (.fork (leaf 137997098901619) (leaf 62129722662957))) (.fork (.fork (leaf 40132468775) (leaf 42414448713)) (.fork (leaf 99509627953173) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1188490447982663666200514658400)) (leaf 30238650343447)) (.fork (leaf 911196409186092210184164016208) (leaf 66528440148023))) (.fork (.fork (leaf 54352341) (leaf 698225385127853240133640929290)) (.fork (leaf 1064700371365736244199323451438) (leaf 57990033)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4506085)) (.fork (leaf 48856629288) (leaf 4489647))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 57826173)) (.fork (leaf 4587989) (leaf 97318390292525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1158785629363652716749034913876)) (leaf 58383297)) (.fork (leaf 137997233119323) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 51809779796) (leaf 4538835)) (.fork (leaf 792339658304644129070137081888) (leaf 52642485)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 136903762026697)) (.fork (leaf 1188499817268455153417153937504) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 118208171532423) (leaf 1188499817268455153417690808416)) (.fork (leaf 139103322218701) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 109410601984131)) (leaf 452368769771)) (.fork (leaf 53823291506) (leaf 50467438656))) (.fork (.fork (leaf 450892194535) (leaf 68725987057741)) (.fork (leaf 4301323) (leaf 4538849)))) (.fork (.fork (.fork (leaf 54139323) (leaf 56351433)) (.fork (leaf 4276533) (leaf 70927023743041))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 70925010083873)) (.fork (leaf 4407743) (leaf 812149115899509319876720754696))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 29139004465157)) (leaf 673482905652376172523805573128)) (.fork (leaf 575) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 54696447) (leaf 990414902064898750246649135120)) (.fork (leaf 4342093) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 455590388467)) (.fork (leaf 4227405) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 70926889525313) (leaf 18143888236557)) (.fork (leaf 58384717) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 136904835899561)) (leaf 841863303177095435342177665044)) (.fork (leaf 56187573) (leaf 54893079))) (.fork (.fork (leaf 53926305) (leaf 4522493)) (.fork (leaf 5014110) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 57269049)) (.fork (leaf 4555177) (leaf 123709085573325))) (.fork (.fork (leaf 51407077454) (leaf 55530236715013)) (.fork (leaf 439079592649) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 119311441666201)) (leaf 111610833232003)) (.fork (leaf 70926889607261) (leaf 476665144109))) (.fork (.fork (leaf 4407727) (leaf 5021748)) (.fork (leaf 4210967) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4522465)) (.fork (leaf 473577759523) (leaf 4309289))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136904835899593)) (.fork (leaf 56171187) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 841863304062557166928214392852)) (leaf 4227333)) (.fork (leaf 4432411) (leaf 112706183602245))) (.fork (.fork (leaf 95111044505613) (leaf 4374825)) (.fork (leaf 53778831) (leaf 4555237)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4325657)) (.fork (leaf 101715094462601) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 817101480593356630685620125706)) (.fork (leaf 4522491) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4465183)) (leaf 123709622509769)) (.fork (leaf 55528894341157) (leaf 4440549))) (.fork (.fork (leaf 28039358603267) (leaf 56859399)) (.fork (leaf 635) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 689) (leaf 4440493)) (.fork (leaf 110511187435657) (leaf 96216999387271))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 470356140827)) (.fork (leaf 46732801122309) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 127005338427527)) (leaf 55056939)) (.fork (leaf 4374789) (leaf 17044242358287))) (.fork (.fork (leaf 70927023808577) (leaf 4342113)) (.fork (leaf 68726792233005) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 435857973953)) (.fork (leaf 4497955) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 91818415939715)) (.fork (leaf 43432789811215) (leaf 65427854876743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66528305913909)) (leaf 55958169)) (.fork (leaf 44) (leaf 54319569))) (.fork (.fork (leaf 42145980485) (leaf 117110136316053)) (.fork (leaf 4227449) (leaf 4440477)))) (.fork (.fork (.fork (leaf 56728311) (leaf 463241732871)) (.fork (leaf 140204578824383) (leaf 56695539))) (.fork (.fork (leaf 53565813) (leaf 62128917192721)) (.fork (leaf 4522397) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4489665)) (leaf 18144022437905)) (.fork (leaf 123709890896077) (leaf 123709890863261))) (.fork (.fork (leaf 58384741) (leaf 4473289)) (.fork (leaf 54494462076) (leaf 4440571)))) (.fork (.fork (.fork (leaf 4506029) (leaf 96218610196615)) (.fork (leaf 48934106505241) (leaf 95118293082253))) (.fork (.fork (leaf 4210971) (leaf 97318524526737)) (.fork (leaf 114912724066449) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 54843921)) (leaf 445254361817)) (.fork (leaf 99515801968661) (leaf 57252663))) (.fork (.fork (leaf 4489723) (leaf 58384727)) (.fork (leaf 1129071441495703231432567619656) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 53582199)) (.fork (leaf 18143888236565) (leaf 455858856691))) (.fork (.fork (leaf 35738356211743) (leaf 56498907)) (.fork (leaf 124808194449539) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 33538661785629)) (leaf 4596271)) (.fork (leaf 443643552467) (leaf 4243797))) (.fork (.fork (leaf 4440523) (leaf 55777923)) (.fork (leaf 4407759) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 35737416605713)) (.fork (leaf 55530505150469) (leaf 127004935774343))) (.fork (.fork (leaf 92918464454791) (leaf 139105066262651)) (.fork (leaf 4456961) (leaf 57219891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 87421711769627)) (leaf 99513654485013)) (.fork (leaf 99516339658901) (leaf 55810695))) (.fork (.fork (leaf 4456857) (leaf 467805692693)) (.fork (leaf 615) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 154) (leaf 4407803)) (.fork (leaf 83022322917507) (leaf 42280214599))) (.fork (.fork (leaf 4374801) (leaf 44025258081)) (.fork (leaf 87420906365063) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 119309428007063)) (.fork (leaf 29138736029701) (leaf 48933972287513))) (.fork (.fork (leaf 49796268086) (leaf 1158778375661147563935220793428)) (.fork (leaf 827006209981051255601953816590) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 827006209390692394298373619726)) (.fork (leaf 4555253) (leaf 140203773255855))) (.fork (.fork (leaf 444985893593) (leaf 734096635537178628)) (.fork (leaf 454248047345) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53332555702301)) (leaf 4456879)) (.fork (leaf 457201197817) (leaf 95119232573485))) (.fork (.fork (leaf 107213323526147) (leaf 1168690358751333830316596461656)) (.fork (leaf 100615985488007) (leaf 451026428647)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 473980461859)) (.fork (leaf 52212482138) (leaf 4292961))) (.fork (.fork (leaf 109411004637315) (leaf 713101823203226734181224775696)) (.fork (leaf 4587977) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 732911281978543932467369508872)) (leaf 42336097181701)) (.fork (leaf 4571549) (leaf 38521659407))) (.fork (.fork (leaf 100616656707719) (leaf 1010224360840251973481186525208)) (.fork (leaf 141304358772929) (leaf 4522453)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 41877512257)) (.fork (leaf 55073325) (leaf 4374811))) (.fork (.fork (leaf 58384665) (leaf 39192829977)) (.fork (leaf 693292364427837485998026178568) (leaf 4587987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 633)) (leaf 70927023743073)) (.fork (leaf 1049843277800734667185862017064) (leaf 56335047))) (.fork (.fork (leaf 55450203) (leaf 125907840344261)) (.fork (leaf 54532587) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 139104127393965)) (.fork (leaf 100617059360903) (leaf 123709622395033))) (.fork (.fork (leaf 31339772813353) (leaf 114912858316945)) (.fork (leaf 35736342749201) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 56924943)) (leaf 123709890928845)) (.fork (leaf 31339638497305) (leaf 452637237995))) (.fork (.fork (leaf 4424185) (leaf 99513654485043)) (.fork (leaf 4325759) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 54335955)) (.fork (leaf 57039645) (leaf 4260111))) (.fork (.fork (leaf 62125695672361) (leaf 4571551)) (.fork (leaf 4588001) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4374849)) (leaf 124802288115811)) (.fork (leaf 4530727) (leaf 53188935))) (.fork (.fork (leaf 58384681) (leaf 4309291)) (.fork (leaf 1267728283084202655529647472768) (leaf 4358523)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 31339772813337)) (.fork (leaf 4506031) (leaf 118210990497927))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4276553)) (.fork (leaf 95111849811981) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 871577492225609516479219892256)) (leaf 1153833264669796396540917596242)) (.fork (leaf 45636067449) (leaf 58384719))) (.fork (.fork (leaf 99513654485029) (leaf 693292364427729395758477246472)) (.fork (leaf 96217938911367) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 851768033450220264447797690392)) (.fork (leaf 95111849844781) (leaf 53331750363153))) (.fork (.fork (leaf 42334217707533) (leaf 4424081)) (.fork (leaf 106114751766673) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 1129071441495734758279226654792)) (leaf 134705544077493)) (.fork (leaf 61029808365639) (leaf 4260121))) (.fork (.fork (leaf 119311441764505) (leaf 53002939)) (.fork (leaf 24740152582149) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 732911280207620468745741565960)) (.fork (leaf 583) (leaf 4555259))) (.fork (.fork (leaf 120407060602907) (leaf 106115288703145)) (.fork (leaf 45501833335) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 70926889394241)) (.fork (leaf 4342091) (leaf 467671458581))) (.fork (.fork (leaf 4571585) (leaf 72022508003331)) (.fork (leaf 4506061) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 55827081)) (.fork (leaf 871577492225609516479488393248) (leaf 78624276406403))) (.fork (.fork (leaf 70927023349823) (leaf 463107498759)) (.fork (leaf 51944013910) (leaf 119311441272983))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4506057)) (leaf 4473241)) (.fork (leaf 57662313) (leaf 4555189))) (.fork (.fork (leaf 4227393) (leaf 57731139264581)) (.fork (leaf 713101822022495500225963294736) (leaf 26)))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 69827243728959)) (.fork (leaf 121509793800269) (leaf 475188568873))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 757673105447744466510940487698)) (.fork (leaf 4210987) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70926889590881)) (leaf 1049843277800734667185996464168)) (.fork (leaf 141304358969569) (leaf 112705109844037))) (.fork (.fork (leaf 106115288719541) (leaf 62128917192783)) (.fork (leaf 139100905971885) (leaf 55630449)))) (.fork (.fork (.fork (leaf 52828443) (leaf 121510062301261)) (.fork (leaf 58384761) (leaf 124801482776643))) (.fork (.fork (leaf 4243837) (leaf 4456897)) (.fork (leaf 35737953542169) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4276569)) (leaf 101717107974313)) (.fork (leaf 95115071037453) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 53330676293657) (leaf 14844413698051)) (.fork (leaf 4227373) (leaf 4243717)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 46440415236)) (.fork (leaf 112711552868493) (leaf 127008962797667))) (.fork (.fork (leaf 67626206978075) (leaf 66526963769431)) (.fork (leaf 4309253) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4456849)) (leaf 112707257376845)) (.fork (leaf 57613155) (leaf 53328528793617))) (.fork (.fork (leaf 4571561) (leaf 47245819920)) (.fork (leaf 668530540958600925356459376646) (leaf 4292989)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 141304358985919)) (.fork (leaf 70926889525345) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 136904298930389)) (.fork (leaf 72022507970563) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 137997098901595)) (leaf 931005867666333555936184696888)) (.fork (leaf 990414902064898750246514917392) (leaf 4587991))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4325717)) (.fork (leaf 56531679) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 4407735) (leaf 106114751766697)) (.fork (leaf 4260169) (leaf 42951385169))) (.fork (.fork (leaf 4440533) (leaf 140200551833775)) (.fork (leaf 98416693764227) (leaf 44535522664463))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103916265447477)) (leaf 4555235)) (.fork (leaf 4235779) (leaf 124808731320451))) (.fork (.fork (leaf 48453926946) (leaf 66524279119913)) (.fork (leaf 99517413531813) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4243739)) (.fork (leaf 4506001) (leaf 48934106603545))) (.fork (.fork (leaf 53330676293661) (leaf 4456873)) (.fork (leaf 136904835801289) (leaf 53332287234073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4260113)) (leaf 52231030431771)) (.fork (leaf 139103322218653) (leaf 43354087511))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 66526963769417)) (.fork (leaf 139103053652125) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 4391291) (leaf 4268551)) (.fork (leaf 56908557) (leaf 53332555735117))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 112711552966797)) (.fork (leaf 58006419) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 136901614280857)) (.fork (leaf 4358441) (leaf 70926084087873))) (.fork (.fork (leaf 4538769) (leaf 66528037642343)) (.fork (leaf 4407731) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4522419)) (.fork (leaf 1059748007188411278803332268172) (leaf 47830836387863))) (.fork (.fork (leaf 100617059377319) (leaf 4456929)) (.fork (leaf 110512261111943) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 57629541)) (leaf 822024830477183337389646970892)) (.fork (leaf 4276505) (leaf 58384657))) (.fork (.fork (leaf 136903762026649) (leaf 99513654550581)) (.fork (leaf 52883652708) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 56318661) (leaf 53331750412365)) (.fork (leaf 4588027) (leaf 460154348287))) (.fork (.fork (leaf 138003407790235) (leaf 110512261177481)) (.fork (leaf 52229017165851) (leaf 851768033450251791294591041560))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 54499815)) (leaf 1109271653573455062324326301760)) (.fork (leaf 112707257344069) (leaf 139104933028021))) (.fork (.fork (leaf 62127843418129) (leaf 62129722466349)) (.fork (leaf 66526426767385) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 55433817)) (.fork (leaf 46734143692805) (leaf 136904298930391))) (.fork (.fork (leaf 4276601) (leaf 134702322573365)) (.fork (leaf 69827243532351) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 62129454243913)) (leaf 4399639)) (.fork (leaf 1247920940039705221736103870584) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4588005) (leaf 18144022437911)) (.fork (leaf 4424161) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1129071441495734758279361364040)) (.fork (leaf 62127843385361) (leaf 57596769))) (.fork (.fork (leaf 55614063) (leaf 54483429)) (.fork (leaf 965653078595662189055595044870) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 112705378295877)) (leaf 599)) (.fork (leaf 641) (leaf 116008879808643))) (.fork (.fork (leaf 4374827) (leaf 4555265)) (.fork (leaf 141304358985975) (leaf 4227369)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4211007)) (.fork (leaf 138003407855771) (leaf 55974555))) (.fork (.fork (leaf 141304224751841) (leaf 4391245)) (.fork (leaf 46843117578) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 47380054034)) (leaf 140200686117039)) (.fork (leaf 99509896388629) (leaf 84122371432583))) (.fork (.fork (leaf 4260137) (leaf 55024167)) (.fork (leaf 106114751783085) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 4588029) (leaf 1084509830362490931463398277174)) (.fork (leaf 4407711) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 136901614280873) (leaf 62129856897103)) (.fork (leaf 98) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 106115288703129)) (leaf 95115071070253)) (.fork (leaf 4325729) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 139104664330421) (leaf 4235779)) (.fork (leaf 787387293610801321311109234718) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 4489629) (leaf 1064700371882249584611865968782)) (.fork (leaf 140204713140347) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 453979579121) (leaf 1193447346517305449837751713954)) (.fork (leaf 4530727) (leaf 4505991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 89619258433539)) (leaf 53942691)) (.fork (leaf 117111747322053) (leaf 141304358985967))) (.fork (.fork (leaf 62125695672337) (leaf 139103053717709)) (.fork (leaf 55401045) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 54680061)) (.fork (leaf 99517816021045) (leaf 137997233135739))) (.fork (.fork (leaf 130307497500845) (leaf 55990941)) (.fork (leaf 4260193) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4473257)) (leaf 53332287332425)) (.fork (leaf 4456905) (leaf 4538781))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58384695)) (.fork (leaf 29140078370853) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136904835915977)) (.fork (leaf 101716973658265) (leaf 4473305))) (.fork (.fork (leaf 106115691372719) (leaf 139104127590573)) (.fork (leaf 1158785629363639204299945443412) (leaf 693292363247137775041065943048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 18144022454287)) (leaf 4342043)) (.fork (leaf 136905641205941) (leaf 55417431))) (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 35737953558581) (leaf 58384753)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 846815668756404478836625424406)) (.fork (leaf 437334549187) (leaf 54155709))) (.fork (.fork (leaf 57056031) (leaf 141303956119745)) (.fork (leaf 54876693) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 7129)) (leaf 4456953)) (.fork (leaf 66526426865689) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 128108608430249) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 35736342700049)) (.fork (leaf 4424105) (leaf 140200686117023))) (.fork (.fork (leaf 4292909) (leaf 466194883345)) (.fork (leaf 639) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4292941)) (leaf 4210959)) (.fork (leaf 140204578660475) (leaf 62127843418185))) (.fork (.fork (leaf 110511187370119) (leaf 452771472107)) (.fork (leaf 72019286728707) (leaf 57072417)))) (.fork (.fork (.fork (leaf 4399639) (leaf 125909315919971)) (.fork (leaf 70927023611969) (leaf 4292929))) (.fork (.fork (leaf 4227361) (leaf 478410187567)) (.fork (leaf 57088803) (leaf 112706183602251))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4407779)) (leaf 911196409186092209084383756336)) (.fork (leaf 69827109511271) (leaf 4407687))) (.fork (.fork (leaf 122) (leaf 56711925)) (.fork (leaf 457066963705) (leaf 4358445)))) (.fork (.fork (.fork (leaf 4538837) (leaf 476799378221)) (.fork (leaf 4432411) (leaf 441898509007))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4276531)) (.fork (leaf 58384685) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 737863646672391243276268879882)) (leaf 114912858317001)) (.fork (leaf 54430859288579) (leaf 26941055115281))) (.fork (.fork (leaf 4374829) (leaf 172)) (.fork (leaf 86322065793051) (leaf 4588003)))) (.fork (.fork (.fork (leaf 55794309) (leaf 470758843163)) (.fork (leaf 69826572574823) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 44535523156041) (leaf 4227345)) (.fork (leaf 57731273482279) (leaf 457335431929))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 473711993635)) (leaf 61029942616163)) (.fork (leaf 58022805) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 140203773452463) (leaf 43085619283)) (.fork (leaf 53331750395977) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 119311441764553)) (.fork (leaf 4473315) (leaf 478275953455))) (.fork (.fork (leaf 53205321) (leaf 4522489)) (.fork (leaf 136904298930377) (leaf 1064700371882249584611597336622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 56515293)) (leaf 4596271)) (.fork (leaf 1079557465668652625655670014100) (leaf 4473271))) (.fork (.fork (leaf 56367819) (leaf 1064700371882245078263190896686)) (.fork (leaf 767577834835439090877182820374) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 4407763) (leaf 4309293)) (.fork (leaf 70926084202545) (leaf 92919001391241))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 35738221977645)) (.fork (leaf 443509318355) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56138415)) (.fork (leaf 4325697) (leaf 136905775325399))) (.fork (.fork (leaf 4506083) (leaf 70927023825007)) (.fork (leaf 57645927) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 4325665) (leaf 136905641074869)) (.fork (leaf 473846227747) (leaf 466060649233))) (.fork (.fork (leaf 44535388905489) (leaf 792339658304644129070137147424)) (.fork (leaf 629) (leaf 140202699514015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 99509896421429)) (leaf 141304224555201)) (.fork (leaf 647) (leaf 4243757))) (.fork (.fork (leaf 56679153) (leaf 52228882915351)) (.fork (leaf 455456154355) (leaf 4473337)))) (.fork (.fork (.fork (leaf 4391265) (leaf 74225826193411)) (.fork (leaf 631) (leaf 679))) (.fork (.fork (leaf 112706183635021) (leaf 66528306044981)) (.fork (leaf 464718308107) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 931005867666333557036501762104)) (leaf 990414901474535384244131266576)) (.fork (leaf 57105189) (leaf 99513654517813))) (.fork (.fork (leaf 476933612333) (leaf 460288582399)) (.fork (leaf 35737416605737) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 601) (leaf 110510650499207)) (.fork (leaf 935920755438411884356153589818) (leaf 4522393))) (.fork (.fork (leaf 72022507954179) (leaf 134702322065461)) (.fork (leaf 62129454227497) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 437468783299)) (leaf 85214231765019)) (.fork (leaf 58384725) (leaf 5014111))) (.fork (.fork (leaf 42334217805837) (leaf 61029808365607)) (.fork (leaf 732911281978543928618877485064) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 87421577486363)) (.fork (leaf 58399683) (leaf 4309323))) (.fork (.fork (leaf 140202833862871) (leaf 931005867666333557036501631032)) (.fork (leaf 911196408632676376074215096368) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 47832447000599)) (leaf 91819355463811)) (.fork (leaf 128106594902153) (leaf 134702322327605))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 136903761928345)) (.fork (leaf 62129453998121) (leaf 4325753)))) (.fork (.fork (.fork (leaf 475054334761) (leaf 62128917192781)) (.fork (leaf 37934560485379) (leaf 101717107974297))) (.fork (.fork (leaf 123709622509781) (leaf 470624609051)) (.fork (leaf 4276521) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 125909316690019)) (leaf 1188499817268446144018875940960)) (.fork (leaf 464852542219) (leaf 4334095))) (.fork (.fork (leaf 97318390046765) (leaf 1247920940039705221737177612408)) (.fork (leaf 123709622493385) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 123710025162911)) (.fork (leaf 76425118900227) (leaf 48934106505287))) (.fork (.fork (leaf 44964896879) (leaf 4571545)) (.fork (leaf 4440531) (leaf 4342041))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 657)) (leaf 4325755)) (.fork (leaf 113809185431687) (leaf 226))) (.fork (.fork (leaf 52228882915343) (leaf 57731139051561)) (.fork (leaf 54303183) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 4276485) (leaf 141304224751809)) (.fork (leaf 4555201) (leaf 4456951))) (.fork (.fork (leaf 623) (leaf 451160662759)) (.fork (leaf 53332555767885) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4309321)) (leaf 473443525411)) (.fork (leaf 50601672770) (leaf 54628696190))) (.fork (.fork (leaf 4325659) (leaf 4227441)) (.fork (leaf 4522421) (leaf 56154801)))) (.fork (.fork (.fork (leaf 58384713) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 4391293))) (.fork (.fork (leaf 56548065) (leaf 871577492225609515379708264480)) (.fork (leaf 69823350956063) (leaf 4358443))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 85218258313243)) (.fork (leaf 464449839883) (leaf 4342021))) (.fork (.fork (leaf 4391269) (leaf 141304224768245)) (.fork (leaf 66528440279095) (leaf 625)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 43488321625)) (.fork (leaf 665) (leaf 4506059))) (.fork (.fork (leaf 113811198697607) (leaf 4342033)) (.fork (leaf 87421443301511) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 464584073995)) (leaf 461765157637)) (.fork (leaf 4473267) (leaf 41743278143))) (.fork (.fork (leaf 4563499) (leaf 48185458718)) (.fork (leaf 68727329169461) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 57731273269289)) (.fork (leaf 68727597867061) (leaf 4465183))) (.fork (.fork (leaf 66526426882073) (leaf 80823165411331)) (.fork (leaf 137997233119347) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 85218258296859)) (leaf 250)) (.fork (leaf 68727060930605) (leaf 47782756376))) (.fork (.fork (leaf 43756789853) (leaf 475322802985)) (.fork (leaf 124801482793059) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4391281)) (.fork (leaf 130) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 62129856913511) (leaf 4243813)) (.fork (leaf 140202833862815) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 99517815234611)) (leaf 653)) (.fork (leaf 4522451) (leaf 125906229502117))) (.fork (.fork (leaf 57285435) (leaf 69825498701855)) (.fork (leaf 940910596906454227163330347068) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 54860307) (leaf 792339655980340863884071403552)) (.fork (leaf 53959077) (leaf 54712833))) (.fork (.fork (leaf 123709622493337) (leaf 70926889590897)) (.fork (leaf 66526426865737) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 140204577906811)) (leaf 4424093)) (.fork (leaf 136904298930329) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4358465)) (.fork (leaf 645) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 70927023808625)) (.fork (leaf 85214231748619) (leaf 39058595863))) (.fork (.fork (leaf 461496689413) (leaf 1129071441200555326253214793800)) (.fork (leaf 130304007577645) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 58384705)) (leaf 62128917192777)) (.fork (leaf 4292907) (leaf 120406925860891))) (.fork (.fork (leaf 4325757) (leaf 742796666782183246296282071052)) (.fork (leaf 4309265) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 67626341195803)) (.fork (leaf 4538777) (leaf 66524816023605))) (.fork (.fork (leaf 66527500754985) (leaf 133)) (.fork (leaf 53332690001951) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 585)) (leaf 4571537)) (.fork (leaf 127007083520135) (leaf 65428391780451))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53746059)) (.fork (leaf 58186665) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 812149115899509319876720771140)) (.fork (leaf 101716973494325) (leaf 140204578824415))) (.fork (.fork (leaf 4358513) (leaf 58384765)) (.fork (leaf 120407194820635) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1105924)) (leaf 56892171)) (.fork (leaf 53330676293663) (leaf 29140078338053))) (.fork (.fork (leaf 106115691307167) (leaf 141304358969537)) (.fork (leaf 4309361) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 56630151028807)) (.fork (leaf 4424129) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 54663675) (leaf 442032743119)) (.fork (leaf 4440573) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 871577492225609516479488393296)) (.fork (leaf 123709085556881) (leaf 85218258280459))) (.fork (.fork (leaf 134702591025205) (leaf 100615582834823)) (.fork (leaf 68725718556749) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 68725718491165)) (.fork (leaf 4424149) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 58203051) (leaf 732911281978507899821858521096)) (.fork (leaf 53330676293649) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f60eb860e94f70ce40364a79818e1c7253bc463030129d642f85c494e70ad43774a718f4a1402537c2110c8929b621a89c294d7054c4e14a698f46270a533c4fb1385299610589c294c7190c4e14a6193860d3428d4a5f9386021428d49819302270a52ec47d1385296e0c989c294b30bcc4e14a578046270a52ac8531385294e2da89c294a31b9c4e14a4f885a270a526c14d1385292e11d89c29493270c33389c4948f270c06289c4948b270c0bf89c49487270c16f89c49483270c00989c4947f270c42e89c4947b270c2e189c49477270c15989c49473270c317851a946f270c1ae851a946b1f2c4e14a338a52270a518c239138528be18789c4945b00f44e24a2b90522712514c5871389289e14789c4944b2714014822891bf237c4e24a23938a16ec1144a218ff2271250fc55d1389287613289c494371a7c4e24a19879a271250bc0f9138928563a789c4942712544e24a11834a2712507c30b138928364e185c71389282e4e182b71389282637889c4940f271421c89c2940b27140aa89c29407271428189c29403271410989c293ff271432389c293fb270c1c089c493f7271405289c293f3271440389c293ef27142b289c293eb271441789c293e72714104822893e3271431f8228917f22fc4e249ef938a08644e149ed871227124f5c811138927a613c89c493cf167c0c649e58ab210a423d862503de1cdc09086e30eb60dac03249e38d3223bc11b49e180222776164840c937326e44da884b005a121412d826103fe051c2d589bc938f19f44e288df11b6271a4e0c9d308661bac3fe8499104e27024efc7490ad610fc4ed849b06f6277c4da884b137226340ff814713ae16ac14289bd070e098415e8485041a03f409789dc93bf096c17d88ed04c1277629c887e93b72634268888093b313444c788818cea21fe475830290fb21ec43e887f110217e24ebc9b51096247448c81ff028e16ac4dd495d8f4a140410e489b93a6226c21987fd09321bac4e0882703b601c44ae83e29137274c375889b13ab256428749d38abe06a44e8c9cf13a221dc41f49d1926224cc1f188130a6a0a2c30a49cf90f220fa4e6c8c11035272e12d82fb06f5272643d883e938f077402949c38f9e270a4e2c5311387189c1a849c1938222644ad88129383256428749bf86d2245431b49bd922e246c4ddc369133618da4dcc7ed136f1e4c4dac84b054d26ce2cf84ac93630aa422749af8dbe113a4d6c4ed089d26ae100844e935318cc22749a786c6113a4d2c033089d268e2bb844e93430724227499f889e08ac0b5499d889e1c440b5499b889e0b4c0b54999894a146a4cbc1b30a3526562f9851a9327030432b49918ba6195a4c7c657015a0e4a4c6c657102e0e4a4c5c6570d5a0e4a4c4c44f030602e24c3c44f05c602e24c2c6570cba0b3a4c1c65707320b3a4c0c7e50a3525fe1ea851a92fb1d5428d497b893a146a4bcc5e90a3525de189851a92eb010c28d497385fa146a4b8c51b006208a24b7c51b07de08a24b6c51b022e08a24b5c51b0c0a08a24b4c51b00ba08a24b3c51b0f8208a24b2c2cf011e195a4b1c0b907be1c324b0c0b9094e1c324afc0b9036a1c324aec0b906361c324adc0b900961c324acc0b910721c324abc0b90cc60b3a4aac0b9073a0b3a4a9c5bd0a352546156851a929f1ba428d494d859e10c405c494b81960b3a4a4c71f059d251e23382ce928b06141674943802a0b3a4a0c861059d24fe2e482ce927b0ae4167493b8dea0b3a49cc2cf020a000249bc2cf008a000249ac2cf10660002499c2cf0b1e0002498c2cf052e0002497c3c302d524b6076816a925712340b549298af605aa493c23102d524960b5886f089d248e0b585d9089d2486163816a923f05ac3dc844e923b05ac110844e923705ac1c7844e923305ac40e844e922f05ac140844e922b05ac359844e922705ac2008392922305ac3c08392921f0d24114490d80fe08a2485c543045124261278228920f1a0411449058f920e4a481c5270725240611a839291ff197c1c948fd87360e4a47dc0bf072523e638b839291ef116c1c948f58a1a0e4a479c3930ebe195a478c3930956195a477c3930d9a195a476c393082a195a475c393069e195a474c16b01fe1c32473c16b0eae1c32472c16b093e1c32471c16b035a1c32470c3930436000246fc85904512376099822891b71e1411448d989b208a246bc1e50451235630d822891a70d1c11448d18452018428d48cf84521f0c28d48cd8a3e08a2465c229045a146a464c229072a146a463c22908a6146a462c22902e2146a461c22905aa146a460c2290162146a45fc373045122f621e870c9177055c38648b98f521c3245bc5070e1922d6324870c91670e0c38648b1814e1c32457c80b0e1922b62c8870c91570a6438648a98e1a187c05c48a78e1a01f405c48a58e1a1f7c05c48a38a821c32450c70d0cfe02e244fc70d01ba02e244ec70d08ee02e244dc70d05de02e244cc70d003a02e244bc70d109e02e244ac70d084e02e2449c70d02120002448c70d0eba0002447c127045122363ba8228911707541144889866a08a2443c0010a5a1c32442c2e70001220e0008487059d2206000802f059d21fe0008575059d21f600083ed059d21ee00081c7059d21e6000832b059d21de000805b059d21d600087bf059d) (ReplayFast.packedGroup 6 0x15ac18e4aab95562e6455649bd9272263c43e887f046e0af407a86390b660ec4270831d0ad60e1c21f8285166a22025afc9bd16bd2efe30b831e977b12440e94bbb91e229e44f8884502261fbc39685cf13ce281c38049d7877a238c4738919123a275c4dd854f044e0264515816e962b2c542724941950a20d44a084a293ab1ff42df89d491fb29e445f88fc95472a8c4ea4bb994f222fc0cf8a1f03812ede51c852500cd2ed648482ed01a12ece4c08a7f0dfd2ec630383eb0fde26ec3eb819108d52abe48f89d7155e09824dfc98114fe1eba4dac05713fe1b4a4cec99f133a07fc4da8aa5137d2ebe5848718975b0f4c16e4abb95761c225d5ca790d762e925d4c62b074d2e9e349852301dd2e9651b870915762572567c2d7159e25725d1c7730cc12e860ff854e973f052c36c87ba973b2604285810b0dfd2dc63b28b70973709c4435899093bf05043f54b2594fe260437f49e3850a2cac0db813b04a2008427a874d13c618e44ef8b249733266c4e5c369139609825cbc87b10ee2cfa5cac2eb05252e4e4bb813f16fd2e461dd8aa30a1d2bde57b8a4a971f27744344b8d803e149441a4b7194fe260420383a116e12cd63a4849b166a0dea596c38b165a0b025c5c2eb01392cd64cf8b34922f28cc3ad8544966b2cd448a89170c6e0984552898585f607fc12d4b35966a26125c4c3bd06be13ac36d89be96b323b44758b58970f189406f4b8583a6124449b823697070974004892097031cac21f4b7f930229fc37f4b7d96be0dec24d874896f714945b5487f931e2c2c43f4b79951e21c25bbc43b02e92ca61fc866096cf15f45b34b4b8bce2d2c30c843f01aa15ac181831d131a1384594823696eb2a743164b7389c21a0c0e84b3196621d225b8c41715ae142a5b7c7190cca11225b6c09906d226d42a74b6b94ca16c457e4b698c1a292a5b3c4ef15dd2d964ec843e96c70ef431b8b618db60d7a5afc42103fe096c17d8260969f0eac5a784d0969b2aac26883ab057a15ac1c3843f050a1cac5a6861892232a3c4884b0988c22c22583c161160d26e64dc8016956707e45594b2b9656085a585cb0b0a7126ee21089ba968f2d1c3a04b5d96962d6e401885b04c12d2e3958b4b0c312d664c683030e92098406a885b0c32200c2f34b5795be182c2488937046d2d5611b84910c152d4e3638b5187a6000a5a7c2610e920bec5984b4d933a0da4130874909d6179c1de885b10052d2e2f3874896931b8c1b54b478c6e244e36d8630922324444898004968b2a344ab4adf95be2aca5a1c2c90ad12cd648d899d133e0da431b8b350e9126f6210835f09d61b6c4de4b41877a26ee1af84eb0db626ea57eca3915f92cfe54385f095572aac1304b3d9556098259dc2590b7d26164c282609673103c1d84b218b662c8259bc21510192cd6552849b09d60dec1de85c09667179c30c4b3186f6126a56ecadd0f692cbe530874295ab28dc56a4b2d822201543c649c594f627124e1c80f1075271619d8611138a04044e14b2b90ca26e61238b0b825e2c2c4dc820c963f026c3718b1f0e6d2ca607a83b1164f16cc31c4b17962e1392592c5b3063a2c8e27083b09643081403249b785f626dc04c4b1f89c21e241d881210b662c6c102823300c92c7621d8596963720845248578963319443574b1780aa1c64088866508920e2a58ac38b02220152589c2eb026126164ce836913971d244da89cb09352b7e56f81f892af255c4c2898702e52c4606a87ac961f18a405784b310852c3633a843e961703f43a44afd80ce20d457e86089613144c583c819037e168c1ab8ab2960b2a8c1dd8629108612cc05787b50186182c2488937046e21ec41f4b03824201943c4836b0e6e1b8a580c43b02d92bfe4f88a79142e23f642288fd09692bf6347827295f72a1422284bf0c412be651b816695ef183408780ea95eb07cc579c71902f219943824af192460cba577c725118e0902576c44d127e0892575c88914e20a8c44dc13d115e07c24d9c9b30e42033444d83bb0c52210c25980af0f6a030c38c4ae98ffa10cc1dd8ae78c521c6442180c309661ed40574ae590ee1c6406187b5015e12cc4218629077627042648ae38a6a2b8649883e295bf210c25980af0f6a2b76061871895772aec4394adb951e08cc3ad8a3302392b661688acf02bd2b5e16b810f0ec12b5652c870895a7288c11f867d06412b462748708959f1e9c0be4acd859221ca565c68f0ffd2b260c48729101217f420b4ac785d60d62562c7a705ad2b0e21d845e95831a3c0ce4abf8bfa1d8440487a70e520b5c0c48a430a152af62b48abb8592004255cc2dd07a6002a55bc873156b0b2443449d38ffa1262559cab30e7205444e94ab3926a0572440c4d111012ac61b48261136a2abe12d82fa955b2a9431b4aab83fe096c17d837b09361d22554c3bd09d60da2553c1a301361b8c39b86251076203c21f84d113b60eac15e8387063a13841d885b30c7203d44778236954b212c2d549b5936a051a4dbc9b701212a8e37589d293a31d4c4e84aa181121fa254fc54b04a92a7634383b4953712040cb4a9985ee009a54bc8570b712a56217814e95271e7c27b4a91840e18f2547c36f013d2a363fb855a9517098c34e4a89879603da543c30900712a16412858095070a1c35c4a8187f604a253fc7770989)) (q (ReplayFast.packedGroup 6 0x28ac4e64b7b950a23c44cb8b7a974f29d45d34b3d953e2cf244dca711135245e53a891695232a442454c51951e0012627ca9705412a26544873a989b29d43f94c4b94e2111a624ca710f65311e5388510988b29c43814c4395261352620ca930f0530fe45386be987b29c43644c3b94f6124a61cca750d2530de54f841c986b2a3c1f94c3394be0622618ca9f0ca530be547811c985b2a5c2d04c2b952e1b3a614ca750695309e53a8080984b2a5c20b4c23952e2102610ca910e61307e5428318983b2a1441a4c1b950a06c260cca85008d305e53a85449107220c1d14c15953e211a4b2c9650145304e54f851698232a7c05a4c0f95261412606ca9710a9302e53a80ee98132a5c0ca4c07952e11fa602ca9705e9300e54f85a698032a143f04bff950a07aa5feca0d0dd92fee544837897f32a8418a4bf795421d625faca970b6d2fce54b802497e329c40f84bef950a137a5f6ca850c412fae478870097d329c43c54be794e210425f2ca7102792f8e492869097c32a2427c4bdf95121e825eeca3900cd2f6e54285ee972b29c40af49c1944627025c9c8a707ee29541aa813f17261afc5ca82be954b260455249bf92fe26fa5ecc8d511f9275e54789d6978f29e45e34b7f94aa2dfa5ceca7f17392d9e14d8b6695ff235457f4ad594f22b524e3ca7f138d2c6e5478b1a97af29d45e249e793e2279a578ca2515e126d654f89b4978729d45e14bd5951e1c3c503845095d723745754bd194aa2e4a5a6c8ed16992b9654788e311ce0b0c4f684509367260452a8aa495d304843c48736939b2a3c3d883af10e1270653f805303ea12ba4ecca7b0d352b4651b8a7903b22b4255acab50e0d21fe43f82bd0ad60e1c21f8285166a2762582c86917630b2431d4b5787ea1cdc2fa862495c314d45708877107d277e32886af064a277a553c02104a2267609d8b4f836e2cae59580a9057a2d3c12d899d07562a9c2684b0996121c624e7c2bd070d24c649885890e9124c63ec893095bf16644ddc08313c711ec5d7c4290ab227564ea8333175d276e09288819102276c55589e2954f2aac1424881966a276a498c2e50a12041c2cc808308f610a42ac89310e322c24183833293ab0c1c4ea887b107d275649b823696bf17045af83bc926324dc11b887b107d2d7643b883e96b32a7c1114b3d9456092c20e4aa594fe142a55dc68909d22aea5a7c8ed169d2aee53c8a3714e22aec3814bcd8a560b12465c8cb118e045402c89f111fa27f44f34aab923e247448c8aaa978329ec3bc49bd94ea07b25a5c8f113e227fc5a548f9953e107447c85a690fb24e443e8237137a03d448c891d0c722f044ec8bcd0c6e2a944768b3c97832f042d94b0781862c1a551ca9f140e27f44234957951a1c4c4ab4ba990462ea25e2c62314861f8a4edc8ef13b52df647488e3121611142014bd3904e13225dbc765176e1824347852504e625025c2c93512ee25d44bc88cf0e322e1404d86e30e6e189441d86a90f5a23bc4768bd302ba2df444e889f11422f1455183bd07762d645ae8629046e10fc421856b09660c7441f8907015e13843da83b1018616cc31c80f509861dcc49889330cca19841f18813089214d41c5811100aa13943c68259058227541e38a170932209c264856d11120b645dd4b7d970a026c37187370c4a20ec4768bd311e22df44cf8285101e220421f4b4b8e0227f40bb89e7084609225e9cbd30e3224945be899f16960a1455384c30cca11241c5811100aa2e1404d86e30e6e189441d880f087e2d741de89bb144a10840ff893502ba134433a83030a9e25dc4ba8979119e2b7c0ae8909144a25dc4ba8979119e06444e7888b107e233c4f8814316ae181c5d887ef039e1f5c0684b5796ae0e3412e85371609273e2b689cf13820eec3c682c1142e00d44e68a17115a23f24e6c8bf139a19bc48181c10ec6044c12e87ef071a181c5ab4adf8cc21dcc56f8ae91366030c16089d113e22b94583856d11122f4447e8763022609743f7838d0c0e2d5a5e9c877107d2f465058a1f1422287404c81790c9e0934532826f01ca1674152857f0446124c5c58164939b22fc3eb89cd15c71fbc30388cc938327042648ae2915b1d8c1f3825d06c207a435581bd00a622c445688a2979f12dc1f349cd8a6e09741c689cc960b034447b846a96972e1404d86e30e6e189441d86a90f5a1d2413088ef0e3224d44bb897512f2233c44e889f11422f1455183bd10b6200c0ae8b4b0776130c3148665108611244988933107e12cc1c583e3102627c405781110a6a1ed402a80c309ca1e343b98259058219844ea8a230932209c264856d11122bfc3b1811304ba1fbc1c6860716af273448588cc970b272449a815d12ee1c645848b850cc225d45ab82c1142e2c144bc88cf110624dc41f823710ee12443058ae5018615b43da8889015e12cc421862907762f3c5e8850f06aa2f4c3b183e704ba0d84215804f0d9207c43ce836c97a7233c47e4bd1942e288c4bb88cf17a220fc4448a1712f2233c45c86c9009e0d841f388fc97a312bc355836107ce23f25e7c3a515452f364ec88ed17312f2e354883a9793189439b4bc7917e07024dbc9b704c12f1648c891d13752f0e1e289fd0aa9276e26883ab057a02a40db813b04a2008427a874d0d3218e411b85b313b62f061d8843f09c2) (ReplayFast.packedGroup 6 0x35c65948b6e92cb27d4164820f12c935be49a895917212cd62b588eb16162c3459a84d09adb07643bd8ae117a535ae5a48bc912be270a6b4c88910c6226a6b3c9dd1a092c6e23287650466306c58d869516892c0e4ac8b9093ab27540068445160527964f289d49acb2d4c4de4d6396b62cca6b0cae9169130162978c049abf28646054cef942e33ba6aecbeb00ee2b8a6adc9531a2935664858c689aaf25d46aaca5b15d9354e4bc8a5b15a1354643c883e95bf257c56f4d4f8e8e344a6a6c81f121e15841ff8c7313fe33d26a5c88d13da317243fc56b10fe2aac5b24d4985da31ca5c4c4211711263e4c78d4791d62eba6a2cadd161d350e59988eb1621308634a8c209a832ccc691cd23123e2d6a69fc935113a34e266dcae112b2336a69eca6d00c611946174d3b91c6239460485e1180d34e64e88959167534de47488e31216100a69ac89d12b224d45c84d33926e2d52698ca31182d34be49b893519052c5e2618b169a4f22744e88b3b126e2c545938d269a5b247448c8d2b97422db44cd8aac99bb2ca45b78b15113a274c66e8b0f15ba2e8c43e8d2992b22cea5e9c93317a5277e5e6868b13be2c5443e8d2789862dba5d5ca3112fa254c56a8bab0bba133468a4cdd93a622744ac8cdc9a4b294c6724ab799ca2adc5d94d23923a24642108b40913f227444f8bd313a624d459d4ac9914a297c5644afd91e22a1457e4abf94fe260455f4ba592fa29e45d24bb7932e23c45db4b6b950a23c45b54bab92fa29645d54ba992162ea2690c8c10c2e145440d4d1f93ea12dc2f5858c965f248c08787f1165d2ff608782f917f9347646080ab02c6206a68dc8c10fce1edc40d4c33914a11641228c329a330bac1be896497d723042a9838d103527ce4f984bd0b9e2faa68bc9230d1e0efc5974d15914a1a3c3948c329a2727cc0b48bea9a23230410f881a9a1f248c0498b2e9a1b248c2a88b2e9a1713f44b24d09914a11bc6194d07914a19cc6194d05914a034c6194d03914a0ea46194bc594ea184c1fb8bc4967b288459e4b7d8c5622345be4ad992fa29e452d8951146e29c42c183e90e6a2b641124b9f946e29e41fe8b9e9a0322fc53c832699ff22fc53c85fe99fb22fc53c884495a7236c53f8ad2910f221c537836c967f23a459f4cfb94fa022a67cca7d06a5224653988910cb533de5118a7f0bf533d65118a7f00a533ce5118a7f064133c645f8a79108933be45f8a79096933b65118a7f0379261e5118a7f095d2a36546898708a933ae53f8981088533a653f89810f5d339e53e81ba99cb28dc53c870895f329e457c4aed94f228dc576498994f228dc1124a8794f228dc226498393062a1c4c4864a972f23a45cb4bdd91e2043c3b88bdc99c723c41e984c117b93386478868f0c122f7266fc8f102462f724edc71902f2276c29585d6960f1c645838178979b1c644ed8bcc96330b0458c832508312ace1608ab3015e12ca59dc15d1676143a5c8cb9102b9277e4ef815c977b057412c82ae926305741dd8432922709841b480990c6e244c49880e7086d24c63518930930b261413049cf84c20ac41364b0b86060a1458589ce975f0c0c01b8b0b0b952c36586830296232c4418149bb850a0fd44dd880f009926e6142803713720e1a5a7c2850756273a4e1c9c305092b7e56f82770509278e4f181ef02412ce60908b4f167126764ce854703a12e1e0e88b87175d2a9e11b8065154e1e6c07a4b09846e19845de8b08964f08dc59380f499bb143c07085be99b700ac2874cd986d20264275868c968f2d1c1b44b61813218dc5b0868c97432e8404c4b2b965612a41fa4cd78bea0fd25a4c06516922752599cb330e9133563a4804100f1334e01b83ab0b95220601b872b0df52ca64408b28919b185c25d88cc93cf185c1d689e699a3185c3534ccf8c2e0cfa666c617007d332e30b88369993185c3584a09896e0b845044cc7896e035c4f34cc5896e070a661c4b71059330625b8594997f12dc10149a1821e1ad44d04991821e11744c84b69821e2da265ec10f0ac532ee1e9817b132125ce1e980e912e5220e1e987d3110532e61e986f6996f0f4c14a4cb587a60dd2659c2c905b62642525c2c900d2292a658c2c90de532be055811b1199228e05586c5114532b6055824913cd32ae0558814995302ac2b84ca7815606e2490c7e70e2a2482652c7e70ed62332651c7e703bd32863f3856e993f1f9c13e4c3f88b2179461f4c9d85d612e44d04c9b85d60a4c61f4c9985d619ac4414c9785d602ea64ac2eb07c1324e2a981e9114532462a984e2991f154c1984c8d8aa610aa645c4bd09ba228a578c4bd039a2bc2644c4bd0e5a279a643c4bd0cb12b86327837107a1274632787fd13a12f4e409856d17a62b82642c68f0ed22682641c68f001e2642640c68f0f9a292a63fc68f091225ca63ec68f072d31ee347815897c70d945f14c798d6e2bc263bc76d15e131d608f8af098e7177c5784c71817a2482637c457124131b60e588cc98d70cb44664c6987d62332633c7871145319609b88a298c7102c4514c618cee279a62fc47113cd317602c89e698b704644d04c598506268262bc3f11341315638d899098a70cdc5254b4b83161eb257bc6e301352ace4218ab2951f2a3c57b811c97772d2c5dd4b71952e2dc25c6ca8517192bee0cd8afa939b))) (q (q (ReplayFast.packedGroup 6 0x2b745874e598d4a308a72bc3a5130d27964f189e51b81395652a8953088a00346b589e313ca04ac6e04dff9bfe27245aa4d4590f62d546a28e4d1aa221ec5aa8e5515ba2c3a535c88d13e221dc1218d690bee346c6524ce5888a279a72ac87b16aa394466d895f172237dc23484e912ea39544e189e9111a20f40278c89197e2a04222800d142635ac4f18b0707fa1f4451a8a4f19ca177463e8ac1190a29ac7294e5591ba35f262dcacd18b535f64ba84e908d227a443d8b55111a27c47248d8b187a35a46b5846d14de22e445a8c6113ce35f42788b09142631345438b0713f20b2c0f98ca5162623040f04e53985e30d426d8b449ca337e4727c8d5143a27a444684691c9e28742fb8c9f17b1393e61e8e37116a279c2788c4c9c9b21ec5aa8dfe9c97090c644496b87ee25e4028835514b227842748ad112d60b2c5898c9b135e134a724c88b03f6226a723c0e307922fa2721ca3112fe390c7224e3b94a238ea722ca551739390e4a9800b0b9a2eb468a84cd12b9390661e88b9130d38fe4a189bc9b831f446e04e3d8fa2040c6e04e3b8afe26f271cc9470fb5255e4368ac10baa325c61a8957185d38de46a8d689c6b2c4c1654e3394a62bb251dca0119112b9633c8ae495eb25dc52a8af315ea370c703c86913ba2ec46148a3b1c0d2d8648f8b61139d2c7e4f68b1e947b1b1c6134a8d965a308652c897509d233945a886c71a6137c66f8811311f9308e4a986691b8130fe2748ce499b30fdc5e88b8f17ad37065188dc11a092d86210891d12322d844cd8cd89c4b25e47124e3192be270c44e8b6f162a34a2543c4e9150d36ee4f48bb31b76173458f89139c3e2ba258fc2c315ca2586656805e98732bdc5e4831d16462c8461c831d16462c8457b8bc91526258466b8b1f031e17346748345080e244a61ccc3910ce335c20489618342125c4b04d299a52274a4b0c9611c6230fc19187c50c3a308c6108465151927662038d0e9bd728744ad8e1f113e2ba44448dea9c5f0d544bb8bb310d22ec415f85cd1a6a2c3c57b8bc9179635044408e3119ae2c7c61c8a7310ce2bcc71789d91332101c1d08a3d1a2d38c60d0849719352c7e5498ac118fa2bdc5e4831d19ae2d1436e8ae908ca2c7a717c355060a326c1e78c849c5b254c4bb8bb310d22ec42e68d35161e247c5e58b4b1a82220433487651a2a28ec66a89cf1c5a2a4c2048c3919ae29cc43389d915e536ee4a98bc917961f7433c888115d219a45928a351b7538b64a9891d123219a45b88daf068a2d1a715ccdb12be270a543ca53150d32664248c98957b2af460d4e2990a22bb4713cb0119bd2e963348ba4950f2a1c6924dc599ca2a1e1338a86974b25745d28dc510d92c6e18b8b1a9c4b07645298aba9c4728745ec4e21985e1c4c61a4a13942611046264e1f92a628d43e88d149c3b1c8c2208d7d943235f44c34e1b98321a544dd4e179c2e311270cc9511c26385e5d68a5500162eca70acaa900362e82709c3e912b938464cb852517b9383e23c8949183138364e48b551c1724d46a2cd4513a138265eb8949183524f649e8c28912b22544e48b551bf1220e07881f71105381e2bf89d89be327b46f84e0592ee29540f9857f1766380e5c789bc9c03254c518897714aa13a46fd85dd159a2d4468a8869067a2e7462b4a9792a619a43b28a969bff274c6a2cd45126137f64ba877b09d22b526fdc77b15a937e65738b909bef2b745594df5858631726f9ca33035e305a6f8c2c3191137be0a48b6293b30a944ec4c1d822a31746788a81153230726f5c9ed1bd537b66158269185924465af822712222de451589b69933097c64c4deb8586322408988fc9bd3261c2f08cec93c3184c4bc8a5915752f163098bc513c231126a8cd5117a5336e5738d3493bf277c44e8cda95930cf468a4d4b801a352a54bca970d4a28c45644de78f6211cc6004de594aa2f445c789169bc7331461b4acf92fe26cc1448ace9bc31584513884d15e1377e2ab8bba9bbb2ba457b4ddb944a31a26e1ca4d1b85376646b809719e1375e68a85dc9bab10941768b829ba70d142038b889ba334541394dcf945e2bc26c9cb5f1b262ac26e6cd1b1949372e4878c78968310840c886e116812eae35d8baa9b93108446d8cf5138206445a04dc783221b845c14dc5948634526e1c1f3176536464c2853f09ae36426e0c9dd1a6136fe5318d169b7b30cc1e04dbb958a341a6dcc561121e21346dc4db79b6e26126dcca2718e536ce5138db29b6f09340f18d909b6b28ac485837f1b6716bc6394db1812e11aa6d7cabf184936a66d489849b5b2ddc6198a43154936ae4bb8aa49b530d142038d909b4f222c0fd8bf09b4b294c5524da387ae2de26d0c8e511c63022582cb051875367e4f48d9d911a36026cdc9fd18b9366621282ed0e6634aa6cbc90b074d36561bf8d93945e31ca6c8cd8d1561363e5b68ba11b1b245455648bd955a2aa2569c67d15a622f45f94d8b9116226a6c4cd17089630426c3c00d1a9536164f48d80956b2ef45b78b1496b325dc52b873f0a7e2d6455a8d749b07235c1b3846a9b03111462e4d1993ea34624c6cd1510da31126a1c98d1a8535fe4758b0c9afb313465f86aa9af707f45434d79932e018c6714b9991da2e642684aab955613426bbc8d711b635c45964d75882633aa6b9c791150d) (ReplayFast.packedGroup 6 0x367c6b58bb31aa2253c26383e912f21a245ca886d1c3e352c4f14d3d943227a40e288d31abe2a4c60e4bb393d22f2457b887b16aa22343018d8713c6317472888631c3e37dc2ee8975150e2c2426588d917e137fe6ff883e95732ae45d94ab792f207642748a53156d37fe2b5831d164621ec59384c31bfe34f457b8bc917962d2c71588ed12a22b6444e8919123a2dbc66a8b15139e2cec4bc8689168e0cf45fc891d12322bdc5e48bcb169633544e78b47067a2664344897914be34d44a8888d13e227a46d0827f189221b40088ac31c3e34545668ae91486291c524800d15a231fc6878b2d1182101c5d18cc71446234c4858c6c9b4327a448e891915ee2f245e58b4b19aa273c5a3833d1a822c8c4408da113d21a244bc8d3512a22bdc4468b231c4a2cb465e833d12a2131c709898d02fa290c51a8ac5154a2ba455084d71cba2d843eb890b11ae139c6d84cbd964211141ad8cad0bc634da6d0cba3143204b46d08cbd164233943ee8b6897f327443098a3113192b6669e8af71792257c4e14d83921618ac6c148c79912231a65ec91d1232247c5a58cd5139e2d1c4cc8d4111021a244bc8d3512a2131c5ca85d510da00440be8ac3159a32f45398b2d15b22b445228bf91a1d29ce50c89e9169633544698bbb18163134549807b14e62d8464c8b7b1a5d25c65ca8ca180222b0c5668af902963282672c9e9111a33925ddca1d0f2e327c47e4da193d2223454583e9164211143ee8cad010e36825b4c4f1181534f66ff8d3d0c2625444af8a3112f21a244c68c45067a32742ea4d3d90f638346ff8b5512be34f44a88e251bee25e446b8b689a7b2c246ff887b16aa1a244bc895112be34f46fb81d91576311452185d5131a0cf464e4d3d91a62da26f8ca491a292da650e89e919b6223456e8b0f1722386c6b584451912044c47e4d639ac62202619c90b09ce03426b3ca31115219a46b34cb394a632ca683cacd00222c463448b949bbf05145278dc49c37131c50e894f13d2270c1f48e1310da004470f8b4313c63974089863519e22e9c54c8a930dba386a6ffc8a51bfd3706663804e918f044c47e48a982561a945eb4e23928e250c0f04dff907e37fc57b8bc91c5615ac18e8b2310f62c9c2618e311aa2388c454889d1a6a35045b78b151676231c4e88a3112a637044a984c316de34d444e8b15167627445188b0f115204ac7298b2d09d225d456a85dd18b60cf468a4dc1964237040fd89531462256c52f8bc91796350448f891d123222345a588d51bbe37e45888bf1147233544e78b47067a29a468a8d07186634142e683c116d22e8c50b83ff1be2220469e8ae89b832cb43bd84e912ea2b542ee8c5b067a3452711cdff15ee2f244af89c29a7b06bc69e4b6994aa25dc6e1896516d1394e09589531462130c4468bc9179623546fc8e531c4604ac4a98a3114aa38145798a1115b63702711cba31c462a2c3c780e308da22045b986a50cd203c468a8273183630642928a9917762c42711ca1711aa2f245e5888d17e22b6c1ff8ae9110236f45228e5895b739740898bd89bf3235444688770b3617dc41e8beb193e37e464489fd17b137e664f888d13e2090c6fc8ca497bb2c7c5744dc195d21d6c6e04e5397922f2c00682d915d22c445368dbc918f2bdc5e48bcb0ad60c74591887b164e130c5b78d411a6a247c48e891911d2238c44e88a9111a38ac4f48953118e27a457b8bc90ad60c74591887b164e38ac5e58e5313d2223457b8bc9179620f45ee8e5d1912233c46a88d915d22a0416c8b2d17462c445438a6d132e2b6a729ce5313d222345e48bcb11aa30f43be88811c46132c4b88ba29c4727a464481131c45394e5968c8d12ea27a454382cb193a237461e877d1ca62202463cb2103f611146448cc713ce20f4415851d08062b9446388d1121a2ba461e8b11146a1f44265877d14da30cc6848ba31102276464e4c8d9746132c46c8c3d911a21d461e8bf101c6218c4438c8d18bd2b6e00f8e269ca725ec5298407173e002c552497197922f2c540800d05b22ba45888a35062e03245368c2f078203ac61989a112e2101c5974bdd93d2223457b8bc917962d2c59185f7107a327c72e8c8915d22a0422282d9146a2c845888a6d1a8a335459689cf003e2d1c037899517ba14840758e529a8b287447e4dff9bfe20fc6a88d45107e21ec5aa8cdb12be27946b58adb1c0237dc46a8921088a22342fb883d193e32244fe8bd8924339245c88add161d2b6e72d8b089bf327e447e4ca1803e31525f4c78f17d12e7e5a88b9f15da007c65d4cb39766002c4348b51173e2bb400f8cb29cb7396c46c8a23088a07ec66d888d13e221dc5f8859b0bee20f46508c8913fa346c4e08ca5121e23b45c14ddf888a22344868dde93cb20fc43d8b5512be336c4e1888d13ca291452a8b091b7a278c00689ed18be336c43c88771bf20e9464949e5907e21ec5aa895f13ca2c2472d8df89b7b254c51887d11b7a2b6a6fcc8d91446336c44689f110ee37e4511888d13e221dc2cd85f7107a32845f58ae3121e090c64489fd138223b44904df997e230f4431846d119a37e44c389fd1b9a31826fcc8b91bf12336086827b17d623324f2c12b150a336c4e189e51cba044c0958a311c0238146fb8b0714222f624f2c95313c93976446800d13da322272dc3a51722)) (q (ReplayFast.packedGroup 6 0x7ec446889d11aa37e45f28afb13fa221c5be4c21965a1dec4ba84e9184237ec54985dd163e244a722c9771c8935ae7288dff0ad60c74591899f138620fc43d8b27098638c46a8889d1c5635ac6ff899f1ca2270c2b5831d164620fc43d8b2709862dbc69a8e311aa238ac5aa8af7111a104c4bb8dbb09862dbc4bb841312a627a453a8b1515ee227444b8bcb063a2c8c46a8df9143a2eec61e877d191a273c1a2866919d217346f58d151642290c7164dbb965a294c6dd8413196536ee5908d851a8236ea6b5cba311b23792728c9591ca138e606d846a937f25dc02883550baa05f45898ac5137e26ac4d48e391935383656e8ab293c7253c4f04b059b8629345824b6b8ace2daa5d9c9dd1c75394641f8bc915ee21ec5aa8e4d1ca235444a78cdb111a2ecc6a589e3146a1f443448979139a38346c28d6b098e31546fb84e912e127364a7861313192ece41f8bc915ee21ec5aa8e4d1ca235444a78bb31bfe2f2457b883f1c9a39446a8887b12f21a244a789cd107e2f2462a8b49088a37fc57b8e4d1ca2354443d8895111a27a46728a1d191213c407d8113053a379c46988fc9bcf28745e48af71612386c4f18679174e302c2c2835b091e379a4e6ce0d0c2628c4721898d16121f444698a1713c6397408988fc976737dc5d98bc9129e2bdc43d8b550d1225e40ec84e912e22d244a58b090842336c56f89e919ca13c428e8abb188a290c52d886d1a2a387c54a866913c6273433c8ba11ac6357a5d9c9e11c19358e0968d629297253c7124e1b882625e4344894f146a1f4470f898d080a173449f87db135233a262acdff17922bdc41f8e4d1ca2354443d89790d12253c26383e9172a21b4008817d158627745a18c551bfe2f2457b883f1c9a39446a8887b16aa25e466d899f143a386c4bc84c70d12253c1f48b9502fa2b140088b430baa2c4c4368413173a387c6748a4313c626a468a8e5d0fb60a340898a7712962ecc6804e1b9612234c56e8b0f1c362e4262ace0d1462390c68a8dbd16120a344f188d3142e39740898cf115322f6c4a4825f137a31545228e109ca320fc6ff8bc915ee21ec5aa8e511c1a35f45a48da71cb62c226d3c1fb111a267c70089771bee391446a85cd1c3e278c4f68e5d107a392457d8be49ca320fc5e48d7d1692111457b8dff10f62d54446887910ee22544f48ce5191220f47288df71b4e13a427881fb19b6104c4bb8a5318ca336c4cf846914262f9c5838a6f079222d45c38bc30df20ba43ed89bb0d8202343a58bb11875369e58488d90996369a5c7c97714aa245c5c78e449afb2f2457b88951afa27947064d7d97922bdc41f887b16aa35f456e8b0e9afb2e4441f89e917922bdc6ff887b16aa336c4468e4f1bee35f44ba84e908d2104c5438a531c060b2c5668a6f128607dc5c58869170e33ac4d380e318762f9c583804f197e284a6becb09144623645358dc11af9380e4ba84e908262a1c52982cb159a2c4c43487db135233aa6ffc9591bfd29ce4468cad0bc634da440c8811a46045447e4d3d911a34f45394b7f827e2dfc52a8e029c9729a46704de5944622344f8887713d237942cd85f7107a2fac7258ca495ff2204691811515fd2b6e3c783ff17e131f650b8df915ee2f245e5888d114e2c8c61e83ff139e22a459081fb15f62f92454c3f7025622a43638139166e31f45608b1b15b62ba26f2c9e9099630f257dc445111a32242478afa97a32f4443489dd14aa0fdc446812b1bca33644de8ae9152627bc006896092c727a44b18af71792270c5e5888d114e15ac18e8b231bf228745dd8c3d0efa273c4638a1d13d2258c57b8bc9138615ac18e8b2310f62c9c2618c5b123d231e5908445118d247e3b28a8512ee04fc1aa8d35161e247c48e891912c638bc52b8a4d18722bca4e7c8811a46045447e48878622327c47e496192c22f5255bc13f156d220659988809ac723b46b14afb90ea0a743728afb110d23ee4f48c5c97ff23ec5ff4dff9bfe20fa70cc97f1c3132ce4bd8cb297672a645ed4ab992fe293455c895c9bff15ac18e8b2310f62c9c2618dff176638ac7188b55139e2fe46a8895f12a2184c57b888d044e15ac18e8b231386239c4718a3112f21a24622898d0022133414687d113ba2d0c574800d13da2f546c08a931c122c825fcc9cf10f62ecc7158b550ad60c745918b27098637fc5fc895f0ef628c44a984e912ea2b2456a4bf98ad62fe457b888d07220c7459188e311d234d45b78b2d1a962ba46de8b2103f61114465840297f3257c4e14dbd9c3e04e40958dbd148a245a4e7cbb30ad60c74591887b164e38ac5aa8dff139e2d1e2b5831d168e254457b887b1646349c6cf8b2112f2131c7098d4b122621b25a3c95f138525c61f48970939f130c7188e2b0ad60c746a88c8d12be270a646caf7098621ec3018b23113a34d46938b6f13d2367c6c38b2115d2387c2ee8c5b165a0ff44ba84e91a4a323262dc11511aa351272ac8510f32320a56cc8e311ce2a4c3ad8bd515d12ece5e48af712be2ecc7068a3115b2253c30989790d1231144c68bad067a315a56ccbc915ee21ec5aa8bb31c1a28c4726895f1bfe35444a98ad919b6257c44681151caa38046fb88d518ba27f447e4ad996122b646fb897509d237ec564c5dd1592316a56cc11515fd2ece5e48af710f62d5466d8e4d1bfe) (q (ReplayFast.packedGroup 6 0x112c6098c1104de1b0c4e88931165a35cc6bd8b74927b28c449e8d30992f24c44e98d50919304546918b5d0ec62d94649495f822a23b469187631706243c5ae8b5b195229fc5b2895f00ee2d0446489bf93fe31e24afc11511da348c3b18b83121e2f3c5ae8d110226288c46d8ae313e220fa4c1ca5d14b62744596893092ab04545ae8d2319921c8c3ea8b6518c9371e5ae811511a62f3c6888113144622fc4858ae311da348c50b876314fe2d946e388c89aff2cc46bf48e193362d8c5ad4acb923236e45af8bca91d3238c4748402917b246448e88bc9623131c5884c7b98f62b2c68fc94d0d41342e47288e3180d34b64db8d2d1795262e6ff898b161a2c2c5578b30915b149467148c9919223144564daf914a36ba582c97703e62c1255dc1d912f22aea6a6c8d908ea35324fac9f51a15224e4498d1e967f238459f496592aa25924a6c94d13052cc659884d09c1f0bc4707498d929e2632569c23f15a52afe4528abe974b09fc5d249cd946227326b3c9531acd391e4458e469c2f25fc70b4e0192be380270ec1991c39384e4a88e129a4f25fc5524d338afa34ca5a5c3671a9d38ae46e8e2a9c63132c7184e1985123862543c975150d35ce4ba8d72978b287447e4d4992123522568c97d15a1372e1bf8dca9b4b25ec6d248fb911223ea6e1c9771b8534964bd8d249ab728c419e8d5a939723b46f289cb09a137fe49b8dfe9af725d45278d7a92d736b46874b19943633b2615c26f1855376e3a88aac97a7050c2354b4f92be2d3c5e98b991bb62d7a5e5c95f17a52aae4cb8b349373257c2b589b91556334a585c95f1615348e6918bca979b2f3458c49a192be268262bc95f18ad31664af8c58993b257c64e4c8592be32126f2c95f169d2d6e5ad8bca9b0322346c04d6b942e234c6784dd9943e3762718c8d91112180c47d886317e1270e2928ce09af329b46bc4e2994b629947144e2b91120a8c5f84db3921236ca675c1f319d5366e08a8d9b17b139467288c10975333fc4818ba89a6713bc66dc26b1369344e0798d1292bb0f5c59c4da393da0034515872f1b4524ee46b80350cdd3126624893b12b9353e46b8cf09453241c5148d4e95bf15345e4c59315dd2e0652b858b15492cce53285ed1af2176c6084d7592ee35d26a1c9d318322c3c4984bd3969e2cc42684ab7972224c44e98b65156e2f4a44cc8991262274c4a58bd297972f2c6a18dff16662e025e5cbcb17922bdc56f88ef1a66336a5b2c879107d24e6598893916ca37fa728cce10895306656e8ba313922c9a60fcc1f0ede30624cfc751189d27ae44789eb1b0137be6df85fd184936564878d949c2b108470a8ba1133637ba6e5ca2f1b952e964a7897d174937fe49a8dfe94d7207c30188d9144622345358d9b1c8323641d28e409bff15ac18e8b231bfe267c7288bcb1c56270c69a883f10f62c9c5aa84c315ee38c45b78b151ad637946a883b912a201444bc896b0ad60c745918dff133e39444e1883f13d221ec7158b55111a2f142b5831d164637fc4cf8e51138620fc43d8b27098638c46f28d5112a22dbc69a8d6b077238ac5aa8af71796131c1f48b4b1a4e17544368011137e2cb464b8ac116862e8c4698a171a8a2ba458d89cf025a34f25e2cb21088a331c4158b7c92d734fc1fb861312d62f1470b8c45165a2a4c5d185d51626326c1e787fb135e2dcc3ed8a77142e234c6778881193e120c2a48d3a9a7b28644698d3d139d2d2e4a883e9189537966ff8d6b133e39444e1856b063a2c8c41f887b164e130c5b78d3500a22c541aa8e2b16aa22745e58de51bfe35ac4cf8e51138615ac18e8b23107e21ec59384c316de34d40288b1506aa38ac5aa8af7111a238c44e88e712ee2d2c59688d51bf2258c69f83f71c8a2e4c5e8800b135e2c8465b81fb0fb62f9449f8afb13de2dfa6f2cba311b2379469f83f719aa23645118af7111a27c45918df918fa2b6c44288a1142e22a457f48a1964207ec4504cd5965a13a44ba8dfb05962c4c64d89af0fb538d671a87da92c7394441f887b1ad638ac5aa88d512c52d2e6b58dff133e39444e1856b063a2c8c41f887b164e130c5b78b151c562d5457b888d17962d2c66a86cb1966294c4bd8b21173a07ec00585cd10d22d444ee8aed153239546c28d3f07ee1dec4de8bd714662a4c5ee4d85888a22344f48d8519122d8414e834318012286450890b1a6e0a441888beb1949349e4be868909d232846224d6b9ca215ac18e8b231bfe267c4e1883f10f62c9c2618b6f1c562d5457b8d351ad61a244bc8d271ad637fc4cf8e51138615ac18e8b23107e21ec59384c316de34d44bc8689129e38ac5aa8af719ca27a453a899f138625e4344894f15ee38ac2b5831d16462d1c53989e9111a2f2c5a58cd511c6239c18e8e1b15d200344f3851d17aa314454986dd0496283466b8b5916c129ce5d188d31a8a2ba451a87d11c3e263443684c718922c84545844514e5339659681d909d231144b8886d1642387c6728ae90a3a2b92693cd270c2628c472189e3139a2e8c59687d111a6285c5748e5d022623f26a2ce5d022635126b5ce510ad60c745918dff133e270c41f887b164e130c7188b6f1c562d5457b888d1a6a35446b58d271842130c5b78d35111a2c3c0958dbd15d200344f68d4b13ce350428e8e5315b22a32610cb211842) (ReplayFast.packedGroup 6 0x1084554890f1199377e4ba8dde96b723b45ad4d4591da351244cc899156d222e4458be8962f1f446814c3580c630d25a9cb531a6121fe0318ce0985b30b467a4b7794ba040c6084c2d916233b26f6c33d19dd31f63448c449b1723543c78d8a99d725dc6754dad911619b45f44e078afe07cc7038dc29acb15fc3bd81451aca349271fc6131462253c4bf8aa5001621a45d689dd1c7e3112696cde5169a2e645b38aac975f23b46968bae99d3104c4bb8ce895b72c8c18e8b0b15b629a44ca8407047a343c4bb89531b592b6e56d8c7d16460c746c689cb034e0d144bb8ded019230b41f2841316ee33a26f6cb23063a2ce46f6889d153e2ebc477887f13ae0ebc1258aa7162e34e256dcb23063a23b463e88c90e1624645e58da9121216bc6d9857d030e11ac5e488cf133a1b446d7c66912a636ba6f6c9b3158a1d846f64c7d96460c745d788c915261b0c0f38b3913ae23b45e589b71b6a2ce4591831d15262ebc4eb8de5173231f247cca1b003623e263ec8c9059a36344768923175e275c5e58b4d136e34cc55649d793ae27b441f4cd591da23245e589cb1b6a26da5bfca690742345a5d4c8d7091e1c2c08a8ba895f7078c1268d8c97cb37945a68b9915592f4620f842515dd36365d788ed117a2f2c4e58d8d13092c2e5858d7e92c716c45858d7e9caf283c0cc8e569baf254c3348dd69bf319a44a9883f10f62c8c5938d15027237e457b8ae9035e24f452c8a55174638326fcc83f10f62c245aa8e011c1931365a88aec92732d7c47788c9063a2c8c59384c316de24e41fe84c7192d322e1808c009bff27a44468445191122ae0318e149bc3243c6f04c438f2a2d945ae8d23188601ec1948cc511561a144528dff19161af46024c438f2a336a4eaca651afd373e1bf8dce9853002c5a88a57163625ec5764ddd91de232418e8e0d16aa387c6ee4dc9944e2bc2508ca0b11920c7459188ef142228746e48b2116aa20fc5848b071c1615fc1378c29053e2b146e14c29911a27f450588c9063a30a451989d5191137265318aa111de232418e8b23164e37241ed8c11000e2c746218ba3127a382a621c00716ee25dc55249af91920c7459188ef135d35861ed85ed1ac126be4d78b1b16422acc5aa8adc916f22cc5f9839f116e313462148b397ea22cc6034c3192fe2a924d3cc11134e30c267ec23d1a19332e4bc8cca92bf257c50b803519f92e5e12b898c971323b45ad824d03c62e2264bcb2d192d332e3098689129e3112666ca571ae93346180842111da2d6c69d88e11552243c2228cd1199a332c4468b97088a0c046678ccb17da10844768b5b1a7623845548927060224045774b9788062e5c25f8bec979316bc5e44d3b8c5613bc180826b16ce01d42678cc5154620fc44684451959327e47788c9063a2c8c5938b5f12722e8c6a18e0b1aa229644a88aba91032d446924dff96be24e4606852f160522ae5ae8d23019e22aa49bc8c9063a2c8c52b8a5b18322aca455c073192526be5af89ae9c57329c4468b5d1a4639247158c93115632b2650c937194125c649b89709a8724dc6a14c19926e306272ac9371ca9393649b8e4c973f24dc5cf4cd399a637fa593c937164d2e6e49b8b9a990724dc6414991926e2642586cb0d1bfd2a9e49b8aa696ab24dc5aa4b09926e2c22617ca331af2018c3a28c2e99df266468b4dd391da374c5ad498d946a03244c649af8b6235fa611c3db025629746114c778e5e300a6f1c9090afa378c63b4dfb93a6354434489d313a227346a84dd79462375c6fd4c9b87fa2be269ec7c719c1392e4cc85251c95273e1ed8bb699b701ec66d492b91da2d6c29f84d71711270e4cb8a6513852c6e5af88511afd38564cb8a6d19bd33265af8dc7803e35fa6b5c95f1ad5255641f860311f623746b448c996be348c5e5498f80162eb46244cbb8ec6044c4b7cbeb15c52ebe4768b5a9b932a8454c899b0e6a0f742d88d7f11da26145568929084a1b846e48d47175e02cc4b74baf926e35fc585831d16462d7c385890b18322acc46b83a7151626641d08dbf0bfa30926a3cd471bfd37262d88d7f16160c745918b5f0e161cd454c8dc909e616c41ee8a63175e37fc49b84cd0efe1d94686898f19752c2e55788eb16152ebe6ff88eb175e25be11e8a63184a0f942fe8b771a2e25bc5c04dc9926e242c60c8ab311ae0e9c0a18d51126a350a6bfcd7f1bfd246e48d89251a8b2e245ad48a399e624b451188a304f62d74667890b01a21c9c46689f1107d228e49683b7144627044fd891d16ba242c4528b651146319463184cf1a4203443938ca49a2321e443b891d047e07746314c6d9a2231b24afca23022a044c5e786ab11da2d6c5ae895f1a22351446d8b411216372467989fb076e2b8c44788c89a8b351454c8bcf022a257c4768b5b00ea236c5a0890b053619ba6a2c9371bfe04545af8b311a8a334c4aa8bcf16ba34444768b5b12be24945c48d2317960c7459188ef164e130c5b78dc7127233243b386ab0842044c5118d731c2a2e8450d8b1b111e236c4858ced15c624ac502857d18292c6e6ff8937022a10845af88ed16b624e46e38d2317960c7459188ef164e130c5b7895f124a2e244aa8b311a8a334c6b98ba1143638545e786ab119222c446d8cec9a8b08fc0ee88c89ae7260c531899903c60e846df85dd0dae))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c6c48dff107d362649a88ed084234ec5d08b5f1216208c315846b1b1224dc48d8999124a26b447788c9063a2c8c59384c316de2cc46b98935084234ec5d0890b104618ac2358dd514ae14dc26789ad11de232418e8b23164e130c5b78b65199e2c6c596883f1262111471589d313a238fc6a84ccf884234ec5d0890b104618ac2358dd514ae246c4cc8ccf04a62d7429b89ad16ca348c60284211a762e845af890b104618ac2358dd514ae246c531899916ba14dc5f58ccf0fae26b45988b651a4620fc2228ae31406237c4f98c65161a14bc458829b17c62a7460985db089632cc6714c05980a22946494d7399a60e846b98dbf163617345598dab183131d65c18a2515c620fa6c4cbe9107d3016531852f180a2fcc5498a951b112b8e48589f1111a2b8a476c93516be18ac411890b11de232418e8b23164e130c5b78b31084229fc51188db08d614dc3eb84cf199e23b44b78c751216208c31588db08d6133c6558075198a14dc6488d231a76286c58c8b83185a33ec5138377182931d65d08b1b18ea32ac5ae8beb11b6288c4858b651a4627fc485888f09fe32bc5028af093ff319461689ff13f6357263acaa9133631d46ff883e98eb37546b98cd29abb357457849ad96be18ac411890b16622d945ae8d2308422a844d68cd317122e8469d88e1155231d446d8a1b08d61f5c2678ccf1b9232ac27f8c2d18c931d62108b5f166226b46698b89174234ec4708aa9144e28946e98aa10c56242c5ae883f13e2334463a8b850a6e1f5c4768d5d1bfe25bc46e8c9e970b24d4464831d11de2d7c59889ad19a6374c5848af708422e245d08d3b11c22aa4550890b144e18ac41f8cd118ea0dfc5748b2316c62e146a18a251046360c5e9896f1aa21a240ec898c935b24d4550862b1046242c464831d164623bc21089ad1a762e844958dd51b0611ac5e98aef1186233c46d804912de2c246a18b1b15ee35446aa8b7312a207642d28d06935b2a842108b6311c226a44d68aa9144a15846f0892b1c6a208c48588d71b061f5c03a8af1179e27fc6784e3592de2c6c4ba8de10ac228945af862b121623bc464831d16462c9c5988b5d1c6a14dc3eb84cf199e2fac6e78af11956094c4ff8a05145a2c345a38b6516ba348c4e38ad319252d1e4cb8ba31216232418e88ef1c1a20fc714888d00c62b8c57488db168d38d649a862b1046242c47788c9063a2c8c593846b17a6236c5d18d43126e38346a884e915da1a2471a4dd591da24d447788c9063a2c8c5938dd51186237446d896f17462c246a18bab1aa1375641f893516ba14dc5f584cf0fae242c47788c9063a2c8c5938b6513e222342228ae31c56288c5d18c191612350c5598bab1aa123b641f8be980ea2f3c267888d088a2d2c4fe8cac92df18ac411890b11920c745918b5d156620fc60c89f1111a236c235853712de1f5a6f0c62b104610845d0853d1bc218043eb8be913692ffe2228dff0fba0a745ff8c00994725445884a3b88da218c44689f116ba044c51d8cba993713a464d4bbf91ba242c3c7866d111a27c45ae8d231136166c2fb883d009e2efc5f58ca311da3752651cca31cba32fc661825315c611ac50089f90afa208c6448671116d2eae49a84e912ea254c41f88c9063a2c8c3448bab03b2382c4b88b21088a0d6c6ff87dd053a208c6004c6b911a27c45b28b5d1a46324c6328d2118d5394e4bb8b6f0842394c5d68d41156e37c463b893516be2cc46e98cd3107e2384464831d0afa13bc64388d711c213bc2be890b16be2cc46e98cd309ce11ac03a8bcf1bb1321e596893113a635445e987d7190e310c6d189d11b7a2ba263bc92b1741394e19e895312b222944bb88e111920c745af8b3116ca2d7469184210016340c6e18ae51b5628c451a8ba11542374c574857d19a61cbc1eb84e71ca62c3c5798801142a31dc1948cc519261a144594e53926a24c45c889d11166310c1d94df1867a254c552896b1be217326a0ccc913322d7c6bf8a69115925ae4cc8953067a25aa610c91b1332002c6108b5f1662374c66984e716cd30866d58a45067a3432572ca5709ae2a925accb3115de1c2c5af4cd79c3e1732628c97b14a6314449a897b19ae294c2ee8b510016386c4f38c8499af35544288799173531461658d5510a20afc6bf8d911b55279e5a8800b09ae36aa70dc53f1ae9383e49a84691605395e46c8e569beb27b44448df49b17362c6a84dd18256254c5188e591ace19a46e88e0e94e729546984b4795ee2c225e9c8dd12162f4a672cc19161d33f60058bdd148a33a462b899519f92d8649a897714a62e7c5eec00b1b5536165988cd299670a346774b5b93362ac2638c8ed103e288c48588db138233d463481911a3a31c24ebc9d716b522f645e8b5a91c323b44704d9391da364a6c7cd8f16b52d065a08b5a9b6f23b46db4d999b322d6a6c8c8ed1b2136a64768da8956323b45584b6d96da2d6a554caa916b52616476898496c72d8c5ad489391da224a637c8ed18dd2bfe4768c70970723b45c14d2b9a562d6a5d0cba116b526de47689b6990328c464048a994c626641d08d0c99d729346754c77945631da450ca1b11b233d2602c52f180a1af46064c37868630da442ca9318492fa647f8aee90fb35c458a8d2910fa2e8c56e4ab7898e25fc709490f96b622344f88877103e) (ReplayFast.packedGroup 6 0x2fac6a84d5d926a23b447788c9063a2c8c59384c316de357459288cf11ba236c46b8cc518422d7c59288db1aba246c47688ef11920c745918899161e2b7460c8b5516422a1c66485dd1c9635fa610cb2d156624c456e8c1913a62d546a88b2117d62eb46104beb87d2328a662c93500ea33145f58b5f0afa3574657826b121e01d46628b5f1aba32bc6998a9317d615f41358aa316622c3459288c514162854510883f19b62d945408cc696cb24d45108a0b16c9336e49a88d711b623bc464831d16462c9c2618b6f165a2acc4988c1915e6381c4e8490f982a28ac48d8b31161a29a459288d711ba233c47688ef11920c745918b2709862dbc4878a4319b6236c464831d1646294c672889899b72cb4559893115ba274c5aa8d5115ee2c841f48ca315d214942998956921f01d46628b5f1aba34cc5498b2511b62fac2be88ed11de232418e8b231662243c66d8cd316e222645878add18322d546e98b6116412dc659288d711b6233c6ae891b11da23bc464831d16462acc56e8c1916aa2dc4590490f907e01d46628beb16be15f46ae8caf04d62a8c5988b0d164a235c46d88c5123623b447788c9063a2c8c59384c3198e2a04487893516c9243e5598add18322d5457b8e5316412d966ae891b14d22c9446e88cf133223b447788c9063a2c8c59384c316de2c545de8b65113235b45878c3f15ba17745aa8ce1003e2c82657cb5f11e235fa592cd5d17d615f45928caf140627e44878075198a09ac60a490f9aba2fac2be890b053619ba592cd5d17d615f448584cf053619ba657cd1d107d357621088e1155235746578a251a3a20fa657cd5d084223845548a2717d615f448584cf18f2061c2354d1d911a27c44858b5d1a3a32ba6aec93511b6233c6ae8b6311da23bc464831d164622645878add1832104c5aa8a5316422e7c0058b24913324d446d88dd119e23b447788c9063a2c8c49889d31aa225440ec889916122c842748ca107d22c4244cc9351131357649a842111c22aa46ae8a2716c62fac47688ef11920c745918b2709862dbc5598b2d15ba24c45aa89d31642243c46788dd11b624e46a88c1912a20fa47098413157221b470c8af31bba274450a837f0496378a487c93511de232418e8b23164e130c5b7842111c22aa46ae883f111a27c45968931156628945f5857d12162d746368cc5121e285450d8a2115e630644e882a50afe2c1457a8a9d152626d2487c935084223845548a25121623bc464831d16462c9c2618b6f1aba20fc4468b5d13e231b448788ed15662b745aa8b2115ee2cb44988b6317d628244f689e916062ba44e88c2d02562e3c60c4a09998a2fac2be8a27182a27c45128a0906ee224a6aeca2717d6376446b88bf144a242c5ae87631aba044a5f5c42117d523b621088ed18ce23bc464831d16462c9c2618b6f131e20fc54f8d53135a30a46d24a9f911a2a7c46b8b2c953f20fc22289f1153e23b4461862b1046242c5ae8d23198201d46368d97140228944948b8318bd319e5d08beb89de16bc5f5498f9aa6295c54f88ed118618ac411890b16ca2d74691883f13e22234222898f11ba319a4c7c9351262274c6a98b5f166223b44618cd3135a35444a8897f04fe263c6934c679982013c6368aeb11be319a660ccc11986331c6008bed13da27a434b8c409aa724d45af8b3111da230c6698b41135a242c464831d16462d742108c191a8620fc4f8888d1aa624d44768b4111920c745918c19161e20fc222888d13de28046638b03009e2baa4f7c93516be23744768b4111920c745918c19161e20fc222888d13e224c459888c319a6208c4858b5d18da32ec66389ef13fa27b44f48cf11bf227426a9cd5112a225e413f8c4900222eb46a988ed0c56348c27785af19a231ba6a9cacd1742354c5f488a91566282c55488d71696289465d4be9926a2d7c4768b4111920c745918c191a8620fc44689f11662230c66989ad0c56208c4858b5d084235444a8897904fe2aec6248ab3175a235c5f488a91b2e2aa44818a25197633fa461c421084a0bb45f5c8e1155123b649a89ad11920c74591842111da2fac46188cf11ba235c63a891b1a7626645d0893712de26b45f588cf18ea246c2108d3b174223b446b893711ba327c58d8c4d084231d469d8ba1135a246c5318999067a34324b7cd4312de35444a881d915a2341c2ee84cd1b7d30de58d8a631aaa37b42ee4c9f926a266447788c9063a2c8c59384c316de2cb449889d31aa225446d5800b0b9a2eb46df84cd189131d649a8beb11ae23b4315882311de232418e8b23164e130c5b7842111c22aa463a8a0b126e2e845138c9f14aa294c596883f126233444e88767186d327e21088ed17d6235c63a893717422374461862b12de20fc64f84451bfd31d649a8beb11ae237446188ed11920c745918c75126a2d8c5af8beb11ae237446789ad0c5623bc464831d16462c9c2618b6f166235d40058bad17fe26b45b18d7517d6002c5a8893511ba233c31588ef11920c745918b2709862dbc58a8bbd16ca108441f8e33187e111458d8d6d1bfe2e825ffcb2d107e24c44e98d5112a21a246248c4504fe184c6698bff13a131d66a1896f1aa2254455d4c8b926a24c44e98c491aa137fe6ff8343053a322a5f5c62b1046242c5ae8d2308d614dc3eb8beb18ea242c411862b08d6)) (q (ReplayFast.packedGroup 6 0x229c5814abb96822e4251fc9b716612e5661b844517dd28de49a889d1a5123e66628a2711f138e649a8b03161e2b742618ba316de318a57eccc5136a30545498a0d15f9318e49a88c9171222b45118b03107e22344f8887910ee2c545968d291aa2254458589971216236c63488c11a36318c71c81d90d1228dc5458b9510da31fc51f8aba9c7334dc5408e29175e15f471c487d926a2c0c5878d7110fa2cb46a8897d149625c2474c8db09ce23a46848d7113be233c62984e7134a323c4ea8aa1149622cc5498b52991f325c34489cc9a1324746844b538ef629645a98c3e949724d458a8d29149523a65c489d513be29d446d8c5309ce242c4cd883f111a2a8455689851796239444b889d1a6a342c4748b7d17e60c34540800d03562c2c6478c91147233e466e88ad135e2a4c53a88d7119e314c27389a3134a2a8441f887509ae29545d7857d0b5a2bbc448890311fe27147038a5514c224cc3bd8c7d16462ce45958a33151e38846b28d1905fd31f6587883f10f62c9c261893516de2b7458a8b2d16aa34a42748b211aa232844a88c7c9c0f2cb470389da99bb33745258d7693bf275449a88db11ae233c62984e713362a844ef84e71246247471289d5126a236c46b88cf18a6139c55084d71ae22c545de89710a5e2fcc067898315c227446a8893112a62e6a712c965175d277e55689851796239444e8d0b17e625c404a89df1a7235445e689511c4925c646489351ae22c5441f88ef160634e46948b0f165a367c6a88add09d21a240ec8951174625c45534b9b95762cb2525c9e31aa1314e550878f18a525964568d2c9a1322b449184d71a5a2eba4facb1b07fe2282629c8ad121623745e988f701a1256e52c877b146e28c44ad8a5f0d8e314c613857f13e934165a88dfc969b24d44568a311a6a363419e895312462d34556893113a6340c68a8d051a122eb409c896514ba2ebc6658d5102862d9a4b2c935160620fc446893113a625943098b411aa1259649a8d8d134628c45308e3b12ca292c51c88f31735390e49a86131c86295471f8a71126229d44bb8ccb1bf62eb44d28c569c6f23b4464888d1aa238dc6cd4c3594da30d25a0c8ed11ba050c44d4b1792a628d458b491193da24424f5c9eb1191384653285b11c21259e3ed89670a7528965ad898497cb22b44dc8bd105da2f925adcb5b1559344e4cb85dd19c229a466a4c97926a237446b8c9691d32e2447449079192241c2e88d129ac3298c0f18c10998b0b3446448ad8e1623224eac7bd119135fe28c88c896bf089c46448998caa23225c4c391119130de05b88c89637207c46449af8ae623225d0c115119135760e288c891db180c464c42111de232418e8b23121623b46ae8ba1135e296c58d8c37171220fc44c8b5f1afe30dc2108d5d17420f6c4ea89af163622b244ccb2116aa2b745878d5711322d4466289d517ba2aa46b08b09144a28bc1bf8b411a3a31e24eac4211aba2e8461b8b89135e2c6c52d8b5f0bb6275460848ad932e29944564c37907e30dc5af8b3119a6242c6a288dd177e230c63588df1a39230e5af8b3119a6230c273890b1a46133c5da8aff053603426a2c935135e23b4464831d16460ff40ec8b211c9a354261bcb5f1662334c46184e71216108461b8d45155223846f68935084235745d08b5f1662334c6a28aa914c6266441f888d186e139c4d78b1b14b6242c464831d1646329c68e8a011446237c6568c6b15020b6444d8b0d125633846a185dd15a235426f6c4cf053603426a2c83f186e230c5128d1d176924ae2108d5d174231444d74c37884235745d089af1636296c4678c37131224ac2ee8b51001635d46a28a631bd930de46d89af11920c745918c19161e2262635cc6b144624d42108d5d174226bc48588c9063a2c8c6358b03144a2c3c5548c1912ea24ac61b49af96be242c59889af11ae00d4592883f135e00d446b88bf12162d74210888d137e32ec4708929006a235c6a788e1125222344af803511ae22fc2108d5d174223b44858b5d13f227f45088c6d0fae331a6a7cd4f179e28ec03a8d9699772aa45128cbb1a3a31b42678cf119fe27f44818cc6937f10844d78035137e28944fc8aa911c224dc6548d4e926f00d446b890b099e0a6c33749bf911a26bc01a88d7117e242c5ae8d2319763474267846b0cde061c14d890315fe26fc5e34b2599a6139c461846b00ea133c5e78b2513f2353a592c8d71a3a20fa663ccc710c6365a4afc8d712bd26be2108d5d174223b45af88ef11920c745918b31135e2acc41f8add16aa2bdc5908b25126e288c5a08d1d119a266c5548dcb15d212845338bb519a62edc6bf493791920c7459188ed11de2acc56e8b5516422bdc59384c3084235745d089af126e306472984211aba2e845af8e1b0b9a270c6bf4e539ca635125dac4cf1216139c5da88f708d523364f8888d16be242c5ae8a23119a2d042108d5d17422cc45b18d45114626646f7888d13e22d745118d111a3632926f7ccd317120e843b283db1bdd2c9649a88c9063a2c8c47688ef15662b745aa8b21164e130c5b78b2d1262274c2108d5d1742236c59288c9063a2c8c47688ef15662b745aa8b2115ee2c9c26184211aba2e8446d89371ca63062592cb25126e30646a2817d158a386a592c8cf11ba2c92662c4211aba2e845c488a8964b) (ReplayFast.packedGroup 6 0x36aa44ccb31155a35d468d88d7113217340058b511caa2f345de8e3315c122665d785af15de24045f64d1796aa18ac56b8aab12ee345c49289151b1a25945d78a6311322e044dc4d17907e208c31584451a2e208c5aa883f0c5611146f28b31179626145568d1b11ae2b5c6ba800b16a2173461289eb1aa2274c6cf8977057616bc5f28baf1caa2f345de8b3b15c20f3c5c94d1795de24045f64a6394c6208c2e68d17074226e414d8bd09a37223448589f110ee365c61b8b4f0b26249c68d8bc104ea2cfa4f5c88d0c56242c4f8887910ee2f2c4c2882311ba2bac4f5892918ca2ab46908b4e9c6728c44a985cd10d2356c68a89dd13962a54334893d13722a4c17689d4917b101c1a288bc9cab39547194b5596fa20fa5acc8ff16b13096612883e96130bb4598493f8a7e135c45e4ad7979618ac6d48d9113722ebc6dc8d2c984b2df45e58c251b2225cc5d74c25904618ac5be8c2514ae2df44a88aab12fe2a9400585cd175a2b5c52b897f154a002c65b8bad104618ac5be8de512a2248c6c68c490d12104c13f8c45137224fc176896715362d6256bc9cb1b7e13346244c25975e25945658a270b5e36cc4dc8aef152a09fc47f89b5182a2a4c5058c2515ae349a44ccde510462cc414d8bd0952329545d78d911c7d284e69a8931179620fc4e98d9f13a229545098baf1b2234dc71f8d509a6f20fc5758da2942718ac41f83011262367c4e889d3142616bc4568e431aa1284e69a8d2c97df0c0429e8db917de2cc44828795136925ce5e58da91372139c6dc8964930325fc4608a5713022e74005895112e52bde707814317e1322e49889d31aa2254464548b391ae2f12640ca5f190135865a885db1602358262cc26f1bfa17745a88b011caa176c6b0cd6118b2269c5328b0a993b22243be8bf09a9315846a44ae5973a2b9464e4dd98afa2bba69eca6d1a792f7600f8b0a910313a45298da911022f725e9cb0b1c522eba6c5c3fd107e21ec55384c316de2c543bd8bbd10f2223462e89e91ada2d0469c4e41907e2ef43bd887918ba27f44f48d6d1c8234e258dc1910dc22cc272bcb1b1cad37d66fa88c891db23b46c548ad915a2f4a5d0cba11bb1365e4568d9693ab275445948a196362282638cc71119130b658d8c2c96332c6c58c488b91da222a5e4c8ad17912ea65d488c897a322b45e84d2d915a34b25abcb5715ed36ce6d988c89b4724d45814983926a260a451cb1b1145342e4ea8d0a9b2b36544644db59b6a23225afcb5f1b4528a651488c8986722b46194cc597423762650c935194134ce6628d32927722b449d4ab5926a2ad256fc8ad15bd366e6cd88c896972e845a54e41963623b47204e319c622322535ca6b1191395649a8e549b0336044644b9f926a2e7a723c8ed1c8d39264768e4891f723ec4644d29926a34a260ecc1d119135766ae8a129b3b36744644d9f9b3e23226b4c8ed1ad136e66dc88c89c9b36d44644bc597422f126c3cd871191317662e88c89a97352c4644d4d9a9a23226a4cd4911912ba65748af693832c6c4e04b91926a2e42641c9351905264649a899096e72dcc57b4b219642393259dc935167524c649a8930977b24d45de4d39926a34e25c4cb891a6d2cf66628b3c974f35745d34c7398e62322634cc691191226e476889a91fb2e8447e4bd997422f62551ccc515452ee65d08bb8978f2e845e34b7d97122df25b3c8ad16cd35fe6bf8a9099ff2e8467f4cf7963633da67acb1b19e933ce58d8cf299e32e846784bc19712100a4d7c9af178126d666289b4982b331460a4b7996be2de2606c9d51819302e6ae8c0a981327546044c0793aa301a5eacb5f17a9300e6628c0297f722645fd4a7d915a034261bc8ad08d52fd64ea8bf497e727545f94bf191da2fc25f7cc3717dd2fb661b8bec95df22b45774d09915a19ba5a2c8ad074d2f8644c8be097bf22645ef4aeb91da2baa4cac995161530d65a28c34925322b42358929074d25c65d18e0c9b5b23b46d64af795ee3932692ca590ef604e42ee89bd128e3492726ce4d12a225c458d8e4d1a1229f4584883f10f62d5455d898714f620fc43d8b551612393464a81d91c1a234c5738e1c992b2c6c7268951107e342453e8b0910f62d5455d868914fe25e462285d5192a339c4538d6f15ba2c3a673cce7124a289470589e1139a383433488d319da37a466981911661261e46d89869a132c2441f89f11c9a21ec5aa8abb1a1223044468a239192288c46d8d5892e32e8441f8e4d161221ec5aa8971160e1a244bc8c4500222b3453b8bb31c9929de7058a771c1a234c5e24a77949e2b42512c9350e462c0c56e8b0e9a133424726883f10f62d5458488db144a2e8453b84e91c1a00d45e34a2591b61a244bc81e112a22c4c2ea8add161e38746224b31944a2cc270ec6131c1635bc4f48e1c9a13393441f868910f62d545848979160e0a940f08951162617546228971974207643098e0d1c16234c5e24bb38c26332c5188bb300212aee50c8a171c16278c7064de9963637a2584c83f10f62aec5844e178c26385a55dc83f10f62d54726894b1c1a2aec7058ba1143a235c47e4c57801636ac6748a4512d6315a55dce4315ba2c3a695cb1b130e33cc50d8a3f19a60aac23a8d2a9c9b24d441f887b1c9a2d546a8888915ba2c3c55d8935107e21ec5aa8add161e))) (q (q (ReplayFast.packedGroup 6 0x24c44e98c4b1aa2365c5058a5914ba28fc5ec88d49b2f24c44e98c4b1aa223746cb893113a6312c6a88e4f16460c7469a8de511ba36dc4858143115a24a459885af18b228fa6cbcdb71262274c6258d510286365a46ace0d1746236446a88a1138234626dbce4f16460c7469a8bcb1bca24c44e98c4b1aa236dc49e8b0a9b6f2a846db8a3f0afa22b2625cd351c9e2c8c18e8de51796184c6258db7147e15f458e873d12a2061c4ce8db31996272c6ad886c9897393c591831d1a6a37945858613127a09fc58e873d133a095c625886d175a12c46f28997030e2dfc4e58d8d1b661d446158a3e963b24d44e48d37154e278c4b8cd9711b6235c4b84d97921624d44e48d37154e393c591831d1a6a37946cb8c371252240c5988191174633fc706493d953215f451f8a5d14ca09bc6088007163a24f269bce4f1262274c69b8d510c262fbc727893113a634dc6a8883f13da184c4a88a5d1c7927b659c89ed1b012fbe591831d1a6a379441f8445147e2fbc4dc8301179626143158b671a5a2ab46da8bc91a362ce44ce88cf172d2fbe1ad8bee926b393c591831d126a2c2a486c90d145a158463949359c9e2c8c18e893113a6368c49a83e91aa2106c3b2899d13720f2446e8dac982f28c452e8567182d24d669a8e4f16460c746f28bcb107e24c44cb8525126a361c4a08863030e2dac4a98525132e34d4591831d1bca2f2c49889d3107e23ec6a88e1111922ce451a87d114da2c5c4ab8cb51972332c68f4b6b93a236f45b58b39147e24445af8a931372306c4a48d66928314946d18d3516460c746f28bcb107e24c44a08a9316b22f6c54180f10d2a2674595806b17f623fc6bf86fd116a27445f08dbd0ace1eac326891116712fee0358a9317f62f7c45a88af0f5635fc60480a113720f6c51f49418a4a34d4591831d1bca2dec4a04e118a4a16c47088bdb02fa251462548c9947e092c4884d87907e09cc70f8d87167124d649889d3098e04ac6a889d1126a23244aa8b0296b3379454c85b1147e34b456b85af16b1311e6d98d2c9283250460d8a3f153203c44ce8bc91a59312e625896d188d2e461eb8c089c9f393c41f89311722278c5f589d11b3e2c825c8c959172220fc446893113a62d046a84d4d8cda23646a68dad166222e41558cf297d70764274897519422faa46ac3a51b4535be49889d10e4635ba727c9591c9d23e666989b915261d6c0818135164228fc5ab88f9060202845988149136929d62738d99121630da727ce4f172224c44e98a751aa223547248b21025626f44e48b27098623b449889d314ea354446a883f172227245938b75172224c44e98a751aa220fc46a8d691112366c7278b911262274c53a8d5111aa3924590856714ba04ac4de8a3113922c9c2618ab31832395c579857f184d2dd651f8b7519322e8c71b8e0c91db23b45598c19074a395c7238af314a215fc1528e591a5523b641f893113a6354444488ed1136334c5458dd0984f309c3638139053e2cdc4e18c1f04be2642695ce4f172224c44e98a751aa223547248b21025628c469a8de519a60c746958b730ace220c51e49bd9262274c53a8d5111aa2e444de8e4f1262274c5c88a751aa2235454c8bd71566272459384c31832395c5798a51025633c449889d314ea35447278b910b62308c6a388ed0cda2acc60c88d90cfa2ecc6d64cf19cb234ac6698cf1147d26f67248b2097af20fc49889d31c6d235646c88d517ad33c65ba893113a635446788c99874a22844e08d1980362cc2695c93113a629d46a88b9111da19b45598c1911b234ac45c8dac976722e46794dfb8afe159c6134cf1974633c47064ccb8b4a095c6254a759c9e184c5388a3114ea24cc49889790d12332c6fd8bb30baa21b4008833d1a322c4c4ee8c85193229744de894712d2320453288f31905251e4a38e2313620d0264cce4f13922c9c64c897914ea29c44988dfb0cd21f4401d8ccb002232c44368a0313ba2c84309894f1462297c60787f5137a29045058c7f118231a2501ce4f199621b453a897914e224c46fd801113ba00ec4e48b2719322c84309894f1462297c60b8a41141631fc4608c69907e22344f88a2316962f5e60c8ab29933184c5388a75126225e46658dfb193200441468a9313ba2f5c4a48abc993336f4309894f14e229d452f8933126225e43448ccb1bf62ecc2ea886d02fa2a5419e803b051a34645898c851932321441f888d13e234d451c8c7f1182242c5118ba31c1a235c5a78c69063a280c5008b7915d13266641884904be32640ad8abd0682159c23c896917fa320258dc67d1636334a5bcc00d16f1393e5c88931107e27c443b8d3513a2393c5598c1914321c8c4468c709c9f27245938e4f107e24c44e889e9172228745d3883f1b3e2c8426383e9107e22345498a1d13d225e465180111686235c60e4e4f926227445c889d3107e35447278a6b12e12af64bc84c707d22af45f54b75943e286c4b84c138dae112c6088c130cf62dd2659ccb319c130965098c251416294c68b8b55184a295c5d78a4d1bca208c54288ef16de276c2618377164e2c8c56d8ad69a2f2d2c5964adb803214f45958adb13712b5e4da8d330b5e2cc2612c977107e2d545e589851bca3094411862b15ae367c22289eb1aa2345c44c8b550c562b5c5558925122a36344b28baf14c6) (ReplayFast.packedGroup 6 0x25e44818bb918c52676498857d154222b44858d77186e342439e899d161623fc4818525136a2ee45498bcd146e03c455e8d5091cb2ebc4718aa111ca139c603807b0afa389c46b88ad113a240448e889717e60c340d58c9119f22bbc5108adf120626745258377182a27dc4d74e279216139c61b4a4f949e007c4ba81fd1c4e3712510caa10afa286c5108a15143e2b7c4ce88ad14972a842738aef1536292c6b889db1b8607cc0058cb703ee0a944b34a4b9262227458a8b2d149634fa67bcb0f175e2b742618ba316de286c4fa8c2519ee0edc4978bf3100a38e2612c23f03ba318a5a2cd71165921fe536887e95af24c456b8b45184a35c4411890b0c5635dc4948c3703222cc46f28b7d107d2d16585862b168a2ebc1808ad7184a35c4480c90b11b6036c61b4b4591de2b5c5b784c3164e309452d88511ae2208c485862b11b62d1461b8901154219f44dc8b3316721ec45f64ad7907e2b5c4c58907140e367256bc931161e2df46f28ad71b3e2ea44c18b2d184a2c2c4288aad15422c244dc899b1666272c0c88c191a962ce2556cb0f14ca2df45e589851bca208c315890b184a2bbc61b829b1202236c5988aad172a30646ca8a931672269c6bc85da95af24c45d78ad7165a287c5a54ad7961e2ebc58a8b0b107e2b5c00c83af16fa367c43c8301177a3094485862b188e34b44f58a95124e25d46b68c37144e236c5058c19187e2c8c59c85dd165629b40318a351582388256bcb7d1bca0c043158ad7120a2e52594cb0f143628545948af29337214452d8a65132e266c4548b7f18262d446bd4e4394b6239c4718bd51aaa2a4c6b049d390c62d12587cb0f126324c44e9883f1c86354446e8da313a2312c4bb8af7063a2c8c41f893113a6390c6a88da315d62c840958e051112249448a89091542249c4d9886913ba29cc60b86a512a124264848a3112a636f468a8ae9152a28bc6394925911238144928af7063a2c8c41f893113a6390c6a88da315d62c840958c4b14aa3962492ccd3166224946ad8c8493a327446b488fa9113368c49889d31c86354446e883f111216a444d4e0598962bdc18e8b23107e24c44e98e431aa2368c5758b21025628c47028a55027217341ec8d2514e6245c60b8dab1c8a2a4c41886a515d22a845fb8b57124630344e48af7063a2c8c59384c3174228ac5598c0315e530364a785a90cda0e7c6064c03942a1904601494f947e2db42038cd29c8724c472189d115ee0c74591894f098e2c846cf883e929f368c4a789311c862744625897f15ee0c7462285d510da05f45d68ac51a06253c6228e0f129e31140be8bad0d12312c4bf8ce918ae2a2c54a85d5158e05f457b831d1646312c4d289a1124a26ac4d4853f12a215345b98a89083e03c45904e0f952a2eb40be8da31262390c4e88af7063a312c6748e0f154226944d089250a7e25444ea80d9162e2ba2681cd03148628d46188b9d15d22a846428ae5080e2cf406783d701b2139c5fa4b3d99a628fc2be8b3c9c1f2eb4625897f18ad25466698a3f1b662cc2674cac5047a26841a28ce89c87390c6254af792622bdc4e889511262274c6a888dd107e2224707814317e12bde49889d3107e2bdc69a8c4b193a26e44bf8a7104fe322c0be8ac51a4e282c41f89e91c1e302c5498dae95ef354444488dd15ed327649889d3107e32744598d50993b23742d48c9c9a6b20fc4f48e0f1a6a37945e58c4b1b2236a451f89b9144201ec605495192a21a2462586131c2e3114209886d1ab63632707c93113a6383c6a8883f111a2d046d14e0f9262383c4e88c4b1a6a2f2c5488a5512e638fa540c8630ce2311a707c93113a6383c6a888b3907e27a44468c5d11662c2c5408c4b12fe284c69a8de5179625444318671132e311c5e98a3f14ae36445328aa5001617345d68ce318922cd42668cee966b295c4e58d8d12c62a644778b21154e130c5b7883f165a2cd44678c97173a25440058bad1892169413f899d13720bb456f4b3593e2272c4848d8d166a28e44c9888d169e223449889d315ee26046a84c4b926220fc62589d113d222347278c5c961310945844a278afa25945778a27126b23fc60a4e4f9a6a393c591831d1502218c3388b0b132e24d44ba8c4717a524d641f8931126a272462589d11b3e2a9c4468d3513e221dc7068ba31ade28646384e0d9262312c4e888b31c19312e7278b23063a312c4dc893113a624d44e48d37154e20fc69a8de5166a2d7c51f8a65132e139c6d68e4f16460c7462589b91a6a37942738b5f147e2cd449a89c91a6e2a9c54c885112e136b66d6890b16460c7469a8b35132e29946f28bcb15862ddc66f8aa100c62ce41eb8a331b2623a4598829b18652dde591831d1a6a2cd44cb8a651586001c66f8b77051a2ce46878a33139536b66a888dd1b4636b43368d4d1c6e22ec5d18e0d12ea38a4682806312b62ce45498b90958725443098ac3188b1a244bc8c4494670bb46ca4b5f9c9e2c8c18e8d35166a312c4dc883f15962d7c4e58b3914662a646174a339c9e2c8c18e8c4b137234d46f28acb166209ac3ca89b51c9e2c8c18e8c4b137216b4595883f16be2ce45198d35166a2b2c4e58a69132a37945cc853300c638840758b4d165d30be5198a690a6635e4617822f0e8a04d461a4c4b926a272469b8aa71a6a393c591831d1bca)) (q (ReplayFast.packedGroup 6 0x1cf46ec497b91de2c9c26188f316de2c3c498897b14a62a1c6288b9f0bba26dc6418cfd1b8e265c2928e4b19c22db45068d4899fb26dc6c28a3f19f92d6e00d814916b62612485c8db1216288c31588c114fa2a6c1a04b0f964630645874d2196ba3482574cad715d12c9e5918b2692632cb44984b7395ae2dca590cb2316412bce5798b0e98cb2d7443c8c64947f28fc4a78cd312460d146c74bdb87fa03c420d8bda96472c8c56bc31d12622b5c4778bcb154e130c5b78add165a2a046628bae979724c45e5883f15022ebc2be8b0b0a4a265c4a989591266239456e8d771796254c4ac893315022ebc2be88e515ba26e44bb8bcb12322a04585852511ca1d9455f8aa914d225aa4dcc9b91b32139c53a88ad1a16235c1f48acf00f62f3469f48ad95022ebc2be8add1b3229d445688d7179a227a6bbcd7714ea26e43b28669152e22744bc8b1110da2eb45bf8c7b0962267c6c6489d92622b746bb8a81175e22746628bcc913b24c444e8add1a72227c5e28e3116892f2e4988a81175e15f4585852512162b745e58de51a5a261459889b916321d9455f8d771ae23424596890317712afe334899712a62a044728baf12ee2afc67e8daf189e32d465c8a930d4234cc6ed894c96632a045d785af09de2cc2696ca811a5a2eba540ca81138635c44b149c395ae23bc4e18aa709862dbc4b1c93115ba2cb401a8cff107d270e4e189631b2223ac4c58b0b14ca295a4e1c96313862c2a52bc5cd14ae33ac6668c1299ff235c47e8cff13fa240c446890b13a63172540c93115ba2b5c4778a811532258c55384c316de35ac5964a8195ae23bc54084c3154e29fc4e78b0a94ff24c453f8add1aee23fc4dc4a8192622b745b78b2d006a35aa56ecb0f15ba2b5c4778a8117ba2a9c5d188eb15452f765ee8afb175e2a042be8aa31202218c5144bdd92ea2f7457c8b0119352be65878b0b0a4a265c540897518320ff457d8af90eca2f741c28cdf1c2a2e345228b39152626244eb8d1295f72bec57c8bdd14b639445854af9961e26e45408add15ae23bc57c8a9917ba35d46aa4af993722be42ee8a79119e36644e18b0a919f2a044dc84e7119e242c61988f7186d29e658789b915022b7456b88ef154e2e8c53c8a3707fe2c3c56b88ef154e130c5b78b1515022b745d18b2113722be42738b510bb62bec51b88d913ea222c6798cf5175e22e45058a19182234e4549810312ba2fd253cc67d137128de5878a37161e130c5b78a8115ba2e8c4dc897509ce29e45388c250cfa2a8c46d8a2d1c4e228c47a8b311712379251bc4c316de2c545408add174626e44ba8af909ce177457d8a791aa228dc5518bcb1bca24345588b31067a26546df8cf695f32be458a8a811ae22c2c4788aa295f32c3c4ba8a8115ba2b5c4778af912ea326a57ccaa7174620fc2748aa3111a2be416c8e4097132e24446883e9aab2a9c5d784e712022e8a608cc1114ca2c2a516ca2d1a912a065408d7514a625ec6aa8d910bba2d440058ccd13ce32126bac85116152a065858a5312f6364456b88ef1502130c5538bdd150e2e7c2ee800b1c9635d46424a81975e2b5c5408b6f162a28dc4a58d51107e22346c88ad702862e240068b611642369466b8b3895032f2c5408d8b110226e4696c4e71b7234b2728ca65132e14941ed8e5091ff242c47f4aa396162a8c6ab8aa3119e2a2c50d8a7916162b5c4778a99003e2a9c26180db16de22b461689751632318c44b8de49aaf2ebc42888ab1aad23fe273867d186623dc61b48ab96162c044554a8b96162bec485857d01b624046848e27151623fc4dc899710fe26d423285fd11092a8e4678b0b15ae2a8c54c8851003e2ebc59080db14362ce44858d09145624d2551c83f111a233c4858aa3119e2c2c4718973107e2c2c4c58afb15ae273c5908b39001a36544ba899b1c86272a551cbaf0afa036c4808d0910c623fc5518c5c91c7296c41f888d15ae23bc33e81910dc226e459889cf1bca2c8455388e31672130c0068d6116de2e245768b15028625f451b8d50939f29944e74d6194ca265c57d85dd1ac232cc54989cb11ce2f526cac1911b29233e58788cf14f22c2c56e8ad711de236c46e8c191746265c553801f1c5224fc2ee8d3d1c962ce466a889d10f924fe585801f193538a629289971c512bee587893115ba2b5c47788e51b222bec58588cf11b635dc5d18997154e14947144afb91ca2a8457d89729b2323946c8893f179521e643c883e92e726e471388f7186523964988aa115ae23bc5d7857d11ca2c9c59084c316de2c544b98a37121622b46a88beb165a287c46b8bc7120624ea4b9cb0f1bca23945d7857d15422c644b98c1891cb2ebc2be8aa115ae23bc4728de5121636a45538973159624c46bb8bdd119e2c2c4cb852512ca061c6d989cb1c96177464d496596162a844b28a271c9a2ca459c8a6d149d2b2e61b8d09030e36cc14d8b309b532c3c550857d1bca2c645e58add1b522b2c27389649b532e8c6d489b89633242c46d8b19120234240c3892d1b662cc2472cbaf11ca26e458788bd113a225c2be8aa115ae2b74477890b115a2af42be8aa1115a22f444e8765133a29e457e88db10f92bf64ce857d154222b4485889d1a122c2c47f8525132e2f7453c887d07fa286c57e4abd954e130c5d18b6f11b62c546848a371aa2) (q (ReplayFast.packedGroup 4 0x2c5441f8ab513c621ec59384c316de24c258acb1516de24c258acb0f107e21ec59384c316de2c540ec84e91b0a2fac5d28b211b3e34e446d8b0f163620fc44684e913e21a244bc8a0b15a20b2c589890a94172c3c5058a5b16b630b26c2cb0f03b213a45d28d8511b623fa55acb0f156a20fc43d8b2709862dbc498897509d237f452c8dd716a237d458788db161e20fc43d8b2709862dbc55a89311bfa2d4436384e912ea375c3bd8b15146239046a88d29163630b45078e3b15e537d65908df511b622945878aaf0d8e20fc44689f1182e31946908a229beb2c3c6c288db11fd390658789311bfa2d443638a59107e11144468b151c8237d45748bf11be634c459188f8982f2c3c0958a31107e21ec59384c3182d2d6e5ad89b697e32c3c36a83ff17e12c6e58d8b0e982f305c50d8a0f136e37ec5794c17961e30b45ad8c17136d2ad6587883f10f62c9c2618ab516de2c544988ae1161e20fc43d8b2709862dbc58a8d4b15d238c46cf89e91aa22c8469487231aba2bcc6ef8e1f0bb92b865708d3914d63542587cb0f107e00d467f4b0f961e25ec590883f11de2c9c2618ab516de2c54498894b1b3e380469c8ae115d635424bdc97b11de2c9c26188f316de2c3c4988a870bba2d445808c8300160e14292801f1b4a2f6c5508b730b26) (ReplayFast.packedGroup 0 0x285c55a88fd156a234c5874a17956a285c5874ab5956a20fc43d8b270986))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040080012000008000020480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040080012000008000020480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,34,46,58,77,103,106,113,135,157,160,175,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b67,b78,b80,b87,b93,b102,b117,b120,b121]) rfl
