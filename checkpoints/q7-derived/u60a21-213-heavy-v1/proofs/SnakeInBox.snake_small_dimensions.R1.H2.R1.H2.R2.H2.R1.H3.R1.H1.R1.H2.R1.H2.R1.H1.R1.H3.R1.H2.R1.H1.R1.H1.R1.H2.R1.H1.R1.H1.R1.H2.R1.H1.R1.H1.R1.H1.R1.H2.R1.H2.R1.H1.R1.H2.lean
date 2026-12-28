import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66528037642313)) (leaf 53330676293649)) (.fork (leaf 647) (leaf 4440549))) (.fork (.fork (leaf 53598585) (leaf 48185458718)) (.fork (leaf 1059748007188411278803332268172) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4555257)) (leaf 4473301)) (.fork (leaf 4432411) (leaf 4571565))) (.fork (.fork (leaf 49796268086) (leaf 136903762043081)) (.fork (leaf 68725718556749) (leaf 105014032031887))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 1129071441495734758279226654792)) (leaf 1109271653573455062324326301760)) (.fork (leaf 139103322218653) (leaf 112705109844037))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 475322802985)) (.fork (leaf 1064700371365736244199323451438) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 435857973953)) (.fork (leaf 53959077) (leaf 136904298930391))) (.fork (.fork (leaf 4276601) (leaf 466194883345)) (.fork (leaf 443509318355) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 125909316690019)) (leaf 62128917192777)) (.fork (leaf 4292907) (leaf 125906229502117))) (.fork (.fork (leaf 51809779796) (leaf 5021748)) (.fork (leaf 56531679) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 4407735) (leaf 125909315919971)) (.fork (leaf 4506031) (leaf 56695539))) (.fork (.fork (leaf 17043571204103) (leaf 136904835899593)) (.fork (leaf 98416693764227) (leaf 4538775))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 106115288703129)) (leaf 911196409186092209084383756336)) (.fork (leaf 124805644050563) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4571523) (leaf 56711925)) (.fork (leaf 141304358985975) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 476799378221)) (.fork (leaf 95111849844781) (leaf 95118293082253))) (.fork (.fork (leaf 141304224751841) (leaf 4276531)) (.fork (leaf 136904298930377) (leaf 1064700371882249584611597336622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 99509896421429)) (leaf 461765157637)) (.fork (leaf 57662313) (leaf 26941055115281))) (.fork (.fork (leaf 4563499) (leaf 18144022437911)) (.fork (leaf 437603017411) (leaf 4588003)))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 470758843163)) (.fork (leaf 137997098901619) (leaf 66524816023605))) (.fork (.fork (leaf 136901614280873) (leaf 133)) (.fork (leaf 137997233119347) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 732911281978543932467369508872)) (leaf 4325755)) (.fork (leaf 141304358969569) (leaf 65428391780451))) (.fork (.fork (leaf 70925010280529) (leaf 66524279119913)) (.fork (leaf 124801482793059) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 52828443) (leaf 119311441764553)) (.fork (leaf 55073325) (leaf 127004935774343))) (.fork (.fork (leaf 42334217707533) (leaf 4522489)) (.fork (leaf 1084509830362490931464203714614) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 633)) (leaf 53942691)) (.fork (leaf 4522451) (leaf 29140078338053))) (.fork (.fork (leaf 57285435) (leaf 698225385127853240133640929290)) (.fork (leaf 940910596906454227163330347068) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4407803)) (.fork (leaf 58399683) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 120407060602907) (leaf 442032743119)) (.fork (leaf 57088803) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 109410601984131)) (leaf 871577492225609516479488393296)) (.fork (leaf 641) (leaf 62129722662957))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 70927023825007)) (.fork (leaf 1183547452611514839355532492894) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 4538837) (leaf 136905641074869)) (.fork (leaf 4432411) (leaf 88521223397525))) (.fork (.fork (leaf 444985893593) (leaf 734096635537178628)) (.fork (leaf 4522491) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53762445)) (leaf 141304224555201)) (.fork (leaf 4587981) (leaf 4334095))) (.fork (.fork (leaf 136903762026649) (leaf 1247920940039705221737177612408)) (.fork (leaf 455456154355) (leaf 4358523)))) (.fork (.fork (.fork (leaf 689) (leaf 1084509830362490931463398277174)) (.fork (leaf 29138736029701) (leaf 118210990497927))) (.fork (.fork (leaf 112706183635021) (leaf 4276553)) (.fork (leaf 464718308107) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4260113)) (leaf 1049843277800734667185996464168)) (.fork (leaf 112707257344069) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 476933612333) (leaf 693292364427729395758477246472)) (.fork (leaf 4538839) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 57269049)) (.fork (leaf 88521223397517) (leaf 124801482776643))) (.fork (.fork (leaf 4292909) (leaf 1193447346517305449837751713954)) (.fork (leaf 4587989) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 58384705)) (leaf 55958169)) (.fork (leaf 58384725) (leaf 54628696190))) (.fork (.fork (leaf 42145980485) (leaf 112705109794829)) (.fork (leaf 4424161) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 54680061)) (.fork (leaf 4260169) (leaf 54712833))) (.fork (.fork (leaf 67626206978075) (leaf 44025258081)) (.fork (leaf 965653078595662189055595044870) (leaf 4571571))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53975463)) (leaf 70926889394241)) (.fork (leaf 693292364427837485998026178580) (leaf 48933972287513))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374825)) (.fork (leaf 457066963705) (leaf 4440571)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 15976151900248694787)) (.fork (leaf 593) (leaf 39058595863))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 817101480593356630685620125706)) (.fork (leaf 4276521) (leaf 812149115899509319876720754696))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 464584073995)) (leaf 985462536780692576485103419406)) (.fork (leaf 34636696870935) (leaf 5014111))) (.fork (.fork (leaf 4489723) (leaf 452771472107)) (.fork (leaf 123709622493385) (leaf 4374837)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 89620063739907)) (.fork (leaf 95117218521101) (leaf 68725987057749))) (.fork (.fork (leaf 44535523156041) (leaf 931005867666333557036501631032)) (.fork (leaf 95111849811981) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53332287348761)) (leaf 4571537)) (.fork (leaf 4325729) (leaf 134702322327605))) (.fork (.fork (leaf 139104664330421) (leaf 4555265)) (.fork (leaf 53331750395977) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4276485) (leaf 4211007)) (.fork (leaf 58384761) (leaf 16084238292916330507))) (.fork (.fork (leaf 53205321) (leaf 70925010083873)) (.fork (leaf 439079592649) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4292941)) (leaf 4596271)) (.fork (leaf 50601672770) (leaf 38521659407))) (.fork (.fork (leaf 4325659) (leaf 681)) (.fork (leaf 615) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4506085)) (.fork (leaf 16079734143533146123) (leaf 53385567))) (.fork (.fork (leaf 7194383321030331514884) (leaf 39192829977)) (.fork (leaf 4260193) (leaf 4358443))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4407779)) (leaf 4456865)) (.fork (leaf 69827109511271) (leaf 96216999387271))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 110512261177481)) (.fork (leaf 66528440279095) (leaf 625)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 99513654550581)) (.fork (leaf 871577492225609516479488393248) (leaf 451026428647))) (.fork (.fork (leaf 141304358985951) (leaf 4260217)) (.fork (leaf 454248047345) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66524279119897)) (leaf 39035280089091)) (.fork (leaf 53795217) (leaf 41743278143))) (.fork (.fork (leaf 470893077275) (leaf 55024167)) (.fork (leaf 66527500755017) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 58384767)) (leaf 57731273269289)) (.fork (leaf 4342091) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4538769) (leaf 18143888236557)) (.fork (leaf 52229017165851) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 87421711769627)) (leaf 55056939)) (.fork (leaf 53330676293663) (leaf 54893079))) (.fork (.fork (leaf 62127843418129) (leaf 4522493)) (.fork (leaf 141304358772929) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4391291) (leaf 121510062301261)) (.fork (leaf 583) (leaf 4522393))) (.fork (.fork (leaf 72022507954179) (leaf 4243813)) (.fork (leaf 107211175518211) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 737863646672391243276268879882)) (leaf 70927023743073)) (.fork (leaf 1247920940039705221736103870584) (leaf 141304358985967))) (.fork (.fork (leaf 55450203) (leaf 53002939)) (.fork (leaf 80814775779332) (leaf 4243717)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 792339655980340863884071403552)) (.fork (leaf 18143888236565) (leaf 127008962797667))) (.fork (.fork (leaf 53565813) (leaf 106115288703145)) (.fork (leaf 53332690001951) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 657)) (leaf 4227333)) (.fork (leaf 4235779) (leaf 467671458581))) (.fork (.fork (leaf 17044108140551) (leaf 47245819920)) (.fork (leaf 54494462076) (leaf 58384671)))) (.fork (.fork (.fork (leaf 4227425) (leaf 70927023808625)) (.fork (leaf 4473315) (leaf 30239321546759))) (.fork (.fork (leaf 4210971) (leaf 89619526868995)) (.fork (leaf 46843117578) (leaf 4473303))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 18144022454287)) (leaf 140200686117039)) (.fork (leaf 99509896388629) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4260137) (leaf 61029808365607)) (.fork (leaf 106114751783085) (leaf 55237185)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 67626341195803)) (.fork (leaf 4588027) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 44964896879) (leaf 54483429)) (.fork (leaf 58384717) (leaf 105015105904783))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 127005338427527)) (leaf 61029942616163)) (.fork (leaf 68727060930605) (leaf 116008879808643))) (.fork (.fork (leaf 94018647187587) (leaf 106113677893785)) (.fork (leaf 96217938911367) (leaf 4374835)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 56351433)) (.fork (leaf 4497955) (leaf 48934106603545))) (.fork (.fork (leaf 623) (leaf 58384765)) (.fork (leaf 35737953542169) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 437468783299)) (leaf 579)) (.fork (leaf 117111747322053) (leaf 123708011454621))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 460288582399)) (.fork (leaf 24740152582149) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 4268551)) (.fork (leaf 140204578824383) (leaf 56629748359175))) (.fork (.fork (leaf 4374801) (leaf 57826173)) (.fork (leaf 66526426865737) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 56924943)) (leaf 69823350956087)) (.fork (leaf 128106594902153) (leaf 4292961))) (.fork (.fork (leaf 122) (leaf 100615582834823)) (.fork (leaf 53778831) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 68725718491165)) (.fork (leaf 85214231748619) (leaf 47830836387863))) (.fork (.fork (leaf 100617059377319) (leaf 4505999)) (.fork (leaf 4358525) (leaf 140204310323383))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 57629541)) (leaf 4342043)) (.fork (leaf 136905641205941) (leaf 12645390409731))) (.fork (.fork (leaf 28039358603267) (leaf 742796666782183246296282071052)) (.fork (leaf 35737953558581) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 970605442699177659059233914888)) (.fork (leaf 4325697) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227345)) (.fork (leaf 54876693) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4407695)) (leaf 841863303177095435342177665044)) (.fork (leaf 4374789) (leaf 226))) (.fork (.fork (leaf 128108608430249) (leaf 55777923)) (.fork (leaf 4424169) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 601) (leaf 141304224751809)) (.fork (leaf 4424129) (leaf 53331750363153))) (.fork (.fork (leaf 51407077454) (leaf 451160662759)) (.fork (leaf 693292364427837485998026178568) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 62129454243913)) (leaf 101717107974313)) (.fork (leaf 140204578660475) (leaf 4473271))) (.fork (.fork (leaf 435992208065) (leaf 66526963769417)) (.fork (leaf 72019286728707) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 4301323)) (.fork (leaf 62127843385361) (leaf 137997233135739))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4538847)) (.fork (leaf 35736342749201) (leaf 99509359386645))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 103916265447477)) (leaf 56138415)) (.fork (leaf 53823291506) (leaf 70926084087873))) (.fork (.fork (leaf 4374827) (leaf 141304224768245)) (.fork (leaf 70925010313305) (leaf 4292989)))) (.fork (.fork (.fork (leaf 4522401) (leaf 43488321625)) (.fork (leaf 138003407855771) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 70927023349823) (leaf 463107498759)) (.fork (leaf 58384685) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 47380054034)) (leaf 114912858317001)) (.fork (leaf 99515801968661) (leaf 62127843418185))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4424117)) (.fork (leaf 1129071441495703231432567619656) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 139104127393965)) (.fork (leaf 121509793800269) (leaf 4407683))) (.fork (.fork (leaf 66527500754985) (leaf 478410187567)) (.fork (leaf 124808194449539) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85218258296859)) (leaf 123709890928845)) (.fork (leaf 443643552467) (leaf 432904823479))) (.fork (.fork (leaf 38790127635) (leaf 4440451)) (.fork (leaf 58186665) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 62128917192781)) (.fork (leaf 4555177) (leaf 101717107974297))) (.fork (.fork (leaf 4358513) (leaf 470624609051)) (.fork (leaf 123705863954577) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 99517815234611)) (leaf 56892171)) (.fork (leaf 14844279480323) (leaf 4505987))) (.fork (.fork (leaf 4456857) (leaf 96217938927759)) (.fork (leaf 434515632827) (leaf 4522453)))) (.fork (.fork (.fork (leaf 58384713) (leaf 41877512257)) (.fork (leaf 655) (leaf 53332555735117))) (.fork (.fork (leaf 54663675) (leaf 91818415939715)) (.fork (leaf 69823350956063) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140204577906811)) (leaf 74225826193411)) (.fork (leaf 57613155) (leaf 4571553))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66528306044981)) (.fork (leaf 57645927) (leaf 53221707)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 52228882915351)) (.fork (leaf 141302345244833) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 457201197817) (leaf 4243757)) (.fork (leaf 110512261111943) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 643)) (leaf 822024830477183337389646970892)) (.fork (leaf 4571529) (leaf 55417431))) (.fork (.fork (leaf 106113677910161) (leaf 127008828055651)) (.fork (leaf 4424149) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4473257)) (leaf 69827243728959)) (.fork (leaf 4456905) (leaf 4465183))) (.fork (.fork (leaf 4506083) (leaf 80823165411331)) (.fork (leaf 99509627953173) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4309321)) (leaf 42336097181701)) (.fork (leaf 53008689) (leaf 47782756376))) (.fork (.fork (leaf 54352341) (leaf 66528440164439)) (.fork (leaf 66526426767385) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 4407763) (leaf 35736342700049)) (.fork (leaf 473577759523) (leaf 4374811))) (.fork (.fork (leaf 58384665) (leaf 4456897)) (.fork (leaf 58006419) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 54843921)) (leaf 58383297)) (.fork (leaf 137997233119323) (leaf 476665144109))) (.fork (.fork (leaf 4588005) (leaf 139103053717709)) (.fork (leaf 4309265) (leaf 57072417)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 46440415236)) (.fork (leaf 76425118900227) (leaf 4292929))) (.fork (.fork (leaf 31339772813353) (leaf 55990941)) (.fork (leaf 55253571) (leaf 457335431929))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 871577492225609516479219892256)) (leaf 112707257376845)) (.fork (leaf 58022805) (leaf 112706183602245))) (.fork (.fork (leaf 52228882915343) (leaf 46732801155093)) (.fork (leaf 62129453998121) (leaf 4325753)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 141304358985919)) (.fork (leaf 55530505150469) (leaf 441898509007))) (.fork (.fork (leaf 62125695672361) (leaf 136904298930389)) (.fork (leaf 955748349207967563039883952259) (leaf 53332287234073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4465183)) (leaf 673482905652376172523805573128)) (.fork (leaf 575) (leaf 120406925860891))) (.fork (.fork (leaf 54696447) (leaf 125907840344261)) (.fork (leaf 68727329169461) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 106114751766697)) (.fork (leaf 130303739076653) (leaf 53614971))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 131405532487823)) (.fork (leaf 1247920940039705215139034103928) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 931005867666333557036501762104)) (leaf 4596271)) (.fork (leaf 4407767) (leaf 50467438656))) (.fork (.fork (leaf 43756789853) (leaf 53746059)) (.fork (leaf 5014110) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 812149115899509319876720771140)) (.fork (leaf 935920755438411884356153589818) (leaf 478275953455))) (.fork (.fork (leaf 4571573) (leaf 4456873)) (.fork (leaf 639) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 110512261243017)) (leaf 134705544077493)) (.fork (leaf 70926889607261) (leaf 139104933028021))) (.fork (.fork (leaf 4407727) (leaf 62129722466349)) (.fork (leaf 55401045) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 4399639) (leaf 4309293)) (.fork (leaf 53332287348809) (leaf 4391293))) (.fork (.fork (leaf 56548065) (leaf 56627600613383)) (.fork (leaf 4309253) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 112705378295877)) (leaf 671)) (.fork (leaf 31339638497305) (leaf 460154348287))) (.fork (.fork (leaf 58384741) (leaf 66528037642343)) (.fork (leaf 4505993) (leaf 4555237)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 123705863905425)) (.fork (leaf 70926889525345) (leaf 466060649233))) (.fork (.fork (leaf 44535388905489) (leaf 792339658304644129070137147424)) (.fork (leaf 1158785629363639204299945443412) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 123705863938201)) (leaf 123709622509769)) (.fork (leaf 827006209980988204657079271438) (leaf 57252663))) (.fork (.fork (leaf 107213323526147) (leaf 172)) (.fork (leaf 635) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 31339772813337)) (.fork (leaf 4522431) (leaf 455858856691))) (.fork (.fork (leaf 57056031) (leaf 56498907)) (.fork (leaf 46732801122309) (leaf 4260159))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1105924)) (leaf 250)) (.fork (leaf 57105189) (leaf 58384719))) (.fork (.fork (leaf 70927023808577) (leaf 1005262323854377006304043515926)) (.fork (leaf 68726792233005) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 851768033450220264447797690392)) (.fork (leaf 56908557) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4243837) (leaf 4424081)) (.fork (leaf 69827243532351) (leaf 65427854876743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1158785629363652716749034913876)) (leaf 4210959)) (.fork (leaf 44) (leaf 55810695))) (.fork (.fork (leaf 110511187370119) (leaf 467805692693)) (.fork (leaf 54532587) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 732911280207620468745741565960)) (.fork (leaf 4538777) (leaf 4309289))) (.fork (.fork (leaf 107211712913411) (leaf 35738221977645)) (.fork (leaf 52822711) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 473711993635)) (leaf 85218258313243)) (.fork (leaf 127007083520135) (leaf 136905775325399))) (.fork (.fork (leaf 450892194535) (leaf 72022508003331)) (.fork (leaf 668530540958600925356459376646) (leaf 4358445)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 55827081)) (.fork (leaf 4276533) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 106115691372719) (leaf 139104127590573)) (.fork (leaf 114912724066449) (leaf 1208304440598833875863278780520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 29139004465157)) (leaf 445254361817)) (.fork (leaf 464852542219) (leaf 54319569))) (.fork (.fork (leaf 4374829) (leaf 14844413698051)) (.fork (leaf 80823433846787) (leaf 52642485)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 1129071441495734758279361364040)) (.fork (leaf 437334549187) (leaf 123709622395033))) (.fork (.fork (leaf 4440533) (leaf 62128917192721)) (.fork (leaf 4440531) (leaf 4342041))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 70926889590881)) (leaf 452368769771)) (.fork (leaf 45636067449) (leaf 4407687))) (.fork (.fork (leaf 123708011454609) (leaf 136903761928345)) (.fork (leaf 99517413531813) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 54335955)) (.fork (leaf 130) (leaf 55974555))) (.fork (.fork (leaf 53330676293661) (leaf 4391245)) (.fork (leaf 4530727) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4276569)) (leaf 52231030431771)) (.fork (leaf 99516339658901) (leaf 99513654517813))) (.fork (.fork (leaf 16079800114231795843) (leaf 69823216672799)) (.fork (leaf 139103053652125) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 55433817)) (.fork (leaf 136901614297269) (leaf 67627683438643))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 134702322065461)) (.fork (leaf 45501833335) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4456849)) (leaf 473980461859)) (.fork (leaf 88521223381137) (leaf 54155709))) (.fork (.fork (leaf 95111044505613) (leaf 53401953)) (.fork (leaf 123705863938193) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4538755)) (.fork (leaf 665) (leaf 4473337))) (.fork (.fork (leaf 4276505) (leaf 58384657)) (.fork (leaf 629) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4456841)) (leaf 4456879)) (.fork (leaf 55528894341157) (leaf 53188935))) (.fork (.fork (leaf 67626072629275) (leaf 4309291)) (.fork (leaf 52883652708) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 4391265) (leaf 455590388467)) (.fork (leaf 464449839883) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 134702591025205) (leaf 62129856897103)) (.fork (leaf 4587977) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 56515293)) (leaf 4456953)) (.fork (leaf 911196409186092210184164016208) (leaf 4243755))) (.fork (.fork (leaf 100616656707719) (leaf 4235779)) (.fork (leaf 35737416605737) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4391281)) (.fork (leaf 101716972740661) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 55530236715013)) (.fork (leaf 4440573) (leaf 68727732084829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 137997098901595)) (leaf 85214231765019)) (.fork (leaf 1049843277800734667185862017064) (leaf 4260121))) (.fork (.fork (leaf 42334217805837) (leaf 4227441)) (.fork (leaf 792339658304644129070137081888) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4522465)) (.fork (leaf 69826572574823) (leaf 88520417992841))) (.fork (.fork (leaf 88521357598865) (leaf 871577492225609515379708264480)) (.fork (leaf 139103322218701) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 33538661785629)) (leaf 53332287332425)) (.fork (leaf 4489725) (leaf 4342021))) (.fork (.fork (leaf 48453926946) (leaf 4358465)) (.fork (leaf 4407703) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 54139323) (leaf 4325657)) (.fork (leaf 101716973494325) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 461496689413) (leaf 1129071441200555326253214793800)) (.fork (leaf 4260161) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4506057)) (leaf 124802288115811)) (.fork (leaf 4530727) (leaf 56335047))) (.fork (.fork (leaf 58384681) (leaf 117110136316053)) (.fork (leaf 1267728283084202655529647472768) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 4588029) (leaf 136903762026697)) (.fork (leaf 52212482138) (leaf 123708011454623))) (.fork (.fork (leaf 35738356211743) (leaf 114912858316945)) (.fork (leaf 98) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 7129)) (leaf 4555235)) (.fork (leaf 56187573) (leaf 452637237995))) (.fork (.fork (leaf 53926305) (leaf 68725987057741)) (.fork (leaf 54303183) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 673482905652448238364382052360)) (.fork (leaf 4424105) (leaf 70927023743041))) (.fork (.fork (leaf 92918464454791) (leaf 437737251523)) (.fork (leaf 114912455172233) (leaf 4505991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 66528305913909)) (leaf 99513654485013)) (.fork (leaf 61029808365639) (leaf 4440499))) (.fork (.fork (leaf 62125695672337) (leaf 4342113)) (.fork (leaf 4522421) (leaf 57990033)))) (.fork (.fork (.fork (leaf 54860307) (leaf 56630151028807)) (.fork (leaf 70927023611969) (leaf 92919001391241))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 134702322573365)) (.fork (leaf 56171187) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4489665)) (leaf 54122937)) (.fork (leaf 439213826761) (leaf 679))) (.fork (.fork (leaf 4571561) (leaf 42414448713)) (.fork (leaf 29140078370853) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 38655893521)) (.fork (leaf 101716973658265) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 58203051) (leaf 732911281978507899821858521096)) (.fork (leaf 51944013910) (leaf 124806046703747))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53332555702301)) (leaf 66527500640329)) (.fork (leaf 106113677861009) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4227393) (leaf 4538835)) (.fork (leaf 123710025162959) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 53582199)) (.fork (leaf 4358441) (leaf 42951385169))) (.fork (.fork (leaf 70926889525313) (leaf 140200551833775)) (.fork (leaf 4210987) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 54499815)) (leaf 95115071070253)) (.fork (leaf 66526426865689) (leaf 124808731320451))) (.fork (.fork (leaf 106115288719541) (leaf 43085619283)) (.fork (leaf 139100905971885) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 35737416605713)) (.fork (leaf 48856629288) (leaf 4456951))) (.fork (.fork (leaf 453979579121) (leaf 139105066262651)) (.fork (leaf 43432789811215) (leaf 23641312026627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 118207768879239)) (leaf 653)) (.fork (leaf 95115071037453) (leaf 43354087511))) (.fork (.fork (leaf 53330676293657) (leaf 141304358969537)) (.fork (leaf 4227373) (leaf 56154801)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 72018749874179)) (.fork (leaf 100617059360903) (leaf 72019286777859))) (.fork (.fork (leaf 130307497500845) (leaf 112711552966797)) (.fork (leaf 911196408632676376074215096368) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 585)) (leaf 136901614280857)) (.fork (leaf 1005271995260933923337441165334) (leaf 85218258280459))) (.fork (.fork (leaf 4424185) (leaf 1158778375661147563935220793428)) (.fork (leaf 645) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 4506029) (leaf 85221614641283)) (.fork (leaf 48934106505241) (leaf 140203773255855))) (.fork (.fork (leaf 113811198697607) (leaf 4342033)) (.fork (leaf 72022507970563) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4374849)) (leaf 931005867666333555936184696888)) (.fork (leaf 54430859288579) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4325757) (leaf 69825498701855)) (.fork (leaf 86322065793051) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 55794309) (leaf 463241732871)) (.fork (leaf 68727597867061) (leaf 4309323))) (.fork (.fork (leaf 55614063) (leaf 70926889590897)) (.fork (leaf 57731273482279) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136904835899561)) (leaf 18144022437905)) (.fork (leaf 136905775308983) (leaf 53328528793617))) (.fork (.fork (leaf 99513654485029) (leaf 4473289)) (.fork (leaf 4301323) (leaf 4227369)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 96218610196615)) (.fork (leaf 140204713140347) (leaf 43891023967))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526737)) (.fork (leaf 53332555767885) (leaf 112707257475149))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 89619258433539)) (leaf 30238650343447)) (.fork (leaf 1079557465668652625655670014100) (leaf 17044242358287))) (.fork (.fork (leaf 56367819) (leaf 124805778268291)) (.fork (leaf 4309361) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 154) (leaf 110510650499207)) (.fork (leaf 112711552868493) (leaf 4489647))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 121506840682651)) (.fork (leaf 87420906365063) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 841863304062557166928214392852)) (leaf 4440493)) (.fork (leaf 136904298930329) (leaf 475188568873))) (.fork (.fork (leaf 4571585) (leaf 757673105447744466510940487698)) (.fork (leaf 4407731) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 57731139264581)) (.fork (leaf 473846227747) (leaf 58384753))) (.fork (.fork (leaf 4522423) (leaf 4227453)) (.fork (leaf 436126442177) (leaf 693292363247137775041065943048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c4f54a6d807227aa535c83713d529a62be89ea94cf0a7c4f54a6593d6009c1154903920627aa531c9eb0b5608aa530c80513d5297e2a889ea94bb09cc4f54a5b8d2227aa52cc3d513d5295e07f89ea94ab1d1c4f54a53891627aa528c1a313d5293e18689ea949b27a42dd89ea949727a416389ea94931bac4f54a4793d610dc4f44a4593d6057c4f44a4393d61eb44f44a4193d613e44f44a3f93d608544f44a3d93d618ec4f44a3b93d20e0c4f54a3993d602b44f44a3793d620444f44a3593d620f44f44a3393d6081c1154a3193d618c411548e391c627aa517c9eb043a27a2516c38b13d528ae40d89ea9453158c4f54a27851227aa512c5910319288e4f9810094431a2c489823893bf277c4ed8857005611ec131826d03ee05242ce89e293db19b44f5890311fe27b250ec9fd08621b8c404848f106a279a50fc7410ac210f450d849106fa287c4ed885713be26dc0fb81491416167414b89e3071209b4165847b042204140988a1c943f098c17f891104d928762958a10943726dc2648a129433080431789ab135e1ca250bc9b90c16035c5084a15899226e4509c6651423243c1834a0f911a224c44b88990be1282e4ed8857127a24e40fb81490b3a2782506c8c1141a22fc4bf898314161402506c9811039282e50385b103b220242478834941322fc1ba80291405281e3ec8a07110e22243ae83e500d60eaa503c9d90e36034432e806b0eba223c1f24a0593fa28142188809091e1b8c4f3883503b201ac4c183e4940b27f437188bd140725fc28049fd8aa60694500c6b903b21f644ff8a011112223c4fe4a019402090c30386b90536076440e806b12b60f92500c0d107561c6c4ec88870eba254c4aa83e5103a149414d860693ff222c44889fd909627643ae89fb8cba1c6a4fcc26305fe0df24fbc1bb0ca527d644688930be2059a4f9c3750582039c30d884f095202dc3db80cb0e1d27c64468893109627643ae80510e3619744f7c33d07c927b60ed805293d31f4c4f449eb8a4227a630c835293cf279c45d89811039279e4bf850093cb0d9449a862893c724dc49d89e186ca271431449df8ff227763c989db90ae0ac24ecc5910945275e15a844a93ab138c22549d383f2112a4e8c6250895273e1b0844a939b15b422549cb838e112a4e4c44b045a05d24e3c44b0e0a05d24e2c44b05be05d24e1c49d0a1527060d7850a937f17ac28549bd8b9219324ddc64d0a060e5a4dcc64d016a0e5a4dbc64d10420e5a4dac64d0d4a0e5a4d9c44b05da02fa4d8c44b002202fa4d7c64d0c9e0b6a4d6c64d073a0b6a4d5c64d018e0b6a4d4c64d0e160b6a4d3c7ed0a1526963a8850a9347124c28549a18bbe142a4cfc3150a15267601f850a93370c0428549998a160a4c115499785b6024c326499585b61fdc326499385b614fc326499185b60984326498f8f0202fa4c6c073017d262e2df80be93130b2405f49878de202fa4c2c0bf03621c024c1c0bf063e1c024c0c0bf00921c024bfc0bf108a1c024bec0bf0caa0b6a4bdc0bf07420b6a4bcc0bf01920b6a4bbc0bf0e260b6a4bac5af0a1525ce15f850a92e31b84285496f85b6055405f496d85b613bc05f496b80260b6a4b4c87105b5259e2de82da92cb0b6c085800092c70b6c3ac800092c30b6c24c800092bf0b6c0d5800092bb0b6c2f2800092b70b6c18d800092b30b6c021800092af0b6c41f800092ab0b6c2c1800092a70b6c151800092a30f2c0ba494f81e605d24a6c48302e9252e2b8817492931f1c0ba4947846605d24a2c17510fa112a4a1c1750b9e112a4a0c2d302e924fe0ba87bb089524f60ba8223089524ee0ba8391089524e60ba8827089524de0ba8291089524d60ba86ad089524ce0ba86bb072d24c61a5822a925f01f4115492d8a6608aa495c255045524a6338822a924f1f2c1cb49258a2a0e5a491c237072d24863288396923f0e7c1cb491d8e1a0e5a48dc455072d246627f8396922f0e5c3ad864c922b0e5c250864c92270e5c364864c92230e5c20b864c921f0e5c1a8864c921b05d40838700921705d43a98700921305d424a8700920f05d40d48700920b0e5c10f80009207219c1154901826e08aa47fc783045523f6267822a91f7078c11548f98c2208aa47bc347045523d6115805f0a1523ce11587c50a1523c6286822a91df08ac117850a91db08ac1cc850a91d708ac227850a91d308ac0bd850a91cf08ac170850a91cb08ac05c850a91c70ddc11548e188761c0246fc1630e0123763d8870091b713f438048d984321c0246bc63f0e0123561c2870091a702bc38048d1902a1c02467c5850e012336152870091971c0430980be91931c0403d80be918f1c043f380be918b14c438048c38e0219bc05f48c18e02038405f48bf8e0211ac05f48bd8e020bd405f48bb8e02006c05f48b98e02217405f48b78e02109c05f48b58e02043400048b384560a6428548b1824e08aa457c777045522b60e8822a91570cd411548a980021f3c38048a78002146c38048a5800208f438048a3880a0002450c60d0001227e00083c505b52276000873905b5226e000847d05b52266000802d05b5225e000856b05b5225600086af05b5224e00083ef05b52246000876705b5223e00084af05b5223600081c505b5222e000832d05b52226000805d05b5221e00087c305b5) (ReplayFast.packedGroup 6 0xeba5f1c6870a2203d25f0c71d14b212925efc7750ca52f760fb854097b7053436887be97b326a44d581ac97af0a0443c89bc97ab050c3f94bd3957e269c17e844096ab0b5437d4a21852e2d740d9813f04ae007c2758745144218ac50f8b5497a327144fcc36513f209b25e7c88d11122b125e6c323179718241464bc9922209b2571c3c115c614025e3c01d0a2621025b5c74109222dac1be4b61871a2d84167493785e202825b5c9c916d624d449b862904da2b945a2c2ff03ee098a5c3c6a1170e1eca5b5cb6b16892f16537887e9783108c5e04bc387860d745e0c4e10da627925cbc911121e2e5a5dfc61701c52ef6132800512812eee391843c97732e741be84910e812ede2898b3c942326e459c8a10976b2b3443f4bb390d6150404d4bb1887205fa5d7c3f90ca52eb650d843c970b15cc5c24bab95ba187a5d4c4d50ce607325b3cb670e812e9e387865708892e9604d836513b6150259ecaa50b422ca25c2c4e5163d2e1e50b8741170e24d449b8b9d170a0df414b849116792e8e50a843c970f1a843d98a17084624445c38ae9052e2cf650a8b3c970b2724314826d0e821b4c2ee835d17092e861e18629173f1b4c1ae4b9d884607dc13182ff04d92e361d88b8d09912e6e57484c907620b2c2b08389087a0a5c3918b870c152cde22d8b36966b05ac59a49df93be005250ec1f114392d765ae821a96732ce429549e1884627825c0cb810e6d2e66406886b04d92e5e4db83070e8209b406b886b0c1620342ee4b9584722e4e2438602961b2a844e18aab0e762c341338b9185aa12025c7c3db00052e36136874117170bfc5b34b8996fa2d3a5c3c9c706ca09b43a084e10bba2e161e1886b10192e0e36d8368970318a4369862296ff044416e4b7d959626ca5bdc2d50abd2dae49d89c713920d943148b6b0e81278e211835d09c21b4c4f14b79878627861ae84e10da62782594ca7f16512b1656285e896ef0b543f24ae995d209b25bacae904d92dce12e85b0968b2d141364b7188220eda5a8c5a316a12dbe3c682ce96db085c40b4b6b95ca1244270837d078616d25b4c5dd0c152d9e1be8490961f2c3c3db4b6595421cea4ffca7d13fd2d8e178825296c3044c02b878c96bf20644234b5d90ea277e1258b3982622ce44ef821096b70f643214b4f813e1b6c5a7872e96b3168c3154b5786ea0b0412e8b4b9696136a5aac5a306422d4e26a83b696a307f403149dd85fe277404d4b4f89aa1e1c1db81210b4627ac0fe823500c527ae41589eb0add2d3632286a89697015c38781130cae11141c64b49871a044c02b4b4785e204ca5a2c9c706ca27e63a089db13f212424d9c97d135e26cc0be4b4381ae1eca5a0c7b7167f186c05b84a9109d2cf621e88189677199421e4b39820a1d02594c06510822ca43004b378a0a2cd641181bd0b2a0d5c50e4b3390961d72598cae30782186c42784a9016e1edc0658603033e121c25d83a30cae0b442228645071a1aa4089832b00ae050c26d87f304ba00a42d883751012040424789e70efa27bc40e883503b22c1c5038239111a212a597c72f0db52cb621c8176965728c455c8a57123f214448f84aa96531a0c1414b2794fa05c2592c1eb16471c3c0c086570df12c6658c88870eba0eac50283c10c36213c25480b70f6e032c3874b2192860cc258fc71f11d6091a58eca7f137226dc16685c30502204c34e847f14e225b44b7899a92cf11244b38226963722ac55782ad11a3050446881e89633276438d80d1140a0f0430d884f095202dc3db80cb0e1d2c5e4fe881c962b186c387884f1627032c25487b7016d2c464a983e4961f032c3874b0d959a08d43ab8a7902392c1616e8b0502d127fe54c86fc93df22544f789fe9617298c122866d064d279e2bd8311091e20242d889e69613137c37e4b0792b2257c5034b058f5e0612581c2d511052c0621c845895ff166c0f44afd8d06066a57dc55f05aa003257cc88315ef0b5443b4af592c6257c40e889513fe0f9419e89e70efa16c42bd8af39012123a4fec83503b1287623b8a1d0e62055c4fe4a1d943a059c0ec8af192ae25745034a138992284a577c36504da276c576c26305fd2bae572862895d307dc13182ff06fa12443a04ae7878613841b24ae590ae16724edc9db029127764ee809495c71b8c4fe4a018e9a2802570c0890fe12b7e29c825a95bb19dc1dd4adb88e6065256cc2fb00492b5e43285a895ab0af436f4ad3885e054a568c7a509d92b3e100862e959b0dbc0524acb9006153a564c2710d1d2b1e1e980fc958b0c2c01a4ac3906215da560c3fb02512afe3bc84bc957b07543024abb8672019a55cc0cd0e2d2ade174800e956b21bc2dc4ab3858a1ba2558c43502b92abe3d584f6955b084c31c49e9886627a2555c15913d12aa63d389e8954f13c44f44aa5841a27a2551c63313d12a864f4834f0a152a7e4f480850a15269e4d389e8953b11bc4f44a9b832227a254cc2f713d12a5e01089e8952b21844f44a938b4a27a2548c2bb13d12a3e36e89e8951b10b44f44a8b829e27a2544c23f13d127ae4f4865913d52a1e4f4818713d52a164f482e713d52a0e4f4886d13d52a064f485b713d529fe4f486210a1529f64f4835b0a1529ee3e689e894f3145c4f44a77847627a253ac5910e9529ce2c8848c94e316441f182da94df)) (q (ReplayFast.packedGroup 6 0xa5c143874113b6098c5e486f3006210f440c88470c2e1cbc36d809f03ce1ecc5cb83c3139612c4140830312fe26bc4d4896312be155c35e83df06ca048427089eb08462b9456887c10c521c3c0b38b310a02147c55b886296b725fc4b2893906ca2fd430180330a9a10a423680830b1624f4387862916b62b943d984e107862e5a5adc985130626043508287108e0a5c30b88bf02ce1cbc28086db013e2cc25c6c9111719279e28c82d095d324fc49e893915d1247656f841f123a1662605c0e718160b041ba810113ce1df44ab895d12c2281c4f7881d03b220d42aa8b5a9817059c1e08431101228042aa864297972f2c19f4a1392ca283c11c8a1301f624e449e862b1816285460b862915ca24445ba4c0b9816168a59ac0cb166926ce56f8a471476214a565cacb0e0e26ca5f2c82d17c9286e4898a1a980b2434483892d0886100a4b4c83509812e2e3b08b8b0c021a0c289828312d12d063fd85fd11e1233e3af83e904ca0d7c0f286a30376014c46988cf1189282e25683e8981b30343be4c15933e26744d088f3139225143a08c1512ba26745058b410e1e032c3db80b70952213c30d8c0501ce0b3c4f389f30efa27ba4f9c95712ba281c0ec8961103a20d45a089f307b2045c479891f14ba202c3214c159222305450b826d052e2e1c42386170e5e1b6c04f8a0f12ae2fbc60183330ca62fcc2ee880d10d60f0c0c789e09683255c08b8b410976267c4ce88f313921dd4329870f0cae11141c6811300ae28344b28a0f0472180c243809f0db61cbc30b8847133e2d043ba8653103210f460b818f12ca283c11c8603090e027c36d872f0c2e211c40c843d182e24ac50882cb07120c8426a867311e626744cf8829134225844ae8957140e2b5c5058c0f0aca27dc5a084bb12ca283c11c8603090e027c36d872f0c2e211c3878657088a0e34089805709b619ec3ba865314c627241ba8a09058200a414b80e717721e341678a5700a60eb450149f7968212ec3878657088a0e3408980570eea194c53185d50dfe045c4fb81d9132e264c60c8adf1836295c48f4c1b859e28743c6884f01ce12a44f380b70efa1be44f7881d106a123c1ec8c1b064e014c55e8a3d149629645278b210c860604569827f01d60f440508281065205bc5f38ad908c22b2404780550e920732506c297141a039c3c682cf14ae247a60bcc171429282e08083750582039c5a084bb133e267438789f30cae1dd42228653071a044c02b878d059e295c4798117123d2ee65a0881913e610f43ba8a150ca6063c60bc91117a127de5a084bb12ae25745038961133e26744d088f315c2094450b8829183215943878c0f0cae0404222837513e60e3416087750226039c329805714c6136c3c6867b059e00a452b805313ee234c4bf8500942f2594507823912ae25745038961182a2e1c50b89c9182e28544888bb8982f10f414b8b87182e211c351861706be1cbc1f486db013e25945078239090e180c4ab8c03180a194c1678a57123d285e42385650c2e303c39781010db6027c243860313e53056488826d12ca283c11c89571846305430183c3090e21ac04f880d0db6285c39787b30c2e2dbe350884698332d0425d899f133a23cc4e4811710521bfc0a2870f0cae11141c6811300ae30644ab8a0d1846039c5b78965141e08e43018487013e1b6c3978617108e1a843d98a17101a282c52b891e9417194c3ba8a13127e282c48f826d14be2eca60cc297182e10f44888a1517a224ac60c4c1792ca283c11c8c1716252d064b28a0f0472284c07d8939127e18ac5e885a3142a302a589c95712ba281c0ec896112ca283c11c8b13103a20d424789c90e1e2d044b28a0f0472255c60e4c23941a1c3c5a0cb4101cd307650682971032211c30b872f0db6027c2438c030c06194c6028c1d059d308630b872e983f238c0df4c1d94c6295c0298c1b875a2ff260cc0d5123611824eec9dd04d9305e3018819090e211c597c09f0c2e2cba589c9c9117623044f7870f052e1df440c857b108e123c30b8bfd0e5e039c36d861b013e2c4a50bca170bba1d0260ac939127a2782609c3cd147615225f4cab917d1304645e8bfd01ce186c42784a9016e1edc065870e981f00dc1ff812d13de3036188881c943713241d882cb016206cc09f8257003e13ac3a2868b0c5608e42d18a1b18170edc21e84d50ac20c82604c0d107561c6c3ae888713b12ba65748b9d97a22baa509c9651372283c5088239059603ec31585a3076e13541908561071210f414b8b6b1425278e4f18b9c980f18241914c05943a213c25480b70f6e032c3874c03833e1dd458c816712ca2fbc11c8c01890e073a5ffc3c3120e242c49c893d141627842a08229013629ac0bc4b499692136a4b4cac3108225a424d4bfd901216c45014b13890e213c3018b12923f2ae4471891e97f72ae4471819d14be06fa5c5ca7f0a2601925e4cbc91716286a5fcc92b05e60352576c93f14162bb41364bf7833e12ea5fac9591632059a5f9c965141e285c11c87b306120a1c2a6858b0852020c2364bf180b228f436549e59392271c4edc1f713b62b944f24b4181962d025f7cb370e1d2bfe480865f15fd2fb64ca899312ae260c4bf860f03be164c556841897d7013c29e81de97d31adc4ff4be787262a1c3de4be1957e298c5f04be58c3a) (q (ReplayFast.packedGroup 6 0xf6c31e8a7099b70f6c1504cd987b617d266bc3db06e5335616a82e51379334e059871914913346059811b11e1231605986c31189333e059824d14493336059881e999702cc2b44cc9816606d24a0c7ef0e122502663c7ef0ed623c2590c7ef07ea2c82662c7ef03b9330e3f7856699831fbc1474a8988a6074c5444cbf88a61a044cd4cbd88a605845384cbb88a619f265cc453040532de178865b113532d617880c299670bc41b34cb185e22132657c54703ca2312656c54709b132ae2a3842a995312d40e58b20994f12d43928a24994b190c10282769947190c1ba83d89403190c4048a00981320742b28311025925a640e856512d230224e5c6830ed2272a650c683001626f264fc6830fa22a2264ec68308fe266a64dc6830aba29c264cc6830735278644289e0992f1acc5904c958eda2c82649c11f164132462ff8b20991f17545904c8d818a2502645c451128132260e488f0990f0cbc4784c8587da23c2504c7651411320e09c88c4990310344624c7f8cce289263ec465144931ee02d8a2498f304644e54c77852a272a63ac3f1139531ce38889bc98e314745444c6f866e2a22636c4fb14e131ae0c587b298d31b6c04f4c6787460b42632c7150889318e07382c098c30dd40804a1d909e28724fdc3ff13f52b363be89fb867a27ea50bcab9142d2f1e5618bc6976f2b0c48a89c1176d2f8e55a8be291a32abc4684bc5959a2f1262fcad700a9317655a87fe98b72b442654c5995a204d262bcaaf0d8d2aee55d848898ab2ad43434adf95be107a629cacd07e5314656f8648989f2b343584c4d959a0472625cab50101312656780dc988f2b0c18e4c4595862102621cac3035931065618044987f2b0c24d489b91360ea261ecadf10a530ee4cb80aa98732b7c2844c3795be02ea61acab70dcd30ce56b886298632ad407a4c2f956a09a2616cad7032530ae56b847098532b5c17c4c27958601fa612cac30fd13076570831696272b5c2d34bb395ae008a5f3caaf03d1306e56184d298332b0c30a4a03922a1bda5dccaaf0f11282646486ec93ef2abc2094c0f955e135a506caaf028127864a28684958f2b1c1054bf394fe019257acac30bcd2cc6557816895cb298c5724b8791f2247a5ffcacd17fd307e55c8c1e97b32b0c5ec4b85854e2e12595c8f9165527fe55c89fe93db2afc4f649eb959a27aa512ca3114492c865328b2097e32b7c5f84c13956a304a4a4cacd0e06291c2264b1b92022c6a5f4c9a517d12e6e4888b9a981b30341924a1791c6297442849f382421e1c3974ae5957e014c0f684a497fb27bc247896517fa09740b34b5795761a3250acabb07a12c2653e8ab903ae2c2257bcaf70df5284650882cb0ac20e2421e829716d62852588c2d50c592cce0f08251182d223e06980db01e930262928243075630244478889166530265888c0897ab1914354832b17a92c6600f825713cb04fc5c6c1b316bb2d7405882cb171a098c4f283b11632132259bcb370e1d254e165838893fb162c5c9c083144311b45f7c4290a9a27664ec833317dd286e092889d913a286c5748a2096332ba414b489d96d6286a4ecc0330c060c244ec49f593ea180c2438963113a08e24fac9f512aa2c624fac96102cd27664ec89f5111a212c58c49d997ea08e24f1c5b513c60f0a4afc95f172627624afc95f13fa08e24ecc9d912a62c624ecc95d02cd27ee4fd89d89793222c448805093b727c40808375058209744fa49f193e222764468893112e0c924fec88d11260142608cbc11822123a5e0cbc113fa22744448b9697832254606881c972f212c5034bf592ca2fd2606cc0d172e02fc3c282da972f2e5c38086d9017d2e5e000879d05b530366068b97000213a416d4b978e020ae405f4c0d817e04ec16d49f1912e226460689f093eb225c44c89f496b72b7c11249ef960e07644b1895f0af620d43be89ef1039305e60b8635182e25945fa860300661534214846d0106162c4c28b5b052e0a1c3d98b9707862f042ea82d910521d044ed8263179210f440c88470c2e1cbc36d809f033e1dd425d836903ce15044e584b105020c0c4bf8b0703b2258c4af865316ae25945fa819f0eea194c5cb83c315ca13841b28a63135e26a40c7892b13e6285c4a4838102422e1c4f5809b15a20c6452d841f1002018a5abc6290e1e195c222838d0226059c02b8b571662136c280825d15ea20d41ec8bf312ca2fd43ba86d70ca52fce5f98a591016190a5f9c3bd14c62adc2f94a0592b2302450289650782059a601cad90fd527ce56980cf164229bc0904c179316305a5e0cbc106b92dd612288fd064e23845ba4c1792ca2fd430180330a9a10a423680830b1626145ad8297050e1d044ed826317921bcc01887b3172e0f0c60b84250c522b9427082f306c9305e4b28bf50c0600cc2a6842908da020c2c5898516b60a5c143874113b6098c5e486f3006210f440c88470c2e1cbc36d809f03ce1ecc5cb83c3139612c41408303182e285c4f98628942f2b9450b84e112560d925c3c9af1352048453d8aa707e5285e1ae89af13522b9436984e10baa0d945328b21149a29bc0908a7b07e527ce5cb83c312fe25944b1895f126a0d9438784e108461f0426e81671662140428f8ab700452dd632f878f0045305e4b28bf50c0600cc2a6842908da020c2c5898516b6) (ReplayFast.packedGroup 6 0x2c1c45d8963181237946c08b9917ba108c2fd88ad15fd2fde6c280db1ada328c5af8d0518422d246348bf7174d361650f832117ea227c51089f31b0a2d7a5c8caa716c5337e1e7890117712d8e1818b6301e2337c5c883c9153e258c54b89d304be1cd460b84cd1a6e266454449d3952e31245ad89d3099a305a4a9c4c91bca26dc4a94de791f60d8c2304de597ea227c5b789fd184236126f1c9af13522aac6294d45888631ea544ca89146a35126c0c9b71b0137864878b3a9bbf1c7452c8d231bbb31746edcce30d4537660fa8d0e9baf27040308d0a989326bc4d58c489bab358c46088bf158625fc67e4c55945231526e9c91117a213226e8cae90991373e47d88ff1b8a2d826e6c55708d2323a6e5ca9b1a1d372620a8d1694e3260c4c08a709587328c5614dc78f22343a6e2c89d174d370e6e18d5d15e625fc67f4dc392fe2b8a6e0c561121e2ce459d8b6b099136fe36b818f173936f60eb877b194625a26ddc9d9184226145af4db9915621cc4684db788ba1d8411a8c4313d61a245be4db592fe2b8a6d9cb9916d136c64f989d89853147c6144daf94b230c26d6cd4300e22d026d5c99312ae201c2e98d131a1e09d45394da9925a32126d3c9311779356657983ad1ab136964ce8da39536259a6d0c88b1122212c68649fd930a27f26cfc73f1a75367641489310aae10046478a3d1a45366e5878a1c9b3322bc5168c7a942315845088ae91745365e4cb899301d628526cac2f3191d2f0e2118bc29b27361c6c58d9115d22d7a6c8c9b91803243c6004d8f98c636365878b3e9abb255c5e08d5d111622446864d8b937213244a9c90f12a536264dc8d809b0f283c4ab8b6f13fa30846118d8598d22d2a6c0cb691b01360e4dc8d7b1b03243c5a14d7f942625fc6b64d7b96d2354e6a9893f173135f66b188c1117e35f46bd8d5c9afb22fc6ba4d7b994635e64bf8cfc9aef241c4848c2d0bb230aa6baca0112fe2dca6b9c90d120e24b42014d5b918222fc6ad897f1aba2b8a5a5c19f172a12ec5a58d549ae327bc6ae8ca09adf359c5774d6d9ac622fc67e8a0119462dcc4f78d5f96922d646af4d6b927a24e46b4cbdd174a359e4e28aea9abb25846ae4d65913a2e9c5a488bf15e6356c59f8b0f17be284c4adc97f16e525a64b4895b0aca15ec096495b92aa256c5034d6393ce19ec5ea8b491ac3284c6afc4bb174d357658b8af09ab72bcc45f8d5992fe33fa6abca931a25355645f8bfc9aa724f449c842316f135466a888bf12fe2dca6a8c8c115e62b0e4c18981162e2e5a5bac67b117e33f463088c112d230245798af116e527ee02883e50eba20742b282050d26175c4fd4ad7957e2b5c5ba4b29922a2b0c5944bcd89862abc47e8be1179a1b1a5c5c9c1122a2e2a59ecac3122a2cf2566c05107ca1d7440e83111599353e02883e50eba159401b89fa97cb24b45f24d4d91ca1824283882496cb28d425685e10afd250e4a181110ffa2d926a5ca3501661d542bf4d4991ca02cc0b688249a8f23943f787b9104930ee22987a918753516178837f1875350e4728547071e2092501ca33096a17145014d4191ca12d432388249a7f250c34183c716c934f63418637187534ee5198173140534e64728221104934de4a1826716c934d64a1809716c934ce4a1854516c9301630e88af18092c164d28ab9153625cc53e8aaf0af20fac3968b05044d2f6e53e8ab907fa2f6a586c9430a462c32698c979156609ba697c9791566152a696c8e3157217da695c8e315722142585c8ff157e2c2a694c8a7155a0daa562c90d1589349e55e808a9a4b298c55f85f29a47298c55f80529a43298c55f83269a3f238c55c88509a3b238c55c84aa9a37298c55f81ba9a33298c55f84a49a2f2afc4d384409a2b2af40db49b195aa26c41b84d1394fa2ae437e4b2795722c9a4b3cab914fa259a688cab914fa089a687cab914fa1122686c05107ca1d742bd8acc979f24345e74bf3922a04443b98bf29a1724541ed84b917e5342648a86830c022fca683c91502462fca50dc70f0302286c28c85cc966b1c3c59a818093cf1c3c50d89e6969b0b3c5a6832b083528761678a1d016e12a25b9c16716e61402571cae302cd2f565ea81669a0b059c12e82c09a07059c1e08430968b2d141364d0184da0b0c13e4953860e00c433286f296730c1c14b8b3912a5300618380311672170259dcb3b060d2d0e5a1830697270a5c1fb8b931032012a4efc2970062277c1c44b71852e0ec44a94b5f96be0a5a4fec9fd050e0a5a5f7c121039a2fbc3c380e2944328840f38120971b04845c68b7093cb279429a81cc977f07345df8bee963308e40318b190f4603ea59bc2390ca6300459b4b5984722d6407d4cff8a02039c2d84cfd8052140267dc3650136138433f4b8197020d925cfc09b0c522e7c33f4bdd97ba026a5aecb5d093e0fda5c1c5ed07ed27660318b8313b12da65b4874099f31d0401e807499ef00c41d885c0975f00c439186f2913b22745d748f18c1212cc4784a258c120ecc5124cf58c121a7a679c609067d33c6304803a99df18244214ced8c121aaa524c4ad05d62922675c4ad01b22892674c4ad0381339e256883a99cb12b42c44ce3895a07ea4dec11108ae26f2670c1110ab1337e088888099bb0f6c0c189bc93370f6c077899a91370f6c3eb889a94e3)))) (q (q (ReplayFast.packedGroup 6 0x33f2700cbf513de25946aa8d0517fa328c7008d55143e0c845a98ad117ea036c3f18077140a37fc6dd8b51175a067c5b38bdf13c629644f088290f822fbc6924a059bca36045fa8a05135e26a46fe8bf516ce278c4148e0316ce278c08b8a1f06422d4c50289ab135e26a46348b51184227cc5af89eb0e7a2db45ec83d70af230fc56c8a1716c22bdc6e24bd987d62f62701c19f17be29643368d229bfb2eb44888b5f1b0a36ec5cc8c2113d631a439e819f16da12ec5ef8ba714b237ec6fe8ad9142e2d843968bdd0cda108c4148d229c0326dc5af8c2118d2067c5ef8a591363254c5b389e3105223fc4d88d229bff287c1908bf5135e26a46ff8bad16ce24444ee8e011bfa0a0c57e89eb13e631a40cf88ff17bd37fe6aa8bf5140a26ac4d789a916be361461089eb18d21cf40cf8b6d09762f7c5d388f716c20fac6ff4e01940a1cb46e74dff8af2310a6fec9ab1352311c1eb8c3e9bf7045c5058def0d46348a6fcc8ad11a137de45e88ad11fa298c6fb88bd117622b447e8a6311ba237c0d08d210372043c1468cc31462350c47885371be937de5dc858d0bde21246648cc3010e2b5e6918ad714721f7c6d64df58fbe2eca6f9c8fd169237c42fd8be69be337946c08d53151137be2118469056e2de26f6cb6713c617ec47e8be695ab34fc2238c3697df27845d68b67077a23845d9855717dd2bde4f087c1105222f445f8a631a46348451c83bd11c22ecc03887df0aae32146a68911191527865d68b6708d20adc5f7c911173a2d1256ec96510d2279c5ea4a89930a278c5b38ba7175a12ec597cb5f165e067a50ccde51b0227bc45f8d631aca354c67e85fb18c22c1c47e88ad17cd337e66f8d2f92ca25fc4f78af316e62e9c5a44cdf91fa27bc4b28ba7169234146518a5919be16342f78cc315ca348c0c78bbc99bf22b44684c17930a287c1908b5312fe2b444f7896516ce279c4f18bd50bf620a44348b5b033e31a460b8b5b033e2d9c4f18829130a287c1908ad113a62d246e28a5911fe26c46914c17994632946828cfd160e2d246e288fd182e22f445d8b0716ce278c2fd896312b2337c6978b50982f129c60b8a1916a1305e4d589a912b21d8460b8209014e32e45bd8a88982f23f44c28a1f064226b44d48695138622b460b8bb911ba0f3c6908ba915c21d2462f4a19917a22ec4b189591a5f2c6c56681a1181d26c64888dbf16892c1e4b18b0712b2353e604888b112222546a749d38bf62d4c4b28963135e2c1c4ac8d0517fa318445d88bd181222b469b8b5119be1cf45a78b55159a06844fb4b558012366269bc8ad117a22ec2fd89f7034206e44a1ca271a89337e3b08de896b72fd4624c4bb18922f7a5b1c9f308ce2d426f5c98517ea27bc4b28b5f1b0a3084634819f09762f7c624895301b6328c5bbcd05174e2d22624c9ef12ca258c5838b67174e278c5a485fb105234145fe8c61194622ec60488fd115a2f8446e8bb897ef261c4c5898512ca258c58386350aaa02a45fb8ae916ce31245bb89b716be3084634819f09762e9c5a48d0517fa318445d8c09115a37ac5748b5f16ce278c2fd8ad1135e26a417786d516c537ae5c98deb152e26145748c4916ee26dc5af8c2118d2067c25d8ba716922ff44b28d0518c22d9c4f185fb160e258c45d8c09133e22b456889af13522ec44f58d850cd236ec5ad8aa3182e14bc6e48cdf000d2d6e4bf895916b6305c26689c3128634dc69987a1069216b45aa8de913a6107412f89b11a5e28626f5cdeb15d22d7c5b389e30bf62b444d789a90686093c5b14deb922227725b1cdbb1b0a27ac39e8cdf9bd2107466f4b7796ce278c2fd8985143e2b444b28963135e26a458387e310b201dc48889dd16ee27ac553873d16c62e0c6108c6913b2067c6f484bb174e2d246828bfd18c222ec604841d115a337a5bbcb6700ee277454b8b4510b2036c3f189e3130a287c1908ad113e6288463489d91706067c25d8ba716922ff44cf8b7716ce278c5268aa315de155c4988d9496ef2d6c60b8aeb099a270c28f8d371a6634fc5bb8b551bd2170c6f589d3083a345c1b68add17de2af402389e099bf337c5df4b5b933e2a5c39a852f16b62bdc6e44bb1933e2a5c1e48b6317622a8c60b852f1b912e465c889ea98932ba44c289ef12ca328c6828b49174e12ec0cf8c6918422d7c4db891112ca27bc6518d0516922e9c25d819f18d230844f38bd512fe33f44348ca516ce261450f832116a62b444d789a9189227cc4f5873d13322d44159852d17062e444ee49b7936e30024cccb0712c622ec60489991bd131265b38b4512ca27bc6518d0516922e9c25d819f18d2308458389e717aa21a4652896312fe33f445d8c0913c61f044c28a1f06422d4c568846701821e5c3938b51170627744cc8de900f217446f58aa3182e2bbc39a8c4915aa0bcc5d94deb96ce278c3e089d30e6a2bac28f84251765266663488ad133137a65b68cd7135626a44ac8a8997b229d661f827514e926665b389e30bf6107466f8ba897ef261450f832116a625fc4f7889f12ca2eb44a9891117ee37946c08b99130a287c1908b5312fe2b445fa889f12ca26bc4d489eb13322d2c6b68c6910b201dc6108d6b17222e0a4cccad1135226bc4f5898513de25945af8c2118d2067c25d8ba7169234145fe8c611946216403b8b931722) (q (ReplayFast.packedGroup 6 0x298400489dd0b022e424d5c98713162d6c4db8cb9175a29d4624886912ca26ac6308d0519fa2d246e28555194a34dc5d68b49174e12ec0cf8c6916d6287c1908b5316ce278c5998b5113c222f445d8bad16ce278c3e081c312223124434896312b2304c46d81650dea30b44fd83df144e2e445f749ab960e2eb45b389e30bf622b44808be69bd3291c6174bef97de30c24f0cc21175a2d9c4f187c112222d145b58a1f13c12cce45e88bb03863124434896312b22ccc4fd89a9944e26b64578d44966705946094bef94c227724f0c9e10a3e0e945758b8317a216042ab89dd10b62c4a4f0cbad16ce278c3e08b6b143e0c844888b45185a30cc2ab83df17a227cc57584970f3227724e9cca3181f303c46b8c129a6f2d9c4f185fb120237e25adccb916b6259431a8dc5169234146308145160d2d6e65c8bad16d6287c1908b5316ce278c0e1891114ea27bc4b2898b101618d45ad8dc5033e2d246348d0517fa30846308ca3160e34dc4e98b510632102c1f089f31706277451486f514c230ba65cc97f197226dc53a84dd136e27845d68b6713c61f044888b4518922c4c6198bef160e318467e851f135f2bac2ab8bd097df27845d68b6713c620a44888b4511fa34844a88aeb1b3a2f4265ccbad16d6287c1908b5316ce278c53a8c4910d2262c4c4880b19722d245d384bb033e31a45f78145160e32944d78b330c3a2d424d7c18910e62b245d68b6b143e0c845a98b6713c608a448889af135a26a430e8b511bd226ac39e8695169e270c5148bc515dd2fbe5d68b6713c620a42fd8911168a31244348bef194a29646ff4b3398422eb45b389e31052070c5b58a1f064224445a28c4910d20f84205831913ba2e0c4f98a5b166623f45838c61194a33f437a8a29185d2cce52d8ae51a462bac00c8bd09bff23fc6ff4bef960e23f44568be6997325946828bef19712fde5af8ba715bb308425d8c69033d32e66308b06935726ac4d48959197129d64c28bf513de29d45d68add14ea2fdc599837b09ba254a56ecadd1b7e02a45ef8d65165d29d64c28bf717ea2ba453a898517ee27bc4b28b3306f609ec5ce819f09762e9c5a48d051946296426e89b094eb2b746df837b01522f7c0cf8c6918422d7c26e89b6973b2ba46348c2116be13744db4add92ca31846828b4915a226144bf898b130e2b744f38dc517aa18d42aa8cfd194a22fc5d384bb033e31a46108b5f175a24444db8b6701b6216403b8b9113b936fe5fb8145160d32e61048cb9014d2e464c28a1f064226bc4d48c2113e62e445c14b3392222ccc47f8985189231844bf8cfd117e25946828b49174e12ec0cf8c6918422d7c5d68b67168a37c44148bf71b7e26dc0a880a31a42348c23183bd147a323c5ce4dbf930a3124630897f19fa22fc4b28d0516922e9c25d819f18d230845af8bad16ce2d146f8882910d2202c6528a591b7e348a65cccb916f629d46214b33960e37946c08b9917ea227c5998c691842261450f832116a6262c58388fd1bca36045fb8ac915a2227c4d789a91afe2c1c5fb8bad18be2d9c4f18c69130a287c1908b53131625fc58388fd18922fdc5648ad113de26bc4d4880b13d62d9c4f18829168a23f452c8dbf1a4527ae6518cfd03e62d446f4873d13d637f44f94c5f8f1e26da6bfc99916be35546a98b4910522e9c25d8d7f18d230844cc8bf710161e3c4a94d7f9afe29646918ae102a2254c1568b511bd21cf425389eb18be361436a8b83061e03a45d44b33833e2d2c25d8b3317ee2eb45b38ba713c62d245f7880b0f1e26da599cb3316ce2e9c4f18b4917b22ff2599cba7169225946828bfd130a2d7c4c58b0717ee2b2456889ef135e26a40f9878f01d22f646dd8953177e108c4058ca31bd21cf425389eb1442093c36a8bdd17262ccc1878c5e97b320a42fd88fd115a315c46e88a71a3236e4701ca3b18f537f62fd88ad18ae229c6dc8d9897df20a42fd88fd13de25946828bfd19462f8446e88ad18ad37fe6df8d2293332ba45b58b5e989325944f38bd496c731a45af8c20914f229c4b18959117606845664c17884a0bcc3958d68981f303c47489f6938f37946c089e31aa62d9c5d38bad0976067c6348c2116be271c4e48bc29be724b41d74af7870229bc6474a89944e06e26f5caef1c0324d45754a1995d62b9a585c66d161623845d94bf7930a262c5fb8a1906f609ec7008b491b8a37c43e08deb169223fc5024deb975a254c6f58c6918422d7c48489070cda2eca6f5c19f09762e9a50ccbf7130a2fd44f78a19101637ac4b289e717aa25fc4c28d051692371467e88bf174e2a2425d819f18d230845af89b711fe2bda6f5cc61160e37ac6f28d8111fa37cc4568dec9be724444a98b99115a37cc5fe8df71bde17ec5f34deb97be37146b2819f169231a45fe8c2116be2eb45b389e30bf624046fc4a1997ee25fc50c8bf71312262c4c28bf512ca37ac60b8bad12222d7c6108c69033e12ec5ef8cdf160e2ddc6304deb97ee261450f8321131625fc5688bf5135e26a461a80ed08f22bf44f58deb175a26dc5b180db0fc62d3c0cf8c4896c725944f38bd510d2261450f832116a625fc56889ef194632946828cfd16922e9c25d819f18d226645b14a05930a2ba45d384bb033e31a46108b5f136e27846f8882912ca279c5ea897f13de348c52c8ca315ee) (ReplayFast.packedGroup 6 0x2b2e6298acb1899381e47c8db89c0b2d1c16b4a179526259a61fc9e717a934c651f8ca6996732cc49b8d309bfb26444ca8aa113d7270c64e4c558cd2315267dc96112fe2dd266bc993171e278466b4b9f927e2e7c6804a798d8a312a5c1cad118420c841598467170627cc4178a79189535e626f8d12962f15841908b531ac626145af4da19b42225458b4d63917e358c6a88b49174e12ec5ac89f11af231825cfc423127a24e45cf89c519f5317e4c28b5f117e2e9c5a4895a9aff260c4c08da1140d2e7626f89e0985b1b345f38c2d1992021a4adc95b15e52cbe5ec898516bd29ce55089c31335335e4c98957171e335c5398d5693c32a4c4f04cb790aa32da621cafb188536fe4f18b669bff217c4b38b4f965a341a4f0c9e11aad2fbe68989e184ea343a599cd8912222e6454f89971322264c68985d3130e0dec64f8d8b01b601dc5108aa717b934c650a8b57013a34c26dbc3191b6d34de626870718a52e46529843f18b9256638e843f1bbb29646ee8d1892c72b9c00c8bdc943f22ec6bb48a79382144c5f94df7994a27c45ca8ded9b1a35746c78ca29b1b363450048b7916e067c25d8ba71692276c5ca8b14913703dc0f7889a97ef067c25d8c6718c2363c5ca8a0f13b62f545fb4d3d946a34f26bbcb0f167e33fa5d8caf31b1b36346814de3933a1dec26f89fe9b0b1dec4ff4b15962a2b8a57fcb0f14392b364258acc981f282c02649d382962e825facd8913c62d9c4888d8b1bde2e62622c11718f6347c5608ad9188932de1358cb69b43368458b4ddb9b4225a25eccb151ab5254e55b89529b3300246cc4bf799fa2fdc5a44a898d6e3442450c55714ce216c6544d2f94ca3212624c8fb0132347a4e3c42505e62ef26f2c34508122f0a56ec59f15dd227e51c8a371909337e5378ca896d7351c6634bd19262325a502ca591a3126be5218cc696f3108c0c786d716f137364988dcc975b108c47f8d2315ca063c5bc4b07831e1b5c5de4de9968a0adc2348d6e91c323dc52b8ae49aab2d1429784cd1bd52ff65518d3e93df155c498885b13dd32e665c8b4493df299c6474b5b94ce2d6a65cc25103c237aa6f8ca6b125a0e045adc59f191d29d65a28345081237aa4dbc8ad03e62f9a4a9c95309ba254c4db898514ea2d6c5a48df10f82237c5af8c2118d2067c25d8ba696b724444a989b716b602a465c827b14ea19b44f789651a0a328c52c8bfd1aaa26c44708d231a4a30cc47583bd11b2039429b8675177a338c2ab8de9164126c60878cc30a6e30cc589851f0aae2ef24ccc8ff0cda348a4a9c9b716b602a465c827b06f627bc4b2895313323084634819f09762e9c5a48d05194629644d849b796b60dec4db84dd160d23864f789651a0a2ff465188e114b23492583cb5b01522c1c5d68b5b06f626bc6e288ff140926be5ad837b136e2c1c5d68b6713c61f040e18911168a29d44f78965169234145fe8ca3135e2f4461688db18252f465d6891116ce2d142ab8bd1084a2baa583c27b16b526be6198b130a3e26ba5adc97f16b526ae1ef8bb496b72d6c4d58b0716d6337c5ad89ab160e2dac3c788ad113e2b744a98de51b0224445cc89c7038617ec47e8a75189227bc4c2880b17ee33f46978ca30976067c6348c2116be23044618c571b5e304c4508a88913f23f445689ab14ea27bc4b28b491a0a2ff444f8b4917b22ff244fc9e316ce254c4058ca3113e296446e88d71a32376c609489f98ae2f3402688d919c6304a66fccb90f1e22b453a89ef12ca18d42aa895316ce26644f18c21038631a40cf84bb174e2d246828bfd194622ec45e8c1302ca06e4513887318f52fde4c28bf696d72dac634819f09762e9c6f28d8116b626ac5838cdf16d631a44888b99130a227c5fa8b4b13a622b453a89ef12ca2d246828bfd1316261c2aa88bb117a328c607842315fe1634424804d1992338c0438c1311b6059437a8c2d186606e45c9855707be289c6538ae7177a361422187991bc636ec5ee84d117612dae5ad89ab160e337c4e98a751bca36046108b6b12222d245cc89c70f82237c4c28b5e91bf24244838c2c93a7274c4cc863512a5274e6108c69033e12ec4e9863512a5303e2fd81c3181d274e53a89ef12ca2d9c4f185fb03862e9c5a48d0517fa15544e94cdf96b626ac58388ad14ea37946c08bf5113e32e447e8cdf11be37946c0891117322dac5a489c70f8235dc4c28b5e91bf30846348b4b12222e6446f8b49138e17ec5f34cdf96b626ac58388ad16b626ac58388fd1bca360466f8b4912222e644e385fb17cd337e5ad89ab160e35544c28b5f184231a40cf84bb19be37b45834cdf9222254c4058cde91bf37946c08b9917fa237c6f78df691bf22f447e8a63115a17ec3e08bb911be229c6fb8c2d14620adc23487df191a35246424b6b9aaa26145af4cb997ea27bc5ef8d65033e31a4610898516bd2b764cc8add174d26ae624896518c234144c2897f169233f45fbc8bf17ed2be668b8af91bb12d6e4bf8b5b136e26ac3c78987131632e453a8c4910d225945838c611a0a33f45a48dc50aaa32945d68965160e31846828b49174e12ec0cf8b6b143e0c845a9835916a22eb44888965160e31846828b49174e12ec0cf8c69184222f445d8b6713c6070c5b58a1f189221a44b189591826059437a89fb1706289c4578c3118f6))) (q (ReplayFast.packedGroup 6 0x2c9c0a6801d1ae12bee4c28b5e98fb0fac63e4acb911212ec62f8d7f165e15841908b5315962adc4b984bb115e22346ad8d6d01522e9c4d48bdf16c22d444d08679097e0fac5988afb1a012b2e4c28b5e96ab12ec62f88891bb6261455b8c69111212ec62f8d7f165e22342fd856106422d4c5af88bf1ab635b45d389871316289c4d48b5516a227cc443823511e623e447e8b6115962f7a555c85f0f3e3282633cc2118d222342b0832116a62d6425d8c6717aa21a45558df704f63084634888d0ac20c845a98b590976319c5ea8869155637dc70888891bb622345ca8975153e257c4fa8e111b42281c4c288af1462363441485fb156e155459b8a6311fa24fc57f8a7d133a137c6c289eb11ca32141248b1491bf07cc5f34b15905217ec62b8c7b162a28ec68c493f94ae315c58a8d1895573084634888d172a2f6470888af111236344d48dbb1556376c0548c2118d2223459b83eb1c222e544d0895f13ea368450384bf12e219e4598800d16f62c0c43d8ab71a022bfc26f8b27029a00746504d0194b2289c0e188f71b5e2b446224aab984231a45aa8a21144e22bc63d8ac1111a2e5453d895f13ea38446d08a07130a17ec55b898b1c2a21cc57f8be7133a23f459b8acb973a174c63c8c9915fa2aac5654d8d9b1a2c5c6108c6912be27d45be8df59b422e5a6f3c92d0c3a379a6c6cd8d04f622246fa8c69184215841908b53111a2d6425d8c5f1afe2cbc6c68d01156e31a46108b6f097622346bd80a91ada2e9c4c5837b17be2ebc564893f16a21f8c1ac8a2504b2237a680c98516bd24fe49e8939127e31ac67c8d011702270c6bd8baf0cf226846ad8973097e2cc42e5887b001a06145808b0319c230c45b08b0516122a1c60e8d34986329645138c6b19f2222c47b8c2d18623174568807715662e7c65b8bb71ae138a66d08a0698fb2cc463fc00d16022c0c593814d18fd289651388af144930b652e879b1982247a564ca27115e2b241f58b5108861f8c667808711bd37d66c6827b0ac20c845a9888d16b212ec6338bd510d237d46fb4cab8c4e36ba6fac88d1b1a2e540548b3706f62adc5ec89111bea296447f8caa9beb2b8c5878b3e995727f453188af146222246558df50cda348c0878da711e132ae53188af146222246d98ba115ca24b44784df594c622bc518888915ca147c15b8cc311e214dc2318df49b6736cc5d749ff925a137406a4e25960600345c1c679166134a60a38a8d17dd2dce22189b71c4f33ac0264d8d9b1a31a46108b171b1a31a46108b2f16de15841908b53111222344578b590976317c6ed8e27121222fc4838d5b1af62e9c6bf8b4916e634a45008b8312ea12ec5d38d5b117e2d245b98a01153e232c4578a3118422dbc0958e2516c2155453e84df133a2f7c4ff8a6311fa27ac4728b4319552e0e5a88b8318422dbc6bd88af11f2387c6554b8396c22a643bd855509be26745ef89ff11fa2e3c3628ab710162ebc5c18c2c9c4f36346348c21130a2d7a61fcc3f10d12d0e2f7892d198d38964578c2116de23e46558e1f91f222bc444858d0bde21246a18cc11c3e329c51d8b869c3f33044578a310492387c6634cab956e202c5f3878f175d34a62b0832116a622345ac84bb174e35ec6ad893f127a24e44868907117e22bc5138d29111231a4610856106422d4c4468b590976317c6bf8b2f1956289c4578c6918422dbc4248e251c3a329c47988f911fa27cc56082e316c22f7c5a18b9d13d227047134cab944e240455b88869a532d440f98443194e33ac4248839080623ac55b8887915e221c62b8be701d221cc6948cab18f9389e00e8b4e9c4b289c4578c6918422dbc6358b530bde21246608e1d194e27cc560844305c629ec5a88b4313d2388467c8b611a0200745c08069137e2fcc28780f118a5388e22f8a6311fa234462b846311ba23c45f04e2194ba247a6c6c95f13ea2df46d08b971112376c5b58d8c9c3f28dc48f4c7f803a31ca4a0c78f17712f6e5c78bdb12ce007466e4e1b9c3623f4531844303e62f644578a3111122f9c2c685ef1092330c6538a3b1a8e2b94663893112222ef25b5c95f13ea2df46d08b97111a2e542aa8b371c3623f45318bd9115e28c44448b6b14c622bc51888890b1a17bc4248cc31a862d044988249194e28ec572891112812dae5f38c5710e6118c4788b151a3228ec5b58c7e962b237458a48f1821e0a346a188f09c3b22bc0048a2d194d386e1d68ae3161e2cfa4f5c5d313d631e270cc3ad1a312df65d88b9517ee27c26c6c889111a2e546c68e111bb622345ca8b7d161e2cfa70bc8af146222241248db90bde351c6634a25888628925bec88d172a38544af89f51c2236845038bd9130a2b8c57f845f09be26745be8b5f144e22bc424804d194e338c560844300122e446dd8a21166a0ff43ea8a7b151a344c2e98c9915fa272c5558c5296fb24046ee4c79960631e26eec99d09be117c513888d172a22bc5188e0d1bf2315c6dc8dbb08c62ab446e88d718fe28946ee84e7166e2e4462e8b9d166a28dc16b81eb198e2d1c47281de98a7313462984d116f9385658a8e1391f2297451388af08be384c52e85ef19822e1a709cc571c0e235c51284e718b938464468b951761383e1248ca69c1b22b40f988d09c1703a41e78bb89c13315c46e8d18996b21ec57e85cb196a) (q (ReplayFast.packedGroup 6 0x261455b8ab512ba255c503896113262fdc6a78975162a366c54989a317de36ac6fe82d718f232c45a38bec96572cdc5958e2296e736ec5b98c67141e288c5ca8c69184226145af4b739a9e24045b94e2397ee353a595ca63144e22bc518888911fa383c7118b2a97db10545f64b15944e23e452e8e13162a221a633c56106422d4c63389c9162e2d7c6b1888d16b22cbc70d84bb18be230c5aa8ddb02062f7c5d38b49034e35f41ee8ab71ab626844b98d7f077e2e545b7894316a212fc1f58b310b9621ec0068b7b1b1a28145b04d8d94b223dc6188d8c9287289c4578943144a35ec2738bae96ab319c70d89c9162e2d7c2b0832116a6358c4468b5909762e9c5a488af16de22fc5978ab716aa319c4e48b1716be230c2b0832116a6358c4468b590976317c5d38b491afe386c6ad8355165e2e54457890d120e15546be8a2715f62d84680898d16a223ac6c24b5597be23f45958d7d0e9e2d52702ce050fc12bee63389c9162e2d7c2b0832116a6358c70d88f915f52d564838909028a2f9c2fd8cc91aa6021c5aa866d1765263670d898d156e15841908b5318ce272458b8b5f1ac622345ac84bb174e2d244618c5f1afe2cbc5ca88af120e24245b7855515261a5c4d18d7d144e2dcc5a88bdb000e051468b8c3f17cd386e58b856106422d4c63389c916be358c4468e1b1ada15841908b5318ce272458b8b5f1ac6289c70d888d16b212ec5d38d5b1342230c62f8d7f0cf225c45978b95115e2dbc6358cf901522f7c6d98b2f0ac20c845a980a917be296425d837b1316261c55b8a27156a26844618c5f1afe19e44b88c6916de2ae447b8c2d1b1a2b2c6d78ac9195601dc3f189f3173e2d4411a8aa7097e32d45984db396c2075c26f8c7d16a2250c51284e7051a36ca6b6c27b1ad932ae5138e1d01b632aa70dcb170ac20c845a98c6713922d7c6b1888d16b212ec4618c5f165e376c70d8d6d115e28c44618ab70aaa2f7c53188fd028a2f9c2c68d431685386e58b8c670ac20c845a989c916be358c4468b590976317c4618ddb117e2cbc70d8c6713922c5c5af856106422d4c6b1888d16b212ec5d38d5b144e317c4618ddb1afe2cbc5ca88af121a241c5b78ddd144e22fc47c8e1f156e221a6eecb611bba2a4c4cf8907121234045ed8aad156e18d400381451b9230fc4fb4ddd96a207cc2218ceb1072100c55b88eb16e5386e5ef88fd165530fe57085fb1992354c0438bb316a92c5e4bf8b169b43037c2304baf956e0f746d787e3175d22de5878a1c967b156c59e4b17962e3084634888d172a384444488b71bb625c44af89f51b42281c5ec88af187e386c33c89a104f637dc4a18dbb097e377457f8a0589be31f270dcb17184231a44468b951c22222445b8ddb187e386c6108c69162e384444488b71bb630fc5028b17184237744ec844318d2384444488b71bb622344578a2714ba329c08a8a8111ee247a540cc2118d202a459b4a0584f637da70dcaff1c3630844b88c6912be27d47088da1140e22345ca86791342075c26f8c7d13b202a459b8bd913fa289c51284e7051a36ca70dc27b1bed36ce52c8ab706f636bc3f18bad1b6537766108c69162e384444488b71bb630fc6ee8c67184231a458b8e11111222dc6ed888d172a26844af89f51b42281c25f867912e20fac59888af144e29740548b3711ee2c3c59f8ae3130e262c70d871d14c6172c49b800d184231a4708888d172a257c4fa8da1140e22bc5188889158200241248a2111e232d45028a87150227a455e819719aa2cd442a87f51429386e6538115123d377613d8df6916f2c5c6108c69111a2e5461f88b71bee37744ec85551c362cda45bcb17184237744ec844318d2257c4fa8c671c223684503888d172a22bc4458889116e289c5128ca71092385457f89b709be139c0f98bd9082a267c5498c8317b2272422f8b9113ee2cd455683cf11ae2efc60986ef05de1f845c986bf01221d0c5888aba936f2cdc47e84c3136d37766108c69187e37745b58df69bbb30846348b17111a2e546ee8b0f167d37765718b17144e3084634895f13ea319c7088da1140e22345ca8bd9115e384c57f8ddd133a137c22f8415173a2a4c68082d716062ab44b581ef126e21dc5df8d17139e03a455d89f7166a01346718b909bbb2cdc53188fd1c2e389c6ee4d01933a137c20a8b9d15260b5c5818b4710ee1f844e88d1698cf25fc6334c31915e34046184b158bde330448f4d8583e6110c66785db080524fe5548d089c1f22bc51888891c1d2cae53188af146222245138b2b1c1f16342f788491a86383c6634d718f1e10045f34b2b944e130c4434afb944e232470f8ab7110d36365aa8d53022e247a5aacb69175d36ce4888db296fb289c63d4b73915e2dca633cc67162f2c5c6108c6912be27d45cb8b7d1b41237e45788de98cf15841908b53111a2d6425d888918ce317c5aa8d8d04f6376a6c6cb55111a319c2b0832116a62d646c684bb18be2bec4c28a99111235fc3bd8a7d156e2cbc4578a310bf62a7c4ba855517be137c4ce8a6311fa344c4f588e5190a118c5f34afb965e2bec25d81171ab62e9c2aa8b6116562f7a57dc98516bd2d566c6856106422d4c4468b5918ce2cbc5ca8b55111212ec62f8d7f15962bec0eb89a512e622344458d6d13522d4433c84df07d62cc443d800d1606) (ReplayFast.packedGroup 6 0x36224f0c9a313c12df64558b7c9aaf268c6ab4d2f9a5e22525abcbc11afd33f667e8c6092f325e44bd8b5693f324446a289f909912dbe2118d531735319e4a98c669a5f328c45d8cfd92fe33f26ecc99d151a37625b4c61d08c12dc652d8d1a99f720cc67d48a5828a1182454c8a9114a32124c2c98516e22da46e98d2f13c537464c28b6893d726144f54dc1938237024efc9850ac2277c6e88cf69673261459c4d539aa62dba5eacbd5194927ee5ea89fa99fb358467e49e793ce2d3263ac98518e931de4c28c76939726144e54d45930a2dc25cccb9916dd266652b88f71a3d312652f8c489b2723f445585fb16fa21cc5f34c238a2634226ebc9e91bad37fe54d8aa51bfd360e45582ad17cd2d6e4958b5a9c0707ac68b4b87822e380c5c34c41988230da5f2cd2d124a2f926c3c4e5119709e45f84d3b81f234ea561c3df171933ee54c8d10935728b40048a6b0e4e26aa5d1c8fb005e1982686c4e515d52f6647d8d1e94d326840eb84df164d367e4948a691b3d27f650984bb1aba293c52c8b2319462cfc6314c21954a178c6eb85d1186d37264cf8dc89bb72f046ed4bbb95e6276c59f8d0296d32dc45b384c892d32b8c6818af3112a040c4b44d819176340c57980a912d12dbe5b78d8118ce2da45dd4bd590d2358633d8b491ac2279c5ea4b6f96de308463489fd1697244c5a58bd8912b2244445884b112a34324b2cb6712ca2e8c6334df592be27d46fa4c419a12111a44bc897117a357e6af895a93b722745878ba717be2d244ed8b58988f311c3b78c4098cb31944898b9498cf319c67d8ac304f6284c25d8ba7169235f46ae80a91aca232c6c38d831052255c6118a0f169631a46108a5906f6364c0978998945722c45158d4495ef24c457b49638846258c5ee89c513a52b0e561827b19f537de5ee8a6b15ce258c1c08bd09b1329bc5e84ac392fe2b0c5a4867b10d236246fb898516c536266c48cfb16e6319c5078985153e2d7c6108c69172a02a459b8a591aba2bcc50f8c111052070c4d28b0f167e33fc38e8dbf1b7626a42f8816518aa31745108a2f17c2265c4c889bb1326255c4dc8abd032e2cd45468cb305ae0d346388d0f154e300a5f0c8ff17c136fe6ae8af3161e2cfc67f8dbf11fe2f826dfc9971326255c55e8197166a2a3465982d717dd362667d8b7318ce283c4c28b5f184231a45ca80a9166e23fc6ae8af3130a2d7c5878b3f19fe36246dd837b0e3a29644fe8dbf12222fd46c58d2306b21f8c4d84d8993fa36fc211857906f62fd447f89fd06f6362c6c48d5d15e62c3c59f8cff0e3a29645318c111222348c6ef810f07ce26c45218d430e42118c5a04ddf8e3a29646918ddf0d46236467189589b1336244888b99134a2ccc03b8a9b17b9256652c89a512b22f8c59a8a8d16652dce4bf8b7315862d2433d886919f6319c507898516be30846348b951bee29740548b3711ee37ec08b891e9bf735745798a5d161e2cfc67f871d06f637ea5b9cc67141e366c4c28b63172937ee4fe8d891b7e24445cc88f71b1637ec48f4cfb98ce33ec4bf8b7299f7284c25d8ba7169233ec45688cb1b0e360c2fd8ae91aba2f342aa8d6511fa35c44058d8a979b284c25d8ba7169233ec45688cb1b0e360c2fd8d5d1afa2f3450984bb174e2d2467d88cb1b0e360c2fd89571846283c5a58c69184224045fb4bcd9aca23f4261814517cd388647c8e2097ef22b455b8be70c6a1e3c6c94ac7817a192c60c8641158d383e5288e0e92bb22ec45e85f096e72dcc6338d5d15e625744ab8a07141e25844c28b5f184231a45ca8bf71822287c6a785f1115a2f342fd8d8f0aaa2cdc7118b0f167d363e5e688290bf6319c4ae8957140e25845618b490cf621a44c28b5f184231a45fb8d4f115a283c5ca8d5d15e637dc6c78b3714b238246bb4e2391fa2bcc67f8d591c452f36633895d12ae281c4b0898516be30846348bf71a9e22b45b98a0f172a30446ae8af3143e17c44fe8b0f167e33fc0d08bcd0aaa2cdc47e8d5918ae16342f788491992330c043880b11fa298c6df8d8b17ea2b5a5e6cc6712ba255c503896115862d2433d8869130a2d7c6108c6917ee353c5b98a0f172a30446ae8af3143e17c45878b3f19fe068448888ad1bee363c22f8165166e298c52c88fd179a2cac1de858d0bde01345de8d4319c624c44d78c5c9587319c50984bb174d363e5b98c6713fa35745798a0f130a2d7c6108c69172a304450f8d8f0be22b0c4fb89010bf622b46ae8af3165633fc5878b3e93ef22b46ae8af3084636fc5878b3f19fe117c0d089f70bde33046d389a3152636ac66b8d8912222e644d38997132226544ba8c9d1bfa261c31a88f515ce31bc6c582f30aae29345904da79b3623e471049f793ee1e3c31a8d8a9c1f1b9468e4b2b88be388e0d08c5696e72dcc6348c21130a2d7a5b9c97f18ce2dcc4ae8957140e25847118c67141e2e546328b490cf621a46fb8c67141e2e546ae8af30aaa2cdc5958e1719fe2c3c59f4b2b91fa357445789fd1b7e24445878b3f1ab22cac53188af146222242c685ef1c1e350c6618a3b198e2b946d34b2b9ae2202c6c54e17905217ec47e8a63115e385c7018e0991fa0eb47044b73944e319c4ae8957140e258455b8b73165631a4610898516bd2cae4bf8c67141e25744ab8a0712c22cac6338a0f172a))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc4668cce98172ad46054c7f92a631fa63ec95318f9225e4a9889698cb254c6324bbb92a62eea4edc95313b52aae4a98aaa9c23254c7084bdb92a62f6a538c95314e1319e67b8c669b2336446334b5992a62d62639c95318e52f5e4a98bd69943254c6504cdd92a633724dec953137931b64a98c6c96772cec6334b1992a62c6264dc95319352e564a98b94966f254c59b4979967e25e264fc9c31a7d37964888de5173134f669e8c9e929b16846f04bcb92222e645bc8a5b0ae6346c5e58660923b0ff459349638f92342249fc9c30a2624fa676c3e1171529fe633899f134e278c5b389111732108c5268a6714da2f7459d893313822c746e448cb80ee232a58eca7f1639357e6af8660926724445cc852f099a2f0a611c9c1154a308a4bdc9e310be378258ec5c3163a25dc4bd8c9e9abf33a40374b65938227a46834cbd92a632f24bcc9e312ca340c5798b56998f278c714c01d1bc127d66a78a0692bf254c4f1896512be27d449e8e111c5132f64c189811979266661d899896fb212c2fd8b7d120236e25bfc9e31aa637426f7c75f022a34be6a18b4091df2d846818af316ad22466518b5695e322ec5d64c0d92222e62686c9c5122237845a28d0d13b930066008c6696732bb44878b389127254c6ed8a1316b2225c4468893113230324b0c953125a276c5ef8a1d144623ec1d781451bb62eec4abc95712c2353c578493d92a6244c5ca8bb11be937866f08c66927724ec4a28b6f97862e62462cd2112a6253c1de893514c62314414828d13c62c1c4898b6f19e62594190892d01aa2d4c3908b5911e212ec5188ba716923222462c94f08ea0ef453188e115ca292c51c8a5914b6231446389530dfe24f444888ef0e420352448c92d13fe198464288a915b2351c640888b11222ac4697884b00a237bc6448c6d1692279c5bf8dd9143523164a98a39126a24f4583891316de0c844968b5316b212ec5d38b49118e230c4628c831902131c6a680d50e42331a64ec9530ba60b5c64e893712de25e464d4bad92b62d5a6f7cc67127624d44b28d9115de27741d38cb904fe270c5518ad49913212c4ad8b569a7334e46444c3b94c6045c08a8a0b0d4624445cc8b07187634e46f788ff16f224b45d68d2114720ef45a088b116c937be6f78ad91416045c61d8911173201bc47f8b79125a0a9c3304def92a6319c08b89e316ce37bc67b8d5f14162c1c69c8911173230ec4a28bc31aa637441908b5312262d6425d8ba71266259467687630d46108c08a8a631bee258c5ee8a5b123a22c447f892d1a362d044a68a450ae630f248ecc6712a6045c21189e312222e644b289331aa637441908b5312262d6425d8ba7187625145e18d5f16ce37bc67b8df717ba296c4b18a0b0d462d9446988ff1a3537be12281db16c937de5628aa3138607841d38bfd0ba61b3c2238c39186e09fc3608a011a062d846e38dd9175522565798dda96cb254c08b89e31aa637441908b5312262d6425d8ba716922c1c3af88c3195d30ee61d81171222354c3af8bbd173227ec6768763141601bc2118ccb16ca22544b18bdd1bee296c5338def17a22b4c0c4891d13a6103c61e8921163d274e633811713c6354c6e8832118d227cc5b3891d13a62d4c676876300822d4462c8235159e150c61e8ad90e7e2cec4e089e917e6143c0788b88923b33b43b1891c93a733b43b18ad1123922564a9811713c625944998c3b1222354c6e8832116a6244c5ac84bb174e2b143af8bbd12622d245838b9919962afc44a8af31a062d845bc89d300e2230c4764895822e24446a9875f177a24c45838b9919962afc44a8b4d00e22de4476c8ed16c728f464b49d398ce2d94634811713c624446a9875f177a24c45058b071a722e645d08b671ba20c84665811514c623fc5bc8b411b12291451989f31bde2cec67b885f04a230825a6c1171222354c3af8bbd1262282c5838d39022a298c47f8b41146235864258b56958b2a7454d8a0116c2340a5b2c953022e278c4888d530ebe2ef44988a0b160e34e461d896514c6244c5ca8bb11bda37d451888af191223f413d8dda9877357c08b8a0b0d4629644888bad1731230e4f189651185357e4a98117160e278c6a98dd106422d4c4b28ced0e3a1f6c64188991abe2252461c8bb118537be498811712222e646658def0aae325a499c11712662c1e4a989e31aa637441908b5312ca225c5e0493392a6244c47b8a0b1a72045453188e3125a2d0452b811713c624444b28d530ebe2afc6e8832116a62d6425d8ba7169224cc4ad88bb160e23b2499c11711ee282c69c811514c6238c4968b411222354c52b875f157e225458388ec9187256c44a4de196ce37824fdc9c517422e6249cc93913de278c6e84a19927224f450c4b83897e2e0a629c73d0462314a467c909120e30aa6b5c9dd1ad637424dacc67136a2cec59c8aed16cd23a62898d0a91db23b447488ce911f2ad4514888e9b3b23f42348d9c981b303442589fa95132a644d28a88959b30345664d7f918635fa6a5c9331a9528d651a8c3a916b22d45b24905920a2b1269ec97b1a792d9e5b384c8958f06645634b0b848a2c2a705c8ad1c15361e2b98d86994b0d8c5ec4d839202360a6c9c4c31b252e764ce8b9c9b8f26746e34d9594ba247a495c92b1b29365e5488d96961326945844d898702) (ReplayFast.packedGroup 6 0x26845398aef1a1a336c4f18d5d132626540ef8beb147a2ffc52589a119b234345c78a131326296452e8bdf1b361a9c6894bff9946202c5ff8d9097d726544d08d0d19b6264c3078adb03be02345568d5d15e62fac67f8c6319b22e3c4dc8a1106422d4c4b289e31426283c6098b3717be09ec6348ca3175229446cd8a9b1b962fbc56c8b5113522b1c3b8895c97ff155c4954c8d922220a4531892d11fe2b946918c85031e35246464b9997fe2e6250cca19173127ee48889fa9bd324446f44b7996f22e6265cc9111971305e60b8b989aab24446aa4a75922229d2577c91115dd2e965d28b9895cf2b9c5cc4b4592222d125d0cba1173122d648888b4991724446454be9922232325dec911177935a66b48b9897bb2f745cc49dd922227725f5c91112ca2d144b989a114e62bbc49a8aeb1a1a336c4c9899517d529464b289e3022e00bc5ec4a539a1a2e3c6ae899314a629446518be91b35287e6ae8af3167e287c609827b13f92d36488896512e626845398aef19b22adc5a64a739a1a26444ca8a7299b324444d38d0d19b633644b28b45132226544c480a9133e266c5f689c31bd535be4888965168a10941798d6e950b25944f185fb11a1223e55189c3074e34ca609c96513c620a447f88d31acf24444b28b45031e1b5c6b74d0d92222adc003896513c617ec6ae8af31a1a359c4e28aef1826223c6c88b4d167e318c1bd8c6112ae22b4480814511a2287a5a6c96513c620a4508832116a6284c25d8b2313b6293c0c78b4c911f24444b28d0d000e359c609888f141e2cdc634873d150a271457789b914220c844f1899713222a7c4c38c6f149a2a9c4f986991255223e4888965138a2bbc55b89e31bd2223c51e8dcc982724444dc89651aaa33c2447c96513c620a447f8d22950b24444b28ab713c620a45258a851bd223fc6914a8593722a7454b8a4b150e2a1455b896513c6070c508832116a635745798a13141e276c59b8bdf167e31a459a8c631946287c4c5843f111e304c4f98ad10fc635ac6264d67922226e46b38a9712ca2adc6868b4515d6292c54d8c75153a31546c888e1051603b44bf89891a2a30d44d089b9153a2a5c508832116a625944f18d5d15e6284c4c9899513b62f7c59f8ded166a287c28f853b087e28245568dfd080e077a470c96513c620a450984bb11c22b745918a1c98ab26e455181e11316270c6994d67937231d45518aa1132e26444c38c6e9b7f13344cf8d1695bb24444b289e3105237a423a8d249a1b07fc4dc899713222a446cb8c7515422a8c4c38c6e9b2f26e42c78d969b772a2c7014c3394b623f46914c298a3e30a435e8c3295bf0d0c56f49b9922225944ee89b91b76343456e4dbb922225944ee8dbb122215cc4b289e30dfe2d1449684610cc206246df4dbb922225944ee8dbb1ace18d46c84dbb920223fc5098bdf1446255c6b3837b1b21359e488896513c61bfc5a289ef09ba2bbc5c28d669b7f2d6c57789c5054e2baa608c921163d287e4bf8cfe96bf37145a4895b14262f7c58749698f16349a498cb99115e28c4444882908462b9c49888f09a5326746944b9992222e625b7c91116dd36066c08968928322b44a04b73915a1e3c5f348d391a6348a5a6c8ff1a45234e4698d1a945330245034dd58676327a4bbc8f90f1e37e2627cd0315e62d5a701c99f1c052be60f58af89ba722b432f8940973735145cd8dd3170a2baa6b5c23516a130364888d6b181925f64be8977189d2ffe5ff8a2d14523752476c91116fe37444fc8df113b934fe55483a71a7d2f9647d84850dfe045c5f248959a060dec44a4b8983c209447004bd18842109458f4e01981a244450c8dd113f238045a24b3996723782590c5a11672378270cca4f032e3862648c9e312ca2e3c4b38a70992b155c4988a65144e28c44618b071aa632546488b2117a2338c4668c2f118e10fc6404bf3860a3092567ca671262230c2ab885b00ee32444668b1298b3289c4578443194d274e0308b64914324c445048cb8f32232a5e7cc5119df2a946f04cdf8702337a615ca671951317652e891316fe0c845a98b590c6a2f7c4058dec91b72dfc1908b531226236a6d8c3e10bc636c262dc0d30fc630ca46dc94d12f62d4450e8b95161d235646a8bb3074a236c62e8c5a91ab2c4c46a8c2a98a330dc4e78c5099a729c41208d329187244c5bf832116a62d6425d8ba71692230a6a5c9e312ca244c5bf832116a62d6425d8ba7169234144484c3b9876295c0178d2a978724445cc825103c22f0a5e8cbd11a96334a6e3ca9b1b8d33c654b8dc899eb0c14211891117322f2c4fd8ae71262110c67a8cf119de22bc5e78443060a33cc6778c19084624445cc8bcb13f62b9c4a3830512462c7a5e7c403179e12dc60c4bcb9796361c30e876319e62e125e5c61d09ca0c1413c8b8500de131c67489b31796212c4578443199d2f2e30e8b8500de33a458385271a86131c15389e316ce14b463384e5125a0c144898b7f06422d4c5ac84bb174e2d244b28d5315e218d44bc8a6314b623fc4a98bcb19a20ef44588cae99ef244c5bf832116a62d644f1896517be2eec6f684f31bb525e65bf832116a6276c4bc4953948a09e461e48cd960e354c06988cc956b2dfc1908b53152e2a6c4ed8a1c919b01b4657494d93c625326c1ccc9115e2c1c6a98e0d1b06)) (q (ReplayFast.packedGroup 6 0xc845a98b5909762e9c5a48d0518c2230c47189c7159a34ac51b8d2d1682228c2948c18919b33cc12c852711862c1c6a987e3118e23346148c8295ab2a8c28f8c2917662b445698ad4991724b451888af168124464b289e30c3a20b4496891316fe0c845a98b5909762e9c5b38d5308462afc53188ff08c2149c3ee84c719e624446668d2f191624b4416861d11fe11842638ccd00de33a42938cad1aa62f2c52d8b71177a234c6938a6706f230f2645cbdd12f6322c6668b071a8623fc531892d1186354c6f2892d116213d46688a451951379664188d3147a28e46d64c8b95ce322c4e288c51bca25944898b7f06422d4c5ac84bb174e2d2462c871d191137966718df718cd36b66d68ca893a3278c30e882d125a2d9c4618b071aa6108c57089d118ce2f0c5ee8bcb13f62b9c6f288ff14b611843ee84c719e630ac66684f511a6320a6f2c42313c62d9c4e88c6717862f745e589fb15ce299c5328de515c218744968b0712f2212c5188cf51926379c29387dd1b5a31644808cf69bcf25945bf832113c62d9c4e88c671bca2b845a989db167e20b4452889493a32594570861d105a24b45bf832116a6244c21189d117962f744998ce31bce11844528b1f11ce23cc47f80471a5e2cdc5dd897912f631a46ed8da3175225cc0eb85971c4927465708423174227ec4e889d515ce29942ab8c1112663814416892d11f6379c3ee806f1952282c51e8d1e9c0b34bc4bd899d1822155c53289e30c3a24b44898b7f06422d4c5ac8b67160e381429387dd098e33cc6a18cdf1952333412c8a3d148a29b459d8a7311862c1c6a989ed161632ba539c9c117be25944968b7f0642244c5d88b0f116e2cfc6278d611bfe22bc0308b4113e623fc5394e0592ca1874416892d12262dfc1908b5316b2118445288ff17be2eec4bc8ab5116e376c26f89670cf23812671c9650c3a244c5bf832116a62d644618b071aa6149c2638cf31992333412c891119c6203c657851f18b6360c47f82451189360e5ef8bbb12f237b4425827b1636376a671c96512262dfc1908b5316b2338c473890111fe34bc5ef8b37177625e44ba8dda99c725946798259098e333430e891316fe0c845a98b5909762e9c5a48ce312ca2c1c2938d43098e1f74496891316fe0c845a98b59118628c445784431682360c5318bdf13b62cdc5dd8979143a25d46ed4ce3909625e45858bac922323ec4e3884b187625e24e3c06f1416131c4578443194a28ec6674d2f92ca1874416892d12262dfc1908b5316b212ec5d38b0711de287442589db146222bc47f84610a4e34bc3ee4c118c3a20b42118bdd0a5a22842fc87dd18222fc270ec973170534c62318873115e28c458381151a6237ba48ec4df1239301e480892d0f1e197c4578a31160e354c468858d0bde21240268c071a86387448889c69c3b331470e8ce319ce09645a08461147e28dc2b9882d194e198c46a497592ca137c4ce897510962dfc1908b530cf209ec0eb8ded18fa2d44221835918b21f8c154882d1849321e4578a3111862c1c6a98caf190635346434d6f998e270c4f18de1155223a2627c965189d2f5e5b38b1f0dfe278a639c9a3152629f4639896513462f5c5498a7d0ba62e3c0038d6f1b7e272a5ebcda310be1e7c5eb4c7385ae368c42f879f12ca0b346b78981153e31cc6f08cdd1aaa31d47018aa3130e28d46384dbf953e261c6df4d6f8a5e37226dfcb8f000e174c5518dbf03d634f24fac981130627d24f0cb8f13c1255e4b2845f1b69386647e8e1892ef25dc6ed4a7398d22cda452c901125a22925cbc84b1302353c4c18b969acf2d9c6334c9f853a327a66cc9c515dd25964b289e30dfe045c66c892d1ace23fc539802f14ae19844928c1e94e729cc4ab8cd911fe359c4968d6f1a1a2e3c4dc8a13097625945d389e30dfe28441908b53141e264c6308a2318c62e545b08a9b1b962fbc56c8b6916a1255e4ab8cd911fe359c4968d6f1a1a336c5c789b9142612ec4b28ba713c61bfc2fd8d5d13262654456814508c2035456c8adb1b960d045b08aad1ab22ee266cca7312ca33645098bdf1446255c4568a1106422d4c4ed8d6f1a1a336c5c789b913c61bfc2fd8993132a24b44808145141a29cc4b28cd914262f7c5118957028a24044568a1106422d4c4ed8b3f1ade343466d89e30dfe35745798993132a2ae40178a8512c233fc56d8341131e183a506ca1d1b962b641d78a0d15b62ab41a04d6f94e633644b289e30dfe28441908b53168a284c4798d6f11e6284c25d8965174e278c37f8829168a30544ce8b61125a359c0178a570cc2118468d84dd129e265a60aca6311e629cc4b289e3105217ec6ae8c6318c2255c4568d59182a28e4527892d028a359c44f88a9177223146908d4111ba25a260acd5d14e6318c63089571ab223cc4b289e310522d146918ae51bd22bac60a8d909adf276c5ef8a23133a255c4968a1d028a00bc1d78461129635bc4cbcd91182a2baa539ca9f12ca2d144b989a114e62bbc49a8aeb19b226e4508832116a6278c507899713222fac59f8b0f13b62d345ca8d671522365c6348af7126e27cc5538a7b18e12fae4ca8973134234344b28b4514e62bbc49a8aeb19b2336c5c789b91426264c6318beb0b1e275c5a68341143e2f7c59a8a5314a2366c54d86a71a252fae631896512e6) (q (ReplayFast.packedGroup 6 0x2c1c53188f116f22e8455b88c49b5b25945bf832116a6244c50e8b5909762e9c5b08d0315e6240447f8ddb0152276a520c42312222f745e1888e922325944898b7f06422d4c5ac84bb174e244448088ff11f629044f1891111fe36b449d889512262dfc1908b531472360459f8b0f13b62e545a88b9d198e174c49f8de094832d8450e8d0313b62bcc0548dda95430fac70e4a3993c6244447f890111e636b449d889516fe0c845a98b6712be25e44fa8b51152615e46638d110ba624fc59d89e3122a3782488cdad122215cc51c8aa1148228dc4a9806f19d209e461e49539b5a24442b9892d054e198251ccdad122215cc49684c7054e1982550c965154236b44888573125a28e44a982a71abd2a866d6893b13862a844888573112a24b44898b7f06422d4c5ac84bb174e2d246828c61160e33346a48c9519a2212c49e88b3115a1c846278b51172e32242308b3f134201bc67488cb1496297c52a8a5b16c22c8c4bc8a7d198e37640fa81eb1939232e6d6891113c615cc5b388d312f2056c1078c671196352a6d6c9110ae624b45838423174227ec5738a6514ce36b44508a611a9230ac4b2891316fe0c845a98b5909762e9c5328c951096267444a893d16a2331c6348b071a9233344f1892d16922d9c0388557070233446338c8913e628cc51c88d3167625e46eb8a93082a001c5e94c2b985617e43ee84610cc21c844908cd1147230f2530c8a1084627ec5738a67122215cc49684c7192e06242304c95915e28c44968b071a923342450c9651b5a2e8444a891316fe0c845a98b5909762e9c5a48d05118623cc48088ff1142360464a8b3f149629545308b0f13b6137c20a8b231b7a2e546ab8b5105ae331c680893715f225ac4e78aba992b25944f188ff120223cc6d6842313f62b9c5338ba1122222544898b7f06422d4c5ac84bb174e2d246828b671096360459f8b0f13b610545ca8a9316a234045ed8679000e376c5e9855518ce328c03b8c949143278c47f890111e636b421189fb15ce2e8444a8b7f06422d4c5b3895f12f22d445498cc7082a27d410785791a9634445c7800717a6319c26e88a107722b3a4fac96512262dfc1908b5316b212ec5d38b491a0a31844fa4d8192ca23fc48088f3112a244c5bf832116a6340c5798ddb12e6075c6c08b3716a2137c63f83eb170536064b28d809b5b259421189fb15ce36b44898b7f06422d4c5ac84bb174e28745b08d0315e624c448088ff1bb602a44ed493192ca244c5bf832116a62d6425d8ba7084627ec5738dad16c2340c50e893114b629844ed8c0b140124c64b2842313f62b9c532892d12262dfc1908b5316b212ec5d38dad11de212c4578b07146234e44988a1d16c2340c4888a49144e36d450088d30aaa276a524cce9122215cc5338c3d146229945248379116936b65338911189223ec4718a65125a2c1c3af8dad022924462118910912b22544f18b6713a2339431a8c66922313942cf8910912b25944f18b6713a233946338b7916fe0c845a989db167e22544b289d116f22dfc1908b5313b62cfc5dd8d61088622bc4738a3f19d636d40268b1a91cf25944f1890113a22de45bf832116a6276c59f8bbb1ac2110c4578a311a062d9c6728c67125a2c1c69c8ceb144e202c5004ce588461094179891193f62b9a4e8c96513a22dfc1908b530846244467288e711e6240447d897512762f2c4e18bdd156a34bc67288f312ea108c5e58bdd122223ec55a8901182225ec648842312ea2f2c5ee89d112762a8c4e1833b1a6534be5dd89791a5e376c4b981d7161238942e984c517f92a564bd8aa31b4637542e94c1192ca244c5bf832116a62d6425d8ba716c2340c57980a91bb525d64b28ce511f6244430e882d12262dfc1908b5316b212ec5d3842313f62b9c4ba8a4b156a2f745338c11152a2a4c4778b611096340c67a8a010ec62b7a608c96513c62d9c21189fb15ce244467288fb12ea2ad46088c6717ba240430e8b7f06422d4c5dd8d6119ee110c62c497592ca278c67288fb1202239c488891316fe0c845a98b5916ce25d44b28ce511f624044898b7f06422d4c5ac84bb174e2fcc4e88ba11b9233940038b8f177a259448088f30c3a244c5bf832116a62d6425d8ba71692341446184231096285c6bc844312f636f462c8bdc977b25945384bf396c2340c57980a91bb525d65ef89db166e2eec4bc8d2f167e376c44a897518cd316662c834305522fca672c965122227444f1861d105a24b44898b7f06422d4c5ac84bb174e2d9c5838d5308c2149c3ee8d4319ca2ef44b289e3125a20b430e846119ca1f7448889d112262dfc1908b5316b212ec5d38b67084624ec5e58bdd156a251462c88cd1096319c4778979111e268c4bd8c90928b2594488842317962f744f1892d105a18742308ce5127625144898b7f06422d4c5ac84bb174e2d9c6fb896508462f2c5ee892d105a18742308ce312262dfc1908b5316b212ec5d38cf312f62d846818c0b140133ce2118bcb17ba24b4416861d08c2338c54b893b138633cc12c8b070a4e27444618d53156e2b544638cae9bef319c6fb897b143a18d44ed4bbd97422ef45328cdf1916212c49e88ef12f231a44d18a93134e27cc53f8dc91952198c5018b3b138227a458e4ce592ca01bc6728a0b160e149c6a187dd0c3a20b4496891316fe) (ReplayFast.packedGroup 6 0x2f7448f49b39bc226ca5fdcbdd17f5307e5ee8c1e980b354c6024b8593c62e125e2c93d178934b65ee8d2c9a572f746954d25960e3492691cb071a4534865838d209a3f2f7468f4d1d97ba347268ccb071a31309e6a9840297e337845f84c3d9bc230f2617c911185d252649e894892f725ec6134c2592f630925a5c9e301a937b64f184609627257c5894bb392be2eca5f3c89517cd30664bd8c18963f278c58f4b9593c61982708c9e3075d2c6e44a8b1a957715d455d49bf937e2ce25dac9731afd252e4f1846112960eba51ec93d147a28ec5da4c6597be22da6e9c8951ba531a66348b37966e3194708888d172a37b45a54a6396fe298c47f8da896cf23a45b34b4b96fe31945188889166e2d2c4578ab7191937b652c827b1bd92cde632888d166e02a47084d69960e34646908a5b192a319c15b84691ad138464b28c65111a38445ca8ddb11562c3c59f8df512ca31944468b95161e2cfc4648db49beb29045714c6598ca2d246fa89651a0a2ec463089f1172932564ee8b66983725ec2218c1a92e7259445f895a9b4325946da8b3f161e12ec5ef8ba7190932066f08bf1187a2b445268b28990b25945bf8d5313c6298c6da884b115e28c4445888916922d844ad8ddb1672270449688ff190a351c6408da109ba0dec4ef4da19ae62b046ff8c0d0ae636825afc9651b6a2cfc6e28b5f16c2376c4d2897312ca2d244ad8c9492e72dfc4b28dc51692212c4898db51aea256c59f8b611352376c58784df0cf2075c4b98bdf18fa2c6264ac27b1bb52996570878f14c92de64f18b9a94df2c1c2008c3294cb278c4968901114a246c06a4db193c615cc4524ae792ca36d46818af304f6376c627884b115e2902703c89516fe22bc6ed8e07170d290644a8901028a23426c0c6f516b928ae5158b7e91d32d1466cccd915d52f0e4e085d31a122aa44764d3b92ca260c4c08c9a92532dfc49485c71a752a8e55181e1186d378616c8b7e93c71bfc5bf495f8f822dfa49ec22916fd354e1ca8b7e92f702f45bf4b0790522dfa5eec11716fd24460e18b7e912b17ec5bfc42312262dfc1908b53125a22544888bdd160e25ec6a9893d12be278c6f08d53084624445ee83e117862c1c4bd88e892bf2d444af8b95161e2cfc6d28d81171e29045e1863515ce36c459b8a6514de0e045bc8c95192d24f64b2842312222f746a98b0712f62a6c44a8b7f06422d4c4f1893d16a20f845b7896516fe0c845a98895127a2d446a98b071ade29025b7cb6f179e25945bf832116a6225449e8b51084624445ee8b0712f6278c4748de0979f17445e74bc3884624445ee8d5317862c1c4bd8a9b13c617446778c3691d3270455288e89aa72594583889513c624b44898b7f06422d4c5ac84bb174e2d246828c6116ce354c63384dd19ca2a545cb8a9513c62d9c633892d160a24046038bf9190e240c64a4bf993c62d9c6338ce509ba24b46a984c717f22fa415380d4960b2c1c44a8b7f06422d4c582895f13ea15e45a84b97909624f45a8857910662e5c6a588ad12021dfc5f385ef199233145fc8be9054e0352582c965160e22545bf832116a60ff40eb8b511c22376a54ac9e316ce319c67284dd125a108c54a8b0515ce27ec4f58965084624445ee89e316ce319c5828ae71546270c68b88af152a1374583897b153624b45bf832116a6332464a8a3f14c6240c6678c8715820b8c4688b3b126634244bc8bbb0ba62c246ed49eb898e0a9c06a4b059a2e2a546728a65192a2fe268bc965160e2dfc1908b5313c6225449e8b51084624445ee897b1536267468885d318463782499c42312222f745838c73084624445ee8b071536268c499897b1a222e3c0038d17134e29f444a8b7f06422d4c4af89f516a225cc5828cf10f2a27aa54ac42312222f74583897b153623cc54a8d111266174c5c780071b922dbc5518dd4952b23fc5838b7f06422d4c4ed8979167e3602643cc8714c62594211891117ba2c1c496891316fe0c845a98b5909762e9c5a48c87175a36d45328b3f15ce276c4ce893315292c1e4f1892d16ce2c1c46d88fb005e350c46d894d11b600bc47d88e3125a2c1c21188af16c637bc4fd894b005e23ec5ec88ef18b92f665ec8a0b1a6201bc6f94def95ce29946f78c951a72131c68f8d2d147624946754b638846236c0178b6314ca28dc57389fb1186332c5ec48c3805e23ec49684c7054e19825b1c8af11b600bc47d88e3125a2c1c6a98def192a131c230866103120a9c4928be916c6307a4a6c96511de212c4bc8b7f06422d4c44a893d16a2313c59f891316b212ec5d3894d169234146308b0711862b3447d815b156e2e5c456814517ce303c707494d884624445ee894d152e267c4898b7f06422d4c5ac84bb13c62c945e985c3184637826a1cc6709ba3394230852700de131c6a18a0b19a228dc5ec4cd1925a238c47d802f192a334442588ad1a5630ec4fa8a5d12f2083c6a54ceb99d621cc6f948ef91f630ea46dc965084624445ee889513c6244c5bf832116a62d6425d8ba716ce236c4778a1d10962c3c5ca8c6916a236b46088a6316f2325447889c515ce36244f98497154e2fe46338b8b1bc130464b28b7f06422d4c4898a1d16b212ec5d38b6111de212c4f18b6713b630446da8c070c6a319a5fcc4c7125a13745fc891b08c123c651888af125a)))) (q (q (ReplayFast.packedGroup 6 0x299c709c9211879356e6278d5b1c262d4c1908ac110e6198c59c89c118c626745718c4898c7318c6308c4f1096340c70589f115ce28044d48b19115e356c5188889116e2f7c6e18a59191922de6818ae7140228b445b4e0b9c262d4c1908e0b167124be4978a6d0aae323a705ce131c162d4c190837b13be313c25f8ab71ab635144258d0307d6257c4c5898704f628045138c53171a00244d583df01b6325451e8bb7185e16046c04c539a8a314c6eb85a1192a137403b8bb09c17257c7098b530642144c4e08ab71a062bcc6ed8e0b1ab63514627884b16fe2cf449e8c4e967b280459e880b192a277c5328939135627e45868b8c9c1710744f289011c16257a4b8c97117052dfe6818af3189e12fc0958ddb140225945bf8db516fa313a5d8cd4515b2168464a8b9b16e6167c5d84ae396b62e6a629c9e90f92314a709ce13189e212c6818ae304f631fc50089a916a12b8e627897f15c6212c4578d0315e629046ed4c7f83ae137c4ce8c7f1541370e6818a010e3a370a709c97f1c25387626e8c17125a37b2709ce1318c631846278ae31a062bcc70e8ddb17c627c45ac84bb112a318c6308d0315e638746ed8be3189e212c57189f116b22eac6278ae31a062bcc70e8ddb10962f8c6dc88ab170e384c6318c6115c6340c5798e1d1bb6313c5f18e0d16a2156c54e812b11f229dc4f88b59097628744ed8b07164615d45b64bab992a2eac6198bdf1c0e22da44ac895143a276c1d68b071c162c8c5478575055e202c6b448959a062bcc44a880b18cd2db662586c5027a0aac5b68c23188e09ac4de4d699c26313c5718d0315e638746ed8be31c1a2d440958a771ab6351463383211ad22ea42ad889b14f123e66818af31c3a376c5f18ae311f2384c6318c611a062bcc5718e1d1bb62f8c56c89f116b2347c6818af31c3a376c7098ae30b42202c60088950cbe28744ed88fd0cda31146e94d1f901635a46338d1f192923e67068b5097c723f447c8be29a3f2eac6818af31bb6347c619c3ad18662b9400c8b669ad3340c5798e1d1bb62b8c44a865f143a276c47e8d6911ba374a622c8dd1a412dee2ba855b1895347e5ef8d1f116d387613d8e1297c7276c50e4a5d8cda38646334e1395c6340c627884b146222246ad8a011c2628744ed8a590e3a22bc6464e1398c631844f88b591c26313c4258d031402289c5718a5d17c6313c42589a916a2313c25f83eb109622bc5688a5d144e268470e800d16f623ec6224e139a0628045718af3189e212c6ed8e131c2e3192621c9a1097e0fac6218aa09757297c52d8c6498731b3c2238c37187219ac5d54c9f993e342259bcb37133e292c5498df31182267c54b8c0d151635144168a1b06f223a45b94df3994a2d82474c52d0c6a277a5b9cbf11b0e167c5b3499f933e2dcc4608dd1168a3514054882d0c3a370447489a9088628ac6ed8df3118224d431a8da913bd37ce5b38aeb1b922ce46f988fb130a269c2e18007171e35cc55589e71a0a15546514985981a167c58f8923183137ce457892d146222246f98ded130a161c4a38d47184e0a144824a2b915e18744968a31111622246e88b45105a240458d8a2b1296320c5758d4d13092c766828c61111628a458d8bac96e7212c4608dd1168a2dcc59c899f109623046e88b45105a269c6aa8aa513822c746788e0115d60a9c5e88cd313bd2dce606861d11d22e145758dc914e2001a514c983130228a2460c635118134ae6a88d2b13cd285e20483451431230646089de95572aac50b48c18152301442588bf19fa23044c18981140e30244808ab716e52ec64908bd691930bcc5b34df58a5e133450c48e99ba2187453a8d5513be30344f78b9a9b5335144168b67054e2f426b9caa516392cde6278d03109626a46058a0093e7374453a89df09ba27bc5bc495792ae05145f34a2d91f636525e2ca2d178931de25d8ba716912f161c08bc495472e3c2e88b2d154631dc6288aa5167124ae2ab892a972315cc58f496393d2258a6f0c01d1671312659c8dff1819278e5728b6692ef212c682877b111631ec51d8a271b7a38246ba4e19831e1b5c5b34b07960e386244ac89512ed22964f188a49be7278c6f94c33960e30ca646cc8d16fd234e58388d299a725946694b71960e2dc24a0c89512812f965f28b7e97a3278c5e84b73912a2dca5cdc9e3173532f64b28cbc95e325945784b5b96b62dfa5d6c9651759257e4b28db4991325946444ac592ca2b12462cb071189233e4af88ce927b2df45bf4af795ee2dfa4d5c93d1355367e6cf8b7e93ff278c4ff4bdd97ba312263fc96518fd361e6f08d869747278c5d14b7792ca2dda5c3cb8716fd32965ee8ca49c132c1c44a8e089c432f747104d939b262dfa70bce1716fd2aae4b28aaa97b725945ed4e0b912a382a706c8951c19256e4b2895a91bf225446f4c45988a2dfa488c911172126b64d68b7e935326a45bf4db9912a36e26fcc8951bf127be4f78b7e9be337c45bf4a7192ca29c26cacbdd1b2931ee63d8b7e9b3336645bf4d9d9b3a2dfa495c92b16fd31a64f98c6895cb2c1c5724d5192ca3542571c96515c532864b28ca0937b25944de4c6d92ca31b25d4cba918d12d465a88b369937259464d4d0392ca340a682c9651a0935d64b28d749aa7354c6b94be392222f8a647cc8f16fd234644a88d0923f) (q (ReplayFast.packedGroup 6 0x29c40038dc914320cec4fc49ef89ba27bc5cd49719452051445688d117592c0667d891d15c532ee65d8b0112fe32f44b88c3493f32aa46994a6b91e6384c4ef8b39121229ac6068a9b188224846528913163212ec5d38b49176a35144fc8921194a244c58c84bb174e2d245da8b5111e6384c4ef8b39136a2424610888f15ed27e6606857313f1310655289c10a260f8462049f981be2dc257bcb8d15ee27e2610ca9b167223cc70989df12123082709c92d1c25248659c892113a623cc53549d3981a217c4e98da49c27137433689ff123637b24e9cb39165a274a535ca5b01be2adc691492191e62ce4652892115b2217c00e8c0d16a2037c52d8b8d125a2e545358e129243212c45788f3125a24844798b39120e27cc4258b39136a2424652891319da2d4458c8b8d0976002457b8ba7169226744478af313f12486606857301be248c5ca8873124226cc63d49079536212c4578ca5122619b40c786d713be2d9c6768d4516a22c644838b8d097600245518ba71aa6259c5a48145134a25cc6ed4ced954a33b2551caa5138224242e98aa3193e2b444fc890b12912bde0c78af691e72cfc4798ab916722c3c652891311fe24044ed8bdf113a37144e08b1911162d2400e8d0518c237fc5b985d312c624fc5c688ed117e2d7c5da4b73967e2ce44458d0518c237fc60685730a2600744e08dd9123a2c8c5da8a2906f235142bc83eb16e634445688a87165137fe289801d13822a6c6118dff0ba637d2484cb3f1a062c3c6528913121235545c48b3911e623fc4808dcf17be22746e2885f1536270458c888b1692308c2898d050ba637fc6308df4971324245708b8913e537d66888579145135564848d551bea3742644cb0f167d226644584bb11322d62445c8bb174e2d2245dc8bb11163222558cab11116212c5e48c9a911322245d38b4897832f044b288969113222445e49f393be2d3c48d89fe9213340c5708ca5122630342b9890916b22d4425d8ba7169227cc5da8973125a22946ed8c7f16c2297c47d8c1f124a2e8a4f9cb3f1a8a2424606857315c22dc44f989da921330342b98ae1194a244c4848d45125a29d458c89f31272340c59f8ae10ae635145b88dc516923414630889d114a373c6f08b7909be07d459c8af114aa2c8c4e0851314520de41f5857919012de66818dcf1bc223cc57085731a8a2ce44e0851316f206245ad89f916ce273449f8d8704f2342c68388a7151a174c568873d12da2954593891d18da30f42bc897d14d625945c6890111fe2eec6ed4b7996722b845bc8a671be229545c689e9151924e66f68b9503122d6c1538b6694eb2cfc57085731a8a2dc46e88b0f14ea24e426e8b7894eb2f7c53a89de96e324b447f8b7112462e540c4894f16b62d9a484cc0d1212277c59f8a17117e22e42b98ae1194a2c3c489892d114a32142b98ae1114a285c45f876113ca2ae45f888ff1aca2d7c6bf4bf193ca15cc57088a5125a22fc5ca8b3912422fc428989c11bc22ae45af83fd14b632025f8cbb51692371452d8ab71a45321658c84bb17be2e9c47f8b49172a2ed44b98ddb134224945fd8c8493cb340c2b98ae1114a24b46e78ded172a1ccc4f28b39124224942898bf117f62b444f38bb512e603dc6218dda9213241c4848ae109ba2adc5d94b4f925a13746f64a8d951a00744ce81f5169e2fba4a8cb3f181a2c3c25d8bdf174e296c5378b371a4a0ef44a88bb3101e36845d64b37848a076c6428bac9c2337145b04ca59a0632947088b371b8a20b4496861d1b9e252c6f6818f16ce35146028d2b1aa2295c4f34e11967218747088c0d060a329459b8dc5124724b447f80df1bd938464898ca5174e12ec5ac8b371536217c6e2882d125a187447f8e111bda248c570866d13be30845c687b518312b1664f8e00994b32945688ac516923414630884b15e222f456686b5105a18744bd4ca59a062cfc5628b491a0a31844258af1117a2b346a88d450d6a329459c8aa51ba22d146e08b3717ca2d8454d885f105a24b430e8ac115c22f5c6f682a711fe2d9c57589db15ee3142560c85f15362a946208ac118312b1656289b51252291c4d64ac59a062cfc6028d45194a26a45f28ac516c22cdc59c885f163e2b8446489df111e30844fc818f13b636645c64b1f967e2a946028dd1168a3514416861d125a2cdc58f8ded054e248c47f8b6715d6306c4ed8af715a231465c68c511bae1742652cd03181a329469f89a9169230944ef892715c613cc58e4ca596c2297c6524ae39a0a2242493cb3f181a2d2459c8d3f124e005c1da8c051352222c1828d05166e24b430e8ae3173628ac5698947133a36f46f68a6711fe292c4ed8d7916a62e342e98b5d13d2018453d8afd1a6d249e6028d45060a18745b98927183530962218c0d060a14b41ac8c24917b22f46444d3f9692354460683050c3a2b8c5cd8663128e2c7c4918c1894ab2cfc52d8a55113a2c8a447c85f15362a944e089c5111e34fc61c8b8f1bb12bce54d890b120e2ed44a48da315a22a8a541c3a713bd32fe4398e1092df244c5ac84bb174e2d24682496d92da25bc53e8b2d197e2a0c5f74b3f967e340a5e2c0091789340e6818af31ab6376c4808c4f109622ac5738c0b12ae28026adc0a915cf340c627884b15ce280451388af1ab631ea464c4251191299e2b98b79163e) (ReplayFast.packedGroup 6 0xe1c6db8c349947328c6ba8e171bb52afe55f8d2d9a5a2d5c2aa8d2d16ae02a44c189811a5a281c644891316b212ec5bb8c61112238846a74d2d9912212c0178d2c96af25945ab49e793ce30346828c609913244c5ac8c89167e31cc58d8b50991332245ef891316b212ec5d38b49175a244c5ac84bb16ee318451488ad148128a60548a289637212c4898b5909762ddc5d38b49015226a42aa8d7519462c6c6ed4c7398e6244c5ac84bb122e2e9c59f8b61173a174c5c78b2d1942001c1c38513003a2a7c57a8ae11752161c3998b90953f2a7c53e8a931b7637244c38d3d1552272a639c91316b212ec48b8ba7167e2d845ce8c730ba627746508d231c522704289893f1a122e94526892a9a47277431a8d6693c300640a58cd999b22d126ddcdbb03ea27840034bbb94b22eec691492d91fe24b4531861d11ca2d2c56d834095cb23fc5a28ae51132348a5ddc71d175922660c78cd892df23f40f988d117592d4e5a9896e94532264514489396a6224a4b2cb5312ca2eea59fcb5313b62cfa5e0cbc11a9931a64798c68981322646044b5996a62d625b0cb611a052ea64798ba896a32d4c5a84b2396462cfa641cbc11132320a606cb531a0627c45ac84bb174e2d82571cb5313e22d6425d8ae3174e2d2257ac3fd01ee107457a489996a622625e0cbc116a72d4c479c32111e6303450c89ef1a8a2ed45ee89e69a8b27bc4798c0d0ae628646a28b67114a2dc447d89e71176341463080a914512dc668188f3181a15cc5b38b71125a28646e78dc5172a2d8452f8925183d23ee49688f3181a15cc52f88fb183e24945ca49ef9a0627bc42588f3181a15cc4bf8955143222fc4f7897f12aa23cc6068573143218d44ef8c1709ba38745ba88cf11f6083c03b89e71af92dd64798c0d0ae6286460b8e1d114a23ec4f38b74917f373c70e89df10160dec6818a191b9e23cc60688bf17ba279a45fcd03117e28646ba8b751b2a364c70849ef9a0623cc6068573125a28646a289ef16ce277c5b886351b9e37145ca8b61124a2fea5b3c8f3181a167c2728b6693df23cc4f78c0c91e723cc6528dc5161e23244ef4ca5994a244c6118b1909762e9c58789df1193340c50c8b6111f600bc5a48b4f119235146968d509847308c5908d55121e26d459c8aa5152d308e5908c2316712a5e2e18a971b7633c461c4b0f9a0623cc50c8ca512262c3c5b08ba71b8a12ec6aa8a9716322c846208b38961f2c3c0178d2d91f6247c6968a3b124a22bc4968cbf18f52c3e59f88f3161e3294489863517be371444e8b19169222244458d051aa231846e88acd19722c8459c8c410b66292c47d8d1c91e7340c50c8ca5122623cc56c8b21163212ec5d3899916c123ce652891311e612ec58c8a6b167227042898aa519da32f46834a6b9a062afc50c8dcf1c26277a479cd0314322e9c5b0802f1331286659f8b0f194a244c50c88f316322f7c5358b3f14322c3c652891311e62c645ef84bb174e2d244908bb51a8a386456c8e0116e23032535c90f14d5248659f8a19161e329448988f316322f7c4908915167123ce4798909181a378450c857314d6248c4398d9e91e728646e28b49133a37844798b2d123a2ed444e8909181a15cc5b98145114a167c5cd48f3967e2ce428989c1143226744ed88f3121237643b08de1070e341c5b28bc7150e2e34568869b1a222e645e148f38af20ff450c8b3911e6268c6e28b4912e1268e48a8de1143229aa484c9091bb2378454d8c411671376659f89df14322c3c65289131bb22b646f08e01134537664ef8dd90ba62ae44ff8c1718462ce24ffca1913be1374479892d13fe246c6f64ab9967e277c50c8b0f194a244c58c8bdf15722ac42008b3f194a244c58c84bb174e2d2450c8b0f17be2d444ef8dd909ba2e3c2e88909156223f453789411a42348c60688dd1496296461b8d7515a204245618b12957319b44ef4ab1967e2ac459f84bb174e2d2450c8b0f17be277c4ce84dd15722abc59b866d14d623fc5368b4f118a24645b38d531a892ac625d8ba7169234146308a19161e2f7c4ef899d1bb213742e98ab112122ae46ed8a2912e624846e88d45125e2bbc5b3833b137e2ff44a84dd9967e26744ef8a1915722c3c65289131bb236745578a6915122c6425d8bdf174e2c8c5a48b37149e2ed46e88bad1bd234926cecd9d169228646e28b39122a29aa6cecb3f1bb226744ef8a19161e32944898d9d1a0a318445d899d13be286448e8b01145222b43bf878f11e62f9a6cecb1909762f7c5918a4f1b3a212c26f8921115e2c9c17189769b3b341463088bb14522ed447e84011b3a278c6a24d25832e3492544ca89133a28642bc83eb1a222a1c59c89c10a2632ec6834d539aa622bc6a849a39632303426e892317bd30de61b8aa5167129b6536892a92e322ec6828c6112e1286650c8e011526268c6aa89a714fa2be46e38d550ba62e3c0038cf11b7e272a6e3cdc71b462ce455289c11ae633c45628c389c03217c59c4a1996722a4c4d18d55194a244c50c84bb16b22c646f085131c0229c45ce8bdb0ba6001c49f8dc91395380659c8c0d1aaa37445a28e01138a372447680071bae2e32700cb39138238045758aa9170a342c69984dd150528666068a19174e2d244b980a91bb630346d88c170c6a277a50cc63513de277a538c9c11526))) (q (ReplayFast.packedGroup 4 0x2c2416b8b471259292e6968a4b153627844694e139a5a0dec6b388ff1c25328e65189e7130634b44898b59097626045038b5311262e9c44888fd169229645d68df90e4238225eacbd515c526064c08983133a34ec2e98c6d115a33ec0a6801d137922b65a889831a5a281c44988ad03e633f469688fd11a133f667e89f1181225ba63bccfd13e22d6463b8bac98132d6463b48939302224c60484bb16ee3182651cd2d1946212c4468b5909762e9c5b084df1bc62a6440582d7171e24dc5bd8d2d11fe34b4425888d16b212ec5d38b4f19462d846f18b8f0d8a202c3bd8a99169229dc46f8ddb12b629744698a5b149e2774591857518962adc5688109118a31a45e28cd896f72d445bd88ff118e34b452e8aed0d8a212c4578a31190634b45a2884b111a2d6425d88d31a32296c5278abd077a27745918aeb01d62aea641cc831782298a5bdcd2d1ace23fc7094b4f9a5a23fc651880b1ace29744168b4e91bf212c55b88de9a3334b40958a77109622345ac84bb1a3127864f089dc94bb29746964d199a32296c52789dd16f62c8a68ccd2d156e3462651cd2d109622345ac84bb16ee2e9c5a48b61194634b455f897f109622345ac84bb174e2d246cc8c691b2626a45138ddb16a2256c1fe871d12222c8c69485d3171e2cb464c8afd01da) (q (ReplayFast.packedGroup 2 0x295e6518a571a59328e6518bd51946212c4468b590976384c13d8ca29c27384c5d38b6097ab34b413d8bd514b231dc38e8ae51a5a09ec5ea837b12262d6425d8ba71692359c33688ff1775384e696884b111a2d6425d8ba71692384c63f837b16a226a46ba88ff1a5a297442588af09be28c433c89a11496) (ReplayFast.packedGroup 0 0xa571946247c65188f71a59))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040080022000000000020480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040080022000000000020480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,34,46,58,77,103,106,113,157,161,175,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b78,b80,b87,b93,b102,b117,b120,b121]) rfl
