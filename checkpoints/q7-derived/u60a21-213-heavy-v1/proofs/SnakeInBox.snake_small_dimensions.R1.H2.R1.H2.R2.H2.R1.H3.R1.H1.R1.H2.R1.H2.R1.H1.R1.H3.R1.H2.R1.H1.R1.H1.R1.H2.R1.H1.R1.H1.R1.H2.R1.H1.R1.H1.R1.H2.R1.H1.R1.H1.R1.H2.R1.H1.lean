import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 119311441764563)) (leaf 29140078370853)) (.fork (leaf 7194383321030331514884) (leaf 681))) (.fork (.fork (.fork (leaf 475054334761) (leaf 58039191)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407711) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 130306155323469)) (leaf 45631544647683)) (.fork (leaf 990414902064898750246514917392) (leaf 466194883345))) (.fork (.fork (.fork (leaf 55941783) (leaf 585)) (leaf 110510650499207)) (.fork (leaf 66527500755017) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66524279136309)) (leaf 52822711)) (.fork (leaf 106115691372719) (leaf 53401953))) (.fork (.fork (.fork (leaf 4588005) (leaf 437468783299)) (leaf 53582199)) (.fork (leaf 56908557) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1109271653573455062323789299776)) (leaf 1188499817268446144018875940960)) (.fork (leaf 55761537) (leaf 4555189))) (.fork (.fork (leaf 40132468775) (leaf 38655893521)) (.fork (leaf 56631493189671) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4522495)) (leaf 132505178546321)) (.fork (leaf 623) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 464584073995)) (leaf 56138415)) (.fork (leaf 58399683) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4342041)) (leaf 110512261111943)) (.fork (leaf 57105189) (leaf 89619526868995))) (.fork (.fork (leaf 4342099) (leaf 113811198828687)) (.fork (leaf 80823433846787) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 46574649350)) (leaf 4440573)) (.fork (leaf 53795217) (leaf 54483429))) (.fork (.fork (.fork (leaf 4456857) (leaf 1105924)) (leaf 732911280207620468745741565960)) (.fork (leaf 4473315) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53025075)) (leaf 473443525411)) (.fork (leaf 129207986053219) (leaf 56335047))) (.fork (.fork (leaf 55614063) (leaf 125907840344261)) (.fork (leaf 1010224360840251973481320841240) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 55237185)) (leaf 4497955)) (.fork (leaf 1252872095844639916863203786938) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53762445)) (leaf 123709890928845)) (.fork (leaf 138004481728715) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 461630923525)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4522451) (leaf 4522489))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4407779)) (leaf 141304224751809)) (.fork (leaf 437603017411) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 119311307448473)) (leaf 45501833335)) (.fork (leaf 131403384971431) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 57285435) (leaf 119311441666201)) (leaf 139104127393965)) (.fork (leaf 4424105) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 72018481422339)) (leaf 55958169)) (.fork (leaf 57613155) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 136901614280873) (leaf 55024167)) (.fork (leaf 132507192074449) (leaf 119311441666247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 57990033)) (leaf 70926889607285)) (.fork (leaf 123709622509781) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 54696447) (leaf 836910939368709853920291733522)) (leaf 4440493)) (.fork (leaf 53959077) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 827006209981051255601953849414)) (leaf 123709622509769)) (.fork (leaf 1143928535577249675705230868558) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571585) (leaf 668530539777937239348428750854)) (.fork (leaf 4424161) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 43435608825863)) (leaf 439079592649)) (.fork (leaf 575) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 85218258296859)) (leaf 56630151028807)) (.fork (leaf 4432411) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 812149115899509319876720754696)) (leaf 55056939)) (.fork (leaf 52212482138) (leaf 4260121))) (.fork (.fork (leaf 67626206978075) (leaf 112705109794829)) (.fork (leaf 58186665) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 65427989127267)) (leaf 57645927)) (.fork (leaf 732911281978543932467369525284) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 643)) (leaf 4571537)) (.fork (leaf 123709622509721) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 851768033450251791294591041560)) (leaf 114912724066449)) (.fork (leaf 58384725) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 53926305) (leaf 56924943)) (leaf 122606218076311)) (.fork (leaf 635) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4292897)) (leaf 4588031)) (.fork (leaf 4489679) (leaf 470356140827))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 57432909)) (leaf 67626341195803)) (.fork (leaf 46734143692805) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4358443)) (leaf 4399639)) (.fork (leaf 439213826761) (leaf 4334095))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1109271653573446052925511303232)) (.fork (leaf 615) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 56154801)) (leaf 58384717)) (.fork (leaf 105014032031895) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54843921)) (leaf 54122937)) (.fork (leaf 132506789388457) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 44535522664463)) (leaf 122608365592731)) (.fork (leaf 4407767) (leaf 4342033))) (.fork (.fork (leaf 4571561) (leaf 141304358985919)) (.fork (leaf 56531679) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4325753)) (leaf 1084509830362490931464203714614)) (.fork (leaf 136905641205941) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4325695) (leaf 931005867666333557036501762104)) (leaf 4407803)) (.fork (leaf 593) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 57219891)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 125906229502117))) (.fork (.fork (leaf 53565813) (leaf 5021748)) (.fork (leaf 96217938911367) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 35736342749209)) (leaf 46732801122309)) (.fork (leaf 4473317) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 99509896421429)) (leaf 467402990357)) (.fork (leaf 132505178595533) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 445120127705)) (leaf 131407277777123)) (.fork (leaf 14844279480323) (leaf 4391245))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4555257)) (leaf 56351433)) (.fork (leaf 4538783) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 16516702610843853027)) (leaf 1143928535060736335292688089166)) (.fork (leaf 457201197817) (leaf 56498907))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 132507057823917)) (leaf 46440415236)) (.fork (leaf 140204713140347) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 65427854876743)) (leaf 111610833232003)) (.fork (leaf 4456905) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4424109) (leaf 172)) (.fork (leaf 141304358772929) (leaf 4260111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4522453)) (leaf 134705812644067)) (.fork (leaf 4473321) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629363652716749034913876)) (leaf 455590388467)) (.fork (leaf 99517816021045) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 99509359386645)) (leaf 461765157637)) (.fork (leaf 4235779) (leaf 4243757))) (.fork (.fork (leaf 4506083) (leaf 827006209390692394298373619726)) (.fork (leaf 103915460059181) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 625)) (leaf 955748349207967563039883952259)) (.fork (leaf 464852542219) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 33538661785629)) (leaf 24740957888517)) (.fork (leaf 665) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4366867)) (leaf 250)) (.fork (leaf 437334549187) (leaf 55810695))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4456919)) (.fork (leaf 668530540958600925356459376646) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 688339999733990172990103502854)) (leaf 66528440279095)) (.fork (leaf 4489697) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 4538837) (leaf 4555261)) (leaf 4596271)) (.fork (leaf 4506031) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 105014032031887)) (leaf 4588001)) (.fork (leaf 137997233119323) (leaf 4243813))) (.fork (.fork (.fork (leaf 43756789853) (leaf 109410601984131)) (leaf 35736342700049)) (.fork (leaf 100615985488007) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 970595771292620742025836265480)) (leaf 4309253)) (.fork (leaf 113811198697607) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 66528305913909)) (leaf 106113677910169)) (.fork (leaf 4424129) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 990414902064898750246649167888)) (leaf 931005867666333555936184696888)) (.fork (leaf 31339638497305) (leaf 84122371432583))) (.fork (.fork (leaf 112706183635021) (leaf 132507191861423)) (.fork (leaf 24740152582149) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 16408554645524209763)) (leaf 1247920940039705215139034103928)) (.fork (leaf 92918464454791) (leaf 4473289))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 47380054034)) (leaf 671)) (.fork (leaf 85214097530891) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 136904835915945)) (leaf 67627683438675)) (.fork (leaf 66526426865689) (leaf 139104127590573))) (.fork (.fork (leaf 58384741) (leaf 96218610196615)) (.fork (leaf 4391241) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4227369)) (leaf 693292364427837485998026178568)) (.fork (leaf 4587981) (leaf 4522487))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 54499815)) (leaf 58384669)) (.fork (leaf 55204413) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 112707257475149)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 54319569))) (.fork (.fork (leaf 140202833862871) (leaf 452771472107)) (.fork (leaf 124801482793059) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 139103322218709)) (leaf 132507192058031)) (.fork (leaf 51407077454) (leaf 43085619283))) (.fork (.fork (.fork (leaf 53598585) (leaf 69827109511223)) (leaf 18144022437905)) (.fork (leaf 105015642808479) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 2163392811492445440261135065858036871672676356)) (leaf 51944013910)) (.fork (leaf 117111747322053) (leaf 58384765))) (.fork (.fork (.fork (leaf 48453926946) (leaf 140204577906811)) (leaf 812149115899509319876720771140)) (.fork (leaf 68727329169461) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4243741)) (leaf 87420906365063)) (.fork (leaf 4276505) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4407727) (leaf 51129505521691)) (leaf 463241732871)) (.fork (leaf 130) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 48934106112023)) (leaf 101717107974313)) (.fork (leaf 136904298930329) (leaf 26941055115281))) (.fork (.fork (leaf 35738356211743) (leaf 1247920940039705221737177612408)) (.fork (leaf 1064700371365736244199323451438) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4489645)) (leaf 57731273482279)) (.fork (leaf 4210971) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 130304812884013)) (leaf 69827243728959)) (.fork (leaf 4211023) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 123708011454617)) (leaf 138004616012003)) (.fork (leaf 124805644050563) (leaf 58384657))) (.fork (.fork (leaf 49796268086) (leaf 85221614641283)) (.fork (leaf 732911281978543928618877485064) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 454113813233)) (leaf 123705863954577)) (.fork (leaf 4530727) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4342031)) (leaf 4522389)) (.fork (leaf 136905372803273) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 56302275)) (leaf 4456953)) (.fork (leaf 631) (leaf 66527500509225))) (.fork (.fork (leaf 123709622493337) (leaf 467805692693)) (.fork (leaf 54494462076) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4588003)) (leaf 99509627953173)) (.fork (leaf 72022507954179) (leaf 4235779))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 140202699514015)) (leaf 103915996749877)) (.fork (leaf 18143888236565) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 16084304263614980227)) (leaf 72022507970563)) (.fork (leaf 140204578660475) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4571523) (leaf 4489665)) (leaf 39033669476355)) (.fork (leaf 123710025162959) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 123705863954585)) (leaf 57730333810761)) (.fork (leaf 100617059377319) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 141303419248833)) (leaf 89620063739907)) (.fork (leaf 935920755438411884356153589818) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1247920940039705221737177874552)) (leaf 140204578889919)) (.fork (leaf 69827109511271) (leaf 57252663))) (.fork (.fork (leaf 136905372803241) (leaf 127008828055651)) (.fork (leaf 35736342732817) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 443375084243)) (leaf 95111849811981)) (.fork (leaf 1064685864255900868649226977326) (leaf 4358465))) (.fork (.fork (.fork (leaf 4227393) (leaf 132506252353737)) (leaf 473980461859)) (.fork (leaf 655) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 649)) (leaf 851768033450251791294591041608)) (.fork (leaf 45636067449) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 95111044505613) (leaf 15976151900248694787)) (.fork (leaf 80814775779332) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4440571)) (leaf 35737953542169)) (.fork (leaf 57662313) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4587983) (leaf 7129)) (leaf 4268551)) (.fork (leaf 57039645) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 141304358904033)) (leaf 129207851311203)) (.fork (leaf 1158785629363652716749034520660) (leaf 96218744414351))) (.fork (.fork (leaf 88521357598865) (leaf 53002939)) (.fork (leaf 4407759) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 57072417)) (leaf 54876693)) (.fork (leaf 453979579121) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 18144022454287)) (leaf 85218258313243)) (.fork (leaf 4473335) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 127005338443943)) (leaf 454248047345)) (.fork (leaf 53008689) (leaf 470624609051))) (.fork (.fork (leaf 450892194535) (leaf 106115691372703)) (.fork (leaf 4342105) (leaf 56629748359175))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 14844950634499)) (leaf 107211175518211)) (.fork (leaf 647) (leaf 133))) (.fork (.fork (.fork (leaf 4325659) (leaf 4260113)) (leaf 4522465)) (.fork (leaf 4555201) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 5021876)) (leaf 134705544077493)) (.fork (leaf 29138736029701) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 66527500754985) (leaf 742796666782183246296282071052)) (.fork (leaf 68726792233005) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 55630449)) (leaf 139103322218701)) (.fork (leaf 461496689413) (leaf 42414448713))) (.fork (.fork (.fork (leaf 51809779796) (leaf 633)) (leaf 123710025162911)) (.fork (leaf 101716972740661) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 34636696870927)) (leaf 140200686117039)) (.fork (leaf 66527500738601) (leaf 55417431))) (.fork (.fork (leaf 55220799) (leaf 123705863905425)) (.fork (leaf 134705007239381) (leaf 124801482776643))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 92919001325703)) (leaf 120407194820635)) (.fork (leaf 48051224604) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 473711993635)) (leaf 767577834835439091427274276886)) (.fork (leaf 473846227747) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 443777786579)) (leaf 139105067163771)) (.fork (leaf 68727597867061) (leaf 43354087511))) (.fork (.fork (leaf 130307497500845) (leaf 1010224360840251973481186525208)) (.fork (leaf 4505993) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4358523)) (leaf 4506061)) (.fork (leaf 792339658304644129070137147440) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4506029) (leaf 4268551)) (leaf 4325755)) (.fork (leaf 57416523) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 67627817787491)) (leaf 46843117578)) (.fork (leaf 4292907) (leaf 4456897))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 138003542139035)) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 140202833862863)) (leaf 57088803)) (.fork (leaf 70927023349823) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 55450203) (leaf 713101823203226734181224775704)) (leaf 4456945)) (.fork (leaf 30238247673863) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 46734412161093)) (leaf 445254361817)) (.fork (leaf 641) (leaf 41743278143))) (.fork (.fork (leaf 138003407790235) (leaf 4538755)) (.fork (leaf 55401045) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1163730740281207899548793618518)) (leaf 137997233119347)) (.fork (leaf 767577834835412069279418597398) (leaf 4440451))) (.fork (.fork (.fork (leaf 4292893) (leaf 29139004465157)) (leaf 136901614280857)) (.fork (leaf 140204578824383) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 15971647750865510403)) (leaf 436126442177)) (.fork (leaf 4374789) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 54335955)) (.fork (leaf 1129071441495703231432567619656) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4538849)) (leaf 69827243532351)) (.fork (leaf 55528894341157) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 56367819) (leaf 1188490447982663666200514658400)) (leaf 4301323)) (.fork (leaf 4506001) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 35736342732825)) (leaf 99513654485013)) (.fork (leaf 4358441) (leaf 5014111))) (.fork (.fork (leaf 31339772813353) (leaf 117110136316053)) (.fork (leaf 139100905971885) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 40266702889)) (leaf 4587977)) (.fork (leaf 4292909) (leaf 55777923))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4440525)) (leaf 91819355463811)) (.fork (leaf 56482521) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140200686117047)) (leaf 4358525)) (.fork (leaf 70926889607261) (leaf 4456873))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4456849)) (leaf 35737416605713)) (.fork (leaf 121509793341517) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 107212249784323)) (leaf 69823350956063)) (.fork (leaf 141304358985951) (leaf 4276553))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 89619258433539)) (leaf 87421577486363)) (.fork (leaf 58384761) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4587987)) (leaf 4210959)) (.fork (leaf 99509359501333) (leaf 141304224751857))) (.fork (.fork (leaf 44964896879) (leaf 4309291)) (.fork (leaf 122606352326811) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 76424849481731)) (leaf 124808194449539)) (.fork (leaf 4227457) (leaf 58384695))) (.fork (.fork (.fork (leaf 4260137) (leaf 58384705)) (leaf 4473301)) (.fork (leaf 56628540153895) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 139104664461493)) (leaf 4342043)) (.fork (leaf 44535523123217) (leaf 4260217))) (.fork (.fork (leaf 4391269) (leaf 43488321625)) (.fork (leaf 54532587) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4555237)) (leaf 4530727)) (.fork (leaf 99509896388629) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 136904835899561)) (leaf 4506085)) (.fork (leaf 48933703852101) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 1010224360840251973481320742936)) (leaf 4391251)) (.fork (leaf 118208171548823) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4325683) (leaf 88521357615255)) (.fork (leaf 4301323) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 50064736314)) (leaf 68725718556749)) (.fork (leaf 58384665) (leaf 4522493))) (.fork (.fork (.fork (leaf 455724622579) (leaf 66524279119897)) (leaf 452368769771)) (.fork (leaf 76425118900227) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304224686305)) (leaf 58384685)) (.fork (leaf 44) (leaf 4424081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 47832447000599)) (leaf 57269049)) (.fork (leaf 35737953558581) (leaf 88520417992841))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4489713)) (leaf 123710025179351)) (.fork (leaf 44535388905489) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4571567)) (leaf 4358451)) (.fork (leaf 55073325) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 137996964618331)) (leaf 66526426882133)) (.fork (leaf 123709890896077) (leaf 87421577519247))) (.fork (.fork (leaf 66526426882073) (leaf 54431396159491)) (.fork (leaf 434515632827) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 45099130993)) (leaf 98)) (.fork (leaf 21441483431939) (leaf 47245819920))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 737863646672391243276268879882)) (leaf 140204444672231)) (.fork (leaf 136901614297269) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4571575)) (leaf 4456879)) (.fork (leaf 56187573) (leaf 734096635537178628))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4325657)) (.fork (leaf 4309265) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72019286745091)) (leaf 639)) (.fork (leaf 106113677861009) (leaf 4407751))) (.fork (.fork (.fork (leaf 54352341) (leaf 127005338427527)) (leaf 4309293)) (.fork (leaf 138003407855771) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1064700371882249584611597336622)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 476665144109))) (.fork (.fork (leaf 4424177) (leaf 139103053717709)) (.fork (leaf 54303183) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 112705378295821)) (leaf 129208120270947)) (.fork (leaf 4473237) (leaf 53746059))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4465183)) (leaf 4227333)) (.fork (leaf 931005867408065628105368862776) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4538831)) (leaf 87421443301511)) (.fork (leaf 1079557465668652625655670014100) (leaf 4571551))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4473257)) (leaf 673482905652448238364382052360)) (.fork (leaf 57449295) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 87421577420827)) (leaf 58006419)) (.fork (leaf 4522423) (leaf 4227345))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 56515293)) (leaf 792339655980340863884071403552)) (.fork (leaf 4243835) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4440501)) (leaf 53942691)) (.fork (leaf 464449839883) (leaf 120406925860891))) (.fork (.fork (leaf 4440533) (leaf 4325717)) (.fork (leaf 35737416605737) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 53286355050)) (leaf 98416693764227)) (.fork (leaf 1010214688548219814063071363096) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 455321920243)) (leaf 31339772813337)) (.fork (leaf 583) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4563499)) (leaf 673482905652376172523805573128)) (.fork (leaf 4489725) (leaf 4440549))) (.fork (.fork (leaf 4538769) (leaf 136905641074869)) (.fork (leaf 138004481663099) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 767577834835439091427274276902)) (leaf 4325661)) (.fork (leaf 99515801968661) (leaf 39192829977))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53975463)) (leaf 41877512257)) (.fork (leaf 141302345244833) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 46173003905)) (leaf 841863303177095435342177665044)) (.fork (leaf 121509793800269) (leaf 4473271))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 698225385127853240133640929290)) (.fork (leaf 645) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 124807791796355)) (leaf 827006209981051255601953816590)) (.fork (leaf 54663675) (leaf 475322802985))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292363247137775041065943048)) (leaf 4555235)) (.fork (leaf 141303956250817) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 21442020302851)) (leaf 4276521)) (.fork (leaf 1049843277800734667185862017064) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 112705378295877)) (leaf 121510062301261)) (.fork (leaf 455456154355) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 438945358537)) (leaf 66526426865737)) (.fork (leaf 444985893593) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1228113899115955198962762645616)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 55040553)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 53188935))) (.fork (.fork (leaf 57056031) (leaf 56859399)) (.fork (leaf 4522421) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136904835670185)) (leaf 128104447402121)) (.fork (leaf 53205321) (leaf 56711925))) (.fork (.fork (.fork (leaf 56679153) (leaf 125909316690019)) (leaf 69823350956087)) (.fork (leaf 16079734143533146123) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 457335431929)) (leaf 822024830477183337389646970892)) (.fork (leaf 141304358969569) (leaf 463107498759))) (.fork (.fork (leaf 122) (leaf 476799378221)) (.fork (leaf 132507057627309) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 123709085556937)) (leaf 127008023060679)) (.fork (leaf 827006209980988204657079271438) (leaf 478410187567))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 732911281978543932467369508872)) (leaf 72018749874179)) (.fork (leaf 101716973494325) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 88521357615247)) (leaf 56892171)) (.fork (leaf 137997098901619) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 14844413698051)) (.fork (leaf 5014110) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 52642485)) (leaf 464718308107)) (.fork (leaf 47834058006599) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4506097) (leaf 57629541)) (leaf 112707257376845)) (.fork (leaf 1188499817268455153417153937504) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 123709622460577)) (leaf 47833655336967)) (.fork (leaf 50601672770) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 841863304062557166928214392852)) (leaf 4506089)) (.fork (leaf 1228113899115955198964373258352) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 123709622460617)) (leaf 443509318355)) (.fork (leaf 132506789404841) (leaf 4571545))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1129071441495734758279226654792)) (leaf 125909315919971)) (.fork (leaf 4555177) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 125908377215173)) (leaf 653)) (.fork (leaf 4432411) (leaf 4587991))) (.fork (.fork (leaf 44535523156041) (leaf 58384727)) (.fork (leaf 66526426767385) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 1257824460501553204927940493436)) (leaf 44535388905541)) (.fork (leaf 812149115309177476872504115208) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 58384681) (leaf 141304224768237)) (leaf 57731273269289)) (.fork (leaf 473577759523) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 577)) (leaf 4473241)) (.fork (leaf 58022805) (leaf 95119232573485))) (.fork (.fork (leaf 55531042021381) (leaf 440690401997)) (.fork (leaf 72019286728707) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 42334217674757)) (leaf 136904298930377)) (.fork (leaf 140203907735727) (leaf 57826173))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 106115288703129)) (leaf 55433817)) (.fork (leaf 101716973658265) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 106115557138605)) (leaf 1049843277800734667185996464168)) (.fork (leaf 110511187435657) (leaf 54628696190))) (.fork (.fork (leaf 107211712913411) (leaf 141304358969537)) (.fork (leaf 457066963705) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 85222151577731)) (leaf 1168690358493065901385463300184)) (.fork (leaf 130303739125805) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4456841)) (leaf 599)) (.fork (leaf 4260169) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4555241)) (leaf 4522491)) (.fork (leaf 95115071037453) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4440523) (leaf 55531042086981)) (leaf 1064700371882249584611865968782)) (.fork (leaf 970605443289509498214958530568) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 67626072694811)) (leaf 56171187)) (.fork (leaf 58203051) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 99517815234611)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4497955) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1049843277800703140339202981928)) (leaf 136905372803301)) (.fork (leaf 4588017) (leaf 12645390409731))) (.fork (.fork (leaf 56122029) (leaf 990414902064898750246649135120)) (.fork (leaf 114912724033613) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 140204444672215)) (leaf 4440531)) (.fork (leaf 141304224751841) (leaf 4374825))) (.fork (.fork (.fork (leaf 4563499) (leaf 137997098901595)) (leaf 74225826193411)) (.fork (leaf 112711552868493) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 85221748859011)) (leaf 141304224555201)) (.fork (leaf 443643552467) (leaf 4456929))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 55827081)) (.fork (leaf 792339658304644129070137081888) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4358445)) (leaf 140202833862815)) (.fork (leaf 68725718556701) (leaf 55990941))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1262776220732490710621275799678)) (leaf 4325655)) (.fork (leaf 48934106505241) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 16516641038191779955)) (leaf 990414901474535384244131266576)) (.fork (leaf 70927023825015) (leaf 141304358985967))) (.fork (.fork (leaf 57465681) (leaf 18143888220177)) (.fork (leaf 99517413531813) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4243717)) (leaf 4210987)) (.fork (leaf 42334217707533) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4506057)) (leaf 132506789159081)) (.fork (leaf 100617059360903) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 58219437)) (leaf 629)) (.fork (leaf 112707257344069) (leaf 136904298930389))) (.fork (.fork (leaf 4374827) (leaf 4211007)) (.fork (leaf 123709622493385) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 127008827564131)) (leaf 4555181)) (.fork (leaf 4571529) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 140200551833759)) (leaf 54680061)) (.fork (leaf 55530505150469) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 34638307581975)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4325697) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 118208171532423) (leaf 18144022437911)) (.fork (leaf 812149115899509316028228730888) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 43431850270727)) (leaf 965653078595662189055595044870)) (.fork (leaf 673482905652448238364382035976) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 110512261243017)) (leaf 970605442699177659059233914888)) (.fork (leaf 83022322917507) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 56875785)) (leaf 124802288115811)) (.fork (leaf 53823291506) (leaf 24740957921293))) (.fork (.fork (leaf 134702591025205) (leaf 68725718491165)) (.fork (leaf 940910596906454227163330347068) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53221707)) (leaf 464315605771)) (.fork (leaf 127008828317795) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 103916265447477)) (leaf 1178595087991454503742496538716)) (.fork (leaf 1059748007188411278803332268172) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 124806046703747)) (leaf 95115071070253)) (.fork (leaf 1228113899115946189564484649072) (leaf 440556167885))) (.fork (.fork (leaf 56548065) (leaf 460288582399)) (.fork (leaf 53778831) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc25becb3304c60a2a5bdcb330e020a2a4fcc9f916652de6599827b16612dde20c8b3296eb03145994b7392462cca5b8c62916652dbe16e8b3296db1e145994b6b8cba07225b4c61309a21484370823d105204f43eb885107ee01d259dcb3b02292d9e3b48a21052d2d9659887a506ee1fcc2fe8b6380262d7e1a784b6964b2c94590896d005e14b415b82bf049e05d43338b2a965f2d0c26d8911016a15044a08b2e96c32b6441d862709ce2d742a3840916c22c844b68b25159e093c0ba8b4f0cce0bc45958417057e0d04296826d023605445af4b61856e0df450f82be96bf17d45aa4b5d959e162c5ab4b5b84ba1bf455f8ac310452d662c58ad116af1cf45aaca1d07052d4e4d189a9135a26bc3554b4f964225b45228a41049e05d43338b2896a327845a889dd169e09f25a8ca8f12492d3e19886ff0a822504548822716692d3645b85c105012cd64708b35133a267c43084830106110259acb1f102e03ac39c808310c226942414b4b96862d2c26d89110a8202d459a4b4b9686136c05a89db04f92d2630d8b4383d22d1e3d3822711c22d145a3899f134a2d0a5a3cb47053a1b1c3d382f9044e24940418a6509052d1e0758441102e2c7c4ce886114ba297c24189250bda0be43634b459342269c5a1c961163e21845a0c739102d2cfe15b837d08112cf64d189a90d56065259dc3ff066203ec37289650abe032c46380e310152ce64d189a912c22c7c430805f102e1ce459bc3cb09052cd65978a911282120c1138082966323745984b338bd22cc637183e6965f2a3c13e89d912492cb61fa8a3d0ded2cae51f8a4316530fd457d86f6964f0afc51f883b15fa0fd2592c9011647227c590c96d06412c7e32e8558963b19a427c4b1b864613e258cc7cd09f12c5e26684f8962b05ec27c4b138b5213e2588c25309f12c3e37784f8961b00cc27c4b0b926e13e2584c63709f12c1e10884f8960b13e41dd81a6960713e414681a6960313e439381a695ff13e43ff81a695fb13e427e81a695f713e41ac81a695f315442ec4af783fa176257ac6a50bb12bce1d385d895e3015c2ec4aef92b21762576c7230caa13e2575c723062213e2574c7230f6a13e2573c723096a13e2572c03d0e452b8e24c872295c310e43914adf81be1c8a56ec6890e452b6e39184ed08552b66391819908552b5e39185cd08552b56391827f08552b4e391841b08552b4639180c908552b3e391892708552b3639182e108552b2e391878908552b2627c81c301a92b1e27c836b01a92b1627c898301a92b0e391872d06a92b06391843306a92afe39180db06a92af6391880706a92aee47b85d895730dfc2ec4ab78bb224d41454ab58bb2083c1454ab38bb21adc1454ab18bb20ee41454aaf86aa02943914aad86aa23fc3914aab86aa18143914aa986aa0ad43914aa789520352552c14f01a92a8e44280d49543162406a4a9f8452035254ec6cb01a92a6e1e980d49533021c06a4a9791ce035254ac5f301a92a4e06a847d0ff52a4606a885b0ff52a3e06a85530ff52a3606a873106a92a2e06a843b06a92a2606a80e106a92a1e06a880f06a92a1619785d895070d5426c80d495030d540c380d494ff0d5445780d494fb0d542da80d494f703a41aa4a798a260d5253bc98506a929d633f835494e70cfc1aa4a718fd20d52537c35502420002536c35510a60002535c3550a9a0002534c35503ee0002533c3550d420002532c35507420002531c35500a60002530c35512a6000252fc3550c9e000252ec3550616000252dc463034d296629a81a694af00dc0d34a5585de069a529c293034d294639581a6949f10c40d34a4d834e265427c4a4b834e1a3c27c4a49869a069a523c1a7119613e2522c1a7050a13e2521c1a7084613e2520c1a7125e13e251fc1a705ce13e251ec1a70f2613e251dc1a70f5210aa51cc1a7094a10aa51bc1a7110610aa51ac3dd051528ce049828a94630f042154a2f80e610aa516c8d9085528ae21a842a945303742154a27901210aa512c42b10be1c8a511c42b0aae1c8a510c42b0f7a1c8a50fc42b097e1c8a50ec42b07ca1c8a50dc1a7023a1fea50cc1a7109e1fea50bc1a70a921fea50ac1a703e21fea509c42b0b960002508c9790515283e2c9828a941b1b541454a0b87b60a2a504c28b00de1762503c5dd05152816145828f0bb1280e145842d0bb1280614584ff0bb127fe14581ad0bb127f614580090bb127ee14580cd0bb127e6200828a93ef22f43fd49f58e261fea4f9c0bf0ff527c648e87fa93df25543fd49ed8ca21fea4f5c30d0ff527a63fd86db01a9279e3fd809101a927962fd87fa93c71fec3a380d493c31fec07880d493bf1fec28e80d493bb1fec4b880d493b71fec19280d493b31fec3e780d493af1fec240800093ab1fec094800093a71fec42e800093a3051414549cf90ee0a2a4e6c5790515272e10f828a93931afc14549c7878a0a2a4e2c00100fa1fea4e1c0010bce1fea4e0c00105321fea4dfc153000126f644380009377163400049b9845600024dbc6cf000126d6000845d06a926ce000883306a926c6000852f06a926be000803106a926b6000863506a926ae000879506a926a6000848d06a9269e000886b06a92696000856706a9268e000820d06a9268600083b706a9267e000806b06a9267600088d106a9) (q (ReplayFast.packedGroup 6 0x34a65ac84e69a4f25f45808d2588b61bdc691c7c907e13486263824f056e0df415f4d1388862c9c2c58383159a344a687cc3d0b16110c1a08627082e139c178881d1a1e1b32683cc211a0d329e2858ca6994b06746524b25964a006a623c247188d336e66d8278964f2c9c2fa4b29898e2ca2685cd0b1061347e48b897d057d344668889569a3b0a5c68dc5390d7931ee5f98af917fa20dc63d82bb1a330d3c2994d178f6e34562398002999b19bc23b8ccc9a270afc41d837d19d534462098c9f119d343e57f8b0507ea0afc41d85a70d3a116c4be89169a1b1f5c1fb4ce799ce1aea685c6f71a131f243754d07946e28e40024d058182340e09783569a03307c65c4cff869e1892677ca4315fe2c0c58283f50dee33bc41d4b2b898e0fc42d387c9165533f622d8b2987e2169c3e48b2899372f2c64d4c3d987a0afa67dcc3d057d33e609e807509720964227866e997732ec15f4cf78972113a67ac75f0d5d33ce3378ccc99e309d448f4cef9872151c2d3840908b619da676c69d0d9933ae204854698fb31f44634ce997e620da673c75f0a852d165e48b4499cb314c3494ce3876233861b882a899bf04c4032889899bb24844ad4cdb93122c961508b2782a22c9c592826c999302bc3eb8cc91051336633786f8998333042d14cd78cde0ea466ac599089d334e64b862499a319bc1ba8ccc999f2d5c3f68038999b096403a4b2386fa2c8c0554ccb91761dd2664c5991122113c09e866f198a096414a8074998f139432b4cc592722ccc31c4cc38e3a1e32660c065101604c439984f1083932fe20e813100c932f61b8815499772bfc58283f5167f20ec5908b3f0a8d32e65468ac3158e06ba65bc0ed117d32d65af8204996705541b881ea9963231c657c6e50196157c4b24cad8e7a139a593c1ef02362c9c2044cab83b22ae264dc07712ae326c35d4ca980f60d94653c5d1194b24a4103866107d6311a651c96110c1328641487d6993f13940d44c9d96f6302c5d08a2b92ce28ac2b04c9b8ebe0b6264ccc1709d615c436e4c97869e212a64ac473022d31be5428c6e99272f240d14c918482323e40581b50e661fd2643cc87133a21842208b4b08ae1b944b2855f0196231c071880a991b292c1df4c8b97962b4456783450d060b5c48d877d0a622ef453e8a811571322627b8a75050d27c60b289f1047d321e58f881701d62d2c22b86e512ca157c06588c701c6202a642cb491249320e372880b12ca038c2af88c70195320652e848298ff150437f827c98fb038c4054c798e9e08942d28a8517960ca43188c790345313e627899a98f7308414a8851178a04ea63cc35718b2066a63bca0f18020f3411f4c7586ba04bc4314c73985e222c2e28946968b2fb43fc4b3793562cdc5a24c61982204646304c718b4a1fe2637c631033531b65318a691669316645d81ba98d32a141728c6918b22312635ca8508ea0b946348c59050131a65428af9087a0b943b94c6796e627f44e88a110aca01a407b81f90e762daa632c34f1335318e3af891298c3059c3f74c5f822e11cc2ae4c5d86e20fb262dc8bb06b93166489875f1325315e272850898ab18c43b94c538ebe076a628c625189f0d3c0094c4d86c611cc0064c4b93360d3c4c64c49922215025a4c941044d311e2948c47105a06245a44c47965e06541138c4594c2299c59a4b578b162d5a593c83b15fa2c045938c390dee28f45218c42964f19dc22d824f0b4e0adc1be8b2698870fd415f8b2118830adc1be4c3f98721bda61ec24f056e0df4204839b0a8e245c41d897d15fa30ee22d85a707e930e64b6866696432c840ba4b239646029a5a1c0b516852d1e4238b46986f197444a4c35813e23ea619c601055930c63a68450985f03e44154c2d8a4a074a615c379005530a619687dc984f135c0c24c25915a16ca611c25d0df930861fd80b2983f242430a4c1d85861db260dc46b021d30661c48040982f24f431e4c1585ea1e82609c49f028d304643c857a981f08843614c0d879201fa605c0e71025302628781c0980f0da400b4c05930219ea601c33b0fc5300645b85c097ff09c43864b3189ba2cc25fec18b16612fee4598b3097f316ec5984bf784d22cc25fac70716612fce59883e30bb12aee55d8b3097e3148c5984bef83a22cc25f6c37716612fae0148b3097d325dc5984be78ce22cc25f2c32b16612f8e3ed8b3097c313545984bdf83062cc25eec29b16612cce598873516652f6e59880e516652f66598850d16652f5e59881bf16652f56598836716652f4e598801516652f46598897f16652f3e598867916652f36598833916652f2e59886e90bb12f2659883ef0bb12f1e32e8078978b178c5984bc38cba21125e0c65d0a7d2efe32e838e977b197423c835497771a5c5994bb9872a2cca5dbc04716652ed64a28b32976719145994bb185fa2cca5d7cb33005a0a2a508ca1116652eb6599867305152eae4858b329753185c5994ba7858a2cca5d2c76f16652e8e2368b32974304445994b9f90822cca5cec53b16652e6e0f18b3297330e2c5994b97966219f45994b9596620cf45994b938fca2cca5c8cb3309c62cc25c7cb3311722cc25c6cb3304e62cc25c5cb330e1e2cc25c4cb31081a2cca5c3cb33017a2cc25c2cb3312322cc25c1cb330c3e2cc25c0cb3305a62cc25bfcb33129e) (ReplayFast.packedGroup 6 0x105a597ca1d165e2b3418180891bce14641c14b2f965e192441d4b2f91d22cba5a5c659169302745b3c5211b27134430989a993520f0c6c94b5d82862d465a88b5d1b562d9a654cdab05e12d465828b5c965f0db46f3c5c71bce049c32c809d0a4213443098b2f14c226a41e181bd118e032c2af89650dca03ec5a84de795260bc40938659013a14842688613007e1af46f38ca9058206040e788f508fe0c4a654c93b19512cbe0ca89a9078606f446380cb0abe25943728457165e089c5a4880b194e0e1c1e149a9807e1af41c38de6990f321c35e853914da26a414b4b3d967a297c5a54c87967a297c6434b3d94d606526f3cde7167a268c4b08c869bcf365c14b4b2b8cee2cac22d4b4998da0a5c4d1896116922cd2534ca691a36379a534ca6916920a5a5a0cb4114ba2d2e6d684571695379e5a08a5d190d2d065338194963f2d0458f49b3967204541ff8331055e2cf259ccb391353268c4d489ad07592d264d189a900bd36ce6f28db30a8137966f28b491366267c6f14de5935636c44924de392c22cd26cbca6f1b2d36c66d88de301aa22341aa4de39bc61fec3e980d49bc7000445183549b6336c46f180010b5a0d526f1c7fb064e03526d8c0d502be0d5259cc9ad135e36c459c4b3d935a26bc59e4b3798da089c5368a690c82250443f8b37124937865318dad169629bc22b81949bbf2ed415284c49bbb30442e44c5595822af462a4ddb98422b0c55e811f17f21e626ecc74f0b4a362a689ca1f1a25362e6058bc91802362c3f94cfb8bca0d2a502cb6f140a28045bd8ba716d6207c4818133145530e65028a01026e01a45bd8a2b17122daa6d5ca47148a29046d54dc1981a21ea6d7cc350db12d0e5a1827c99cf301411d4dcb94462dec5c58dca9b3b04d46ce8ce705fd289e61984c5144e198a5abca6f16a60a5c5ab810b1482291437c8daf16b2370437b8c39143e33ea6d7cdaf0cdd375e5558aa9039a2fbc27b4ca581c632926eacc3317222e244b44cb9983e200465c4dd3950a2bcc318819b05fe332c0dd4dd18dbe2f544794b5d94422d726e7c9410b05373616c8a769b971fc45c481b316d613241514dc992061ae450349f390ca121c15c83f3046a1e1c101806113e627b44f24dc78ac6121a6e2c4870ac61e1a6e1cc0d0af936c66d8887e9b832d6450f8d629b7f1e0c4ad4cb196a2202c65880fa9b7b1b844144dbb93f208226d3cba9174a0d1c39788751b4d2c8e59182be9b7319740f34ca1815e1b846504da38c4e0ea42cc844f0cde1be458189a913620a5c08581950aee321c35e8539015e1f5c41486e112b624841788b511b46202a6dbcc1b157e2b041584db588ca2e243074d899816362262acaf318a936ce4ed8da101f61b944b2855f0196231c071880a9b630e444924b5d8b16110c1a080c303fe058c15580270b5e20f43b486f9052e19bc5ae8daf889e139c2cc8627075136b60758441102e21844ce8b1e9b5730f4690cd63187d2d5e5378ad116a62d5414b834102161be4337844f0b320ea4313841709ce0bc45828b5696572cac6904da98d920eaa6d3cc4712ca157c06588c701c6202a6d2c53904392ca65118c0b16f6259c0998903103e1a145b58b910fe12d3e22d8a15143229045228b4f1652181c14480ab176a06aa6d1c733055e13c465fccbf0b4529de60b895714ee153a6d0c3310dfe09f2515cc0b13f228aa6cfcc0b13f207745d482089b3b2f2c2f080769b372aec60887ee9b332b0455e8af90bd61dca620ca47169e310415f4d9794c6321c0ca4d959576304408c88c0965b019c5c587c296432c0c57f824f164230e45964cb181c632c26c9cca71015364623983629b1f09dc3684d8d939217bc3dc4d8b989e1fe26c4c7a51689361e2128bd7119935fe6088bad1afd36163b085df020d360e6178af304ee02344a34d81985e2bcc13b88ed128d35fe40c8ba30ab535f65e487f9189e2d32628cd6f18a22d3262cc35d18b22d326bdcc05020d35e66108ac3157a33144b18cf599ea076a6bbc8750e5d35d612786069ae705fc3e388ce9ae32aec2e4812b0fdd35be55e8abf03f535b64338d309ad70b5c4c88adc9ad32aec1ec87bb0325359e0b588fc9acb304455d87ef06f613a266bc34f0fed2d9e1788cdb03fe058c15580270b5e20f45b386f916c2335a6b1cafb16022cfe1fa8b3f057d325e64b87f69ac30dc41804d5f82ce35026aecc11157612f4046827709d2251c6adcc950019356611d8d5796be2632689ca1d1a2534c66088abb095e10f46984d279a4e28f461e4cbb951e2a440b38d41068a263416b84110efa266c5de85a516892c16582883b0a8e32ec2044cdf883a337c1a34d43981a350a6aac371016132ee5818cba9aa72f1442885fc997732ec51e8a3f0dee0afc61c8cef86fa093c15b4cbb99de32ea6a8cbb9132d353e22d83f10b4e1f245964d4d909a1dec4794d4b8dc203d26a4c2b9001629226a3c81d09cd350655d8d409a8b2ba4576858e9a871e7c3b54d41982215143f74d3f957a2afc3514d279a4210241cd8547122e20ec69382be9937178464d4b5595a22c9c5aa4d3d9842265a69dc4e5036134e624e872e9a6f2d742734d3598621b9a699c5990e960852675cceb107534c62608c750b9134be405873309e134b605583f51642181a64dcbf70cda326a695c6c117b9))) (q (ReplayFast.packedGroup 6 0x9f42db81149a130afc1fa80ab0dee3424597810109c12cbe3bc8b2e99df33bc15f4f35857e0cdc1684de7870600e439e87ec964f0e0c1788b271bcd3cce1c18039164e1a02656ccad070532de65b838296930bc424a8b4912420162592c2f100722c9420b4ca785e2110c6f34cdd99ba0bc25a5cb4b05b60bc26c9c13d042a364c44880f496cf2d9c11e813c99ef04f46898cf696432c842ff82149a9708546a58d9299530a5c03a8ca9114e042a6d2c2970e5e36946534cd9852e33640854f3187ea02ac2d387589a17342c1fa4d2381561bdc69187589aeb35d40554cdb99b6155424a4f2f8d4e1252686c0751a1a26a2676cced10753cb641d804d01113cae01c84430d012d4601c881d0fd934e65a88d38940f1b242b58a0696d71b242228b6a9e531b243c74f278ac603bc5b54f258ac6194a791c56304a92c1e0978797160d2b76097850715b934ae0978d2a957304bc22f8ab89e4304bc4cc4f1f825e223a78ec47303722b7278dc47302062ae25dec4730e222ef278cc4730b2d3c5e23983049e2b11cc1fe4f1388e6100a788c34f06c22b72787c34f06393c361a782389e170d3c3f34f09869e1ca24f2c0c70f662792783c0c705462daa782c0c70c5d292647c880314913c0e47c886f140d323647c849319193c0647c862c9dff23e41714efd8a0a1d6c55c4e638a0a1a6c7314efb8a0a06345de4ef98a0a1d5a77bc50504bd3bd628288aa9de714144a54e0986e200847044ef186e215a45834eef86e20c0473149b186e21cdc4d84eed86e2035a775c3710cd53ba6306823513c93b9e30683349dcb18342cf4ee38c1a134a770c56d06b629225c9c56d00322e4a702c56d10aa381276fc56d103e2daa76ec56d0e493b6e38d826105913b6638d83ff08e13b5e38d8911168d36b6492862b0722052a6e7c9250c56373c6d64ed58ebe21b45834ed38ebe004456e4bdd8ebe236c5ee4ed18ebe14c455c4ecf8ebe188c5de4ecd8ebe1e8a765c75f085d3b263af818e9d8f1e6c6464ec58d2a3232761c0d914913b062818a489d7f0ba45c94ebd8426281a75dc48b140d3ae60918e049d6f11ec7024eb58efe3812759c5651c093ac60ae89e49d5f12cc4f24ead8e7e2daa755c51b16d53aa60348b6a9d4f11247044ea590423822751c139160d3a861758b069d3f123c5834e9d901a2b7274dc3c717b93a6641a8ab89d2f0e647314e958096398a749c08113613a462e18bbc9d1f1f8448b4e8d92921b32745c1c7117d3a263eb80ae9d0f20442784e8581f60cc2610c3ff0229311e4b28c46963f128c58f4d5990fe2c7e1e58b1e9b9730043128411002611d42774c51982e3142594cdcb165131a66008c6898d730046354df5981637d26a6cc051a9932660eb8c989bdb2ed46f64d5f980a2ccc5eb8d5f0a8a356264dcc1714462bdc64d4d85980a36126efcc331bbd36366008d8c93e330044f84d53980a354a6a8cc211aa13a0e611875c9d0330840024e7f984a103a73ecc2f128d39ee61786469cf330bc1cb4c1b9836116273bcc1b0ea539d660289069ce730042774e7198022312737cc010b9d39b660087f29cd7301c4a14e69984a12b2733cc25111139966128156981b30340864e6393ce1eaa730cc010f71397e60384de9cbb30143b04e5b9866131272ccc210921395e610813a9cab30841764e53980a0f82728cc050135393e61188229c9b305c1d14e4b982e255a724cc1703f5391e60285fc9c8b305c2a749b1936210fa721cc3312d1390655780ba9c7f30341114e3d9866175271dcc3301a138e660281069c6f30840d54e3598660c6a719cc330cc538c660b80969c5f305c1ef4e2d982e23c2715cc17046d38a660d84069c4f300411f4e25982e1652711cc170db9388651187f09c3f300425d4e1d9802166a70dcc0102c9386660d85b89c2f306c4584e159836099a709cc1b0e0938465e580769c1f305c3514e0d985e0122705cc0103353826526896e9bd72eb46f54d6193ce126c5f483e902ce15146af87ab1ac20d126eecabb1bb9369e5ab8da69c0f28345154e05942207e25a7cc21169d36ee6058dba9a832fa46a04d3f982e34fa6b7cc171add35c66088d70993b283464e4b4598162d12662cc211989361e6198d869c0730146e84bc7950e2f1a5b5cb7b16d532365d78c8c965b30cc5964db5980a36d2700cc210ffa2e4427d4c61957631826ffcbe91abd343e50f8d0e9b6336c41d64dfd9bfa37fc391885909f137fe6ff81a711de13e26ffc42b01e61c8a6fecdfd1bfe10ac41287229bff069c04a84f89bfb1c8c09284f89bf7308450a8a1906922ddc27d4df995762fa46ee4df7985e0bfa6fac9f9174e259a6f9c47518022b0455e860318d137c609e8891105137be60285cf00260d8c1a78473096e15744798aa10f7d37b661088c3088e265a6f5cc1100c2090c2ad4de998561d226edcbc51bb5368659b854114de3684157819494bb2b5469a4d1b981a1daa640c631150a2d325accc0d08d131c65e48c0b044a31c25aacb550682189c20b84e705e22c145ac4ca3869e1bea4d2c49510521a9c3704d9d8faa30bc57b8a2317f605646ce4dad8bda0a742208dad134a267c6514dad990236b26b3c71d0f1a0ecc6b34ca9804e0aac590c1631a2707fc66dccdb01860d0468982b71642110c654858a994f329c4054de78682) (q (ReplayFast.packedGroup 6 0x2a14318903d205a02dc8158d19198941866cb8d391aee07847448dbd205a330282dd05320bf2b646758b2b160a36ac59b8a6f20be417482d8fdea0bf415465f8d2f0aee07847448dbd20ae337282ec5bf209d416e65f8d2f0aee07847448dbd19ba11d4816505997de0734802505788ea40b282acb3714de3cf40f68ed8a0a711d46f3505188162ee4762504f96da2744759504d946a3b12825cb891d6541267ae8a0b1a5e337a823cb0315fe33bc822d041188533065498cc119b9410e6968d75208328f461f503f987e30ea81ecac1157a2bcc3b9503b9a0a3d2a81cc57719ba328665081e0a06f32fc79e503594da31b45318b1f9b5a26844d389ab163d40ce5b79024a063219c6b7502f9e7a34bc65f502d959e3f126b7ccf11e2a2afc55e8a631ade2f0e72282c7178540ae5b083a91b2e26d45b38df11f6f3edc66e4de78b1640a45678de6a053365c4da8dbf169636f47db502795862af45fe8e58a04b13ac7544fb395b22b3c7d95023943a32b2810c24d1591407e57b80711e8940765d38f6ea03714443e08062a0332a445478ecea02f3e944bd89e113ba2a445478de31e6e321280acb711cb9404e50f8d630b1540466d5858aa01f258402f8db11df540363018e6ca01712f47a95009913a2b22803cd391a5d2c4e5878b19062d2c7658e8b13062d2cf65498ef0968337845a08b3d1d9d401671d8c971bed2ae65f98a8505ca2be43018e71157206ea801ce852006299476c88e318fd400e79d8ed711c62d0a800c627143a2c9c6568b050b153ffe2e28e0c9ffb171473e4ffb9a1a36f45498cdc9ff3271c4c389f096d3144443382951c9233143b18d0099f33cec5a14d139a2606dc3438cf893532da44d44ff58c7605cc43e8bed1fe20c547fa4ff7862a346a7facb45179a0d447f9cd551a353fc62d28bed10fa3d3468b8ce69fdf3cf45a34fed9a3e33b27f5cba31c713fa65d08f569fcf21343bd8bed127e3d3464f8d15090a1edc4b18aa11a993f966158ac89fc72aac530890f0d263d3456482c717813f867438cbf1fbf3cf463f4fdd9d0a0f3463f4fdb97de32227eccbef18e13f5e4d089a71fab25847a44b4b95262d2a646c5bf19193f4e63e8c469fa32eec7104fcf939e2ddc7544b558c4e2d546d58d289f9b2abc55580ff16b1353e2638d4e9f9730ec5218c3e9f933ee47df8fc71b5633727e3cad11f8b28747994fc39d0a3f0663e8cae94cb29846f28a651342269c7a44fbf95a2162c6f3ca1d1bcd3ef656d8d6319d6008c5914fbb95b62b447d94fb996a629846df8b4b1b7a32c47dbce891f5d3ece6768fb29f6b2b447468fb3943a32da727c7631c9d3a3667e8a47148a29047468ced1e6a2bf45808d0a99fb33f45238d1e9f633e944bd89e113ba3ec479b8a649f633cf44ee8b469f2f2cc403885111cad3e664ee8b43151e278479d8f971f313ebe0f08d1d0aee33066608da09f5b15dc6604fa1997e33647d04fab950e2a246734fa9948a29047d3cd751a5a2bec61f4a6594d63e6252fcd391a5e32fc4ee8f97195e31f46bb8b571f1d373e6e78a5f0c5619040a54a5f94be299459a4fa599f61d446b38cbf1f472d5c7d0c5771a5d3e7e7008cf69f3b27844ee8b57188a15dc6d68d2f165e32fc3a8897a9f37115424d8e6d16c6339a7cccc8518893e5e4ee8e8518fd3e565f38f4c9f2710145964f919e9a312c6cd4da193ba36827c7cf3d18fd30de4f189e11b621aac1008c3699fb291452084c719f93e364f089dd1e7a2a445478de318fe32126f7c84d1bdd344660b8bc91a2130de4b0805f186d2d966028b649afb302c6be4cbb98162f9c65d4c799802302c63c4d5980be120c43089250722356258fc05f090621843158043163d35766178d5c98ef272463b4c7395e231ca7c5c9fb0d92174c4954ce9949604bc4828ce89f1327ec063819f12553e1e5bf88f90a9619327c2c9fb11f223244954f8396fe1834028864c9f0327ec306841f12553dfe525875f08c233a2720c75f0e123902710cb7d034a38827becb7f03e619327bdc9fb050624aa7bcca4b057633a27bbca4b015233a27baca4b0c1633a26e8c1ed180a1b1424d8dd09bbf2eac6ef4d818f2236026b9cbc9181612846b94d6998221ddc6b44c7b949617ac63d4f73986205c27b8cc15157e1bca7b7c9f918160ed27b6c9f918161ac27b5c9f91816259a7b4c9c317fe0fe27b3c9c317fe16c27b2cc0f01413d8e6138ac50afd3d8660189d310093d7e5d68c110d593d765d68c1100c13d6e5d68c11075d3d664fc8c0b12cd3d5e4fc8c0b0ac13d565d68c1104052b1e5d68c110ab5307e60f8ac70a013d4e6088abb09d13d466088abb11813d3e6088abb03253d365e48c0b0ff1324e6058c929913302c5e48c889e97302c5e482869593302c5e484f698df30046374c199582306456487149427284c60f89d712612f1e5bc834f04362f1a7a4c05f090621843208d589e8f2de42ba8bc69baf302c6eb4e11944604bc4398e109e8b288c23985731c213d0e511834f043238427a0ca230ebe1aec7084f3f944605047084b5d901606d45ae85e50d1932964058ca5036933ee4058b5d19f5330e1a38cc30766130a623c347188e032c2af4d679ace065279ec195055e0cc279dc19508ae136a79cc1b510221fd279bc27d0e3616dc2384b4784fa1c6c37f8b46965f) (ReplayFast.packedGroup 6 0x21348348d211e7a32fc697857703c2417c76d9075206a283c8418b231a6e2c145b083a919aa3332834cd37160a2d841d48cd515b233ac59589330d6a287c6778f7912f62cdc5378fdf165e32fc81a8d2f141e15dc84181e116463334834505f9a6e2b646758b2b04162db47f54ccda0f2092c6665083974a37ac7ae8c3f0046358a83ecd9720fa2774841905f210a328654981191941421682f84752059417e50f907d13ba417c842908f197d4216842905f210641f44ee90531b2e2cdc5378f3d18422a4c66e8dbd1d1207846bb85451db241ec6f3508f9526423666e8d2f211336f4831d0630aed41ee5b689d918da29b46d689c915b233ac5958eb3184e41ea842d05f210641f44ee8d9715261ddc650ccdd194235da831ce8903c1417e816908320be32fc3bb9006a0bf34dc5828b610752420c83e89d920a630946cb8a6f14da31b479e8c210eee36b46bb907903c1420e50f9082a0e303f46a55083a106379c838905f20c5420e23a9071a0e2379c83e89dd2106414c8428a9319ba07842bb903721123fec4ec8c6d14da36b460e8c2501fa2f0c6a5508b984e14447598b7516cd2f0e55f8ac1157a298c54d8a971785422683e89d920a629b4636824b1b5940de5378c211a5e40da843cccb1cf942164ee8e891b7a2a4c66e5071a10641f44ec89dd20a630746128a6f157e29b456c8ac118da33ac8358b2b1b7a1ad409b8e8903c215dc6978cbf1e7a30846908a9b152e36b450789c904963fec837878118ba39dc6a588a91cc141be6f08abf157a3924722893f185641ba841d0832059420667981e0a09724cc50789c920963d72841cd3720fa29bc8418d37160a2d841d48cd520a630746128f7912f62b0c55e8e891b7a213454a8a9b21022a6c54a8e891b7a34dc5828b61075230947bc897b15862af48388d37160a2d841d49053184a41e2838d0351db61d041b78df11e5e2d6c2fc8c530a223312840ccf31ade20e40478b5b1e5e420481a8edb0f9641c46f8508383c215dc6978cbf1e7a213469050819a6e2c145b083a920a6309483c507f984e14447598b751be1348656c8ceb165624cc67789d9166e29b46368c211db236b45b68ba3141e27247598f5d1bd6294c690507d943e41f483f84751bcd41660518e0aa0ff41f482f9062a0fb2cdc537907d1fbe41fc82c8d371d1236f46608d390eee379a83fc1e10aee34bc65f5059966e29bc7ef8cbf1b562c1469790070aee07847448dbd19ba1ddc816507b95b233ac6d58c1d184a2afc5618abd049640b48358ffb1ade20e43488cc516ce0a943e58b2316922fac18383751c8a361c71d82d9105e2fd476a507d943e3de44bd8b2f166e29bc7ef8cbf20fa33ec83d8de720f634dc31383a919aa3094829903515362a545498e891b7a40a47d98d1f166e29bc7ef8cbf20ae24cc5078f7912f630744268f3717463d7461a905919e640c4047855d16b6018c79785110f9637c283ec1e10aee34ba83bca9715363a2469b86270752335460e8abf15822af4531824b01fa33cc83b8de6a0f740d45828dab166e29bc7ef8cbf1a5e15dc0f08e891b7a33745b083a920a6309483cca9715363a2466a8c1d157e2b0455e8a63049603f4679902d20ef34cc5e1c84d1cee05b41248ef719fe2f0c724506f99be2e847ac506797123aa282cd0291f663a246de8cdd19fa04dc6d08c1d184a11343a083d71bea40ac7d48cc315e62fe482c5053a0a6419c837907514de308479e8cbf152634bc5b085770752078466a8e891b7a41dc8378a9313ba3a246de8cdd205a3a246de8f7915262d841d48a9b152a25ec6128ac3157a213476d874106de37c47978b5b0bf2314c838507799e641dc8298a1f1ef241bc6108a9320523ecc68f8a6f1e7a32fc82b820b16c22a6c54a897b20ce30944268edb16da2e8c73a88d51e5e2d6c818808ea0ef41bc54989dd205a337283ad0291f66287c68f8b3714de2b6481a8a0f1392416c35a86a912ba2cac82b8ceb197e3cf48398ed9109a379a839cf0113ba2db45d18e051eba37ac5298a48a0e31444662506fa0a6287c7bc897b20ce40a47d98d1f165e40d45078b3714de3f7c65f90570d6a272c713506d9ca22ccc71d506b9b562c1466e5069941e272c7134f7994de33ec6b35067a0ce3de465f81e10aee34ba833ce891b7a419c7bc8cbf200e1ddc81650679982419c69c8dab0eee379a833ce891b7a2a4c66e50658b8a306a726cabf157a40ec7264e1d9c3a27fc70f5057a0523ecc56c8b2b19fa33ac6978d370aee078457fce891b7a337457f8b031a9d3de66cb8ad91b422a4c7bc8a6f1e7a2cdc7ef8da1143e30948304f79965633ac69b8cdd1b7a3a240f08d770eee379a830ca9316c20ea46cb8b3715b22b0c55e90611a6e40b46758777109a2bcc6bb8ed903c2413c82e8e89184e1c2c6218df117fa222c7bc50619526365c59b8ad915862af466e8dbd1d1207846bb85450eee3b646f3904f20ba33ac613870b18862bcc8158bfd02b23de66628d191ef1416e4e48e26a0a7287c8298dab160a2b64675905b19de358c61f9061197e34bc2bb81e11d1236f482b8cdca0c736ac5828ad919d633bc6b18c3f20c232fc697857703c23a246de8cdd08ea40b2830cad919d62cac4998b05184a2cdc5378ac3157a3f7c82a8b6d08ea04648308ba31bd627fc7598c270e16)))) (q (q (ReplayFast.packedGroup 6 0x99424282cf18e63d446c18df71b263174006898d1d4203f45068f1716be10f47bb907919be40f418b8bd716663b645598aa1154a339c213822ca0ab07d46f850a1966e3b645b690a0a16740b43c88af3210a2b6469b8ceb1656312c6cb8b3714de42cc74481e10aee34bc65f8f3d1be6415474481e10aee40dc81a8a6f143e34dc6978cbf1e7a2b646758b2b126604dc35a8cef1a42283c82d908304962c8c83e8d0ca0ab35dc8559055090a3b642608c27209d41f61ba907d20dd42ce56c8ceb165641dc4e88b0516c20ea46258ac3157a41fc8598df0a16f0a9c11790449943328467750b5806a2ff47bb50b3898233d466250b1898233a443150a9a10a40b456c8d3719d62cac4998a1f19de420c8548d209c4b218c5788bf519d1317656c8ceb165641dc35a8b0516c20ea481a905b01fa092c6998d93073e3432639c2cf02da34dc5828ad90b8a31cc6db88431d4141de4e89076a0b7416c81a5085a05a31748424ca1911623b48224c5d989637ce542871f1a6e2c1456c86031be639c434581bb1de2427e6658d8093a737a46fb4def8e3e30043018dee9837230c6a85099918638b2857cb150f7d314638f877b05ee3142832d065014605b462b8e70a10b40b48428f7912f642bc5979035213240d46028d37143e34bc2bb81e11d122c145b083a919aa2b646758b2b0416312c3c88c1b1b7a2c145b083a915b233ac5958c4b0496274c612874106de37c479785110a7a35e260dccf3183640d46028ad91a6e33ac5958933143e33bc6258a0f1746420c6f58b23187e11dc2379031213d306e8038c1b184a0e7c23b8df116462dc48504c1ba06200342ae8f51154e1efa857d02d210a3de44bd8b37165e3cdc81a90991a6e34bc2bb81e11d122c145b083a9157e2b045798791215e03f469985c51cfa07ac62e8c1aa15f34dc697857703c2272c5828b610752335456c8ceb16561ad462590af0f222bcc4e58d371a5e15dc0f08e891b7a2b646758b2b01a62c145b083a9189632848038dff17d2415400683451aba309418481f5192a2cf47978df11bee31cc4618c2b1a66085c71250af99e61dec82a9007141e389a851d0a319dd42b621e8ea0a15734ec0b38f50a1530b5459150a786ea334e6fb8cd31c8942966fc9006a1470f642579044a1432eac71c509f8aba1efa84ec9cb0496389a84dd0310aba130284ccad91a6e33ac5958933143e33bc4a687af200e2c8c50790829837168460d507d99a637da650cad91a6e33ac59586b5141e389a82ac79115e62b646ff8be91a620d146ae8b3ca10b32fc5378fdf166d41a65f38ddc9c9b147c3bd8e4ca12f3cbc30e8b2c9897312c56c8475212e41a44ee908520aa365c6258ca116da41f41058feaa12f2cac6758de6a0ab42146259055197e11d48308de6a1272a4c7db5085989611d48164bc39762396a72fc08d02b20c1c8215069a0d22cdc5378fdf197e418472f8de6a08f411c8464e5f88ea312a7dbc6270752365c4da8d4b1a663eda832cabf1582028c8325069989611d48164ef982b23b5283acb731d65421e843889a999b2bcc7fe4c4b989641f46f08caf166e29bc55f8ad9158233344ee8a9315362a5c66e8dbd1d1207842bb90371a5e40d465f8f3d20ea1ddc2a28ed916da3be460e80fd0496379c6a58ffb19d639dc595816d0416327c8348e3919be2e545ce851f2042323a77ccccd13ba312c5498cdd1b7a3a240f08577206e40d459b8a6f1a5e32fc79e90750a8a3b643bb907d15b241e45958ceb1bcd41e64ed89d90d6a082c82d8e1d1b6a319c83c507594de33344ee8c4b152633746de8e8903c215dc6978cbf1e7a40dc81a8a971536274483e8b37157e2b046609075141e307407e824b1a963fec73b816d04923be467f8e5f1b7a3a240f085771a5e274456c884d1bce33ac595813720de41dc4d44e5f9cbe3b645e18b6d17460e7c71c8b670de21c2c702507796ea1c2c7595079936e0802790cbf9020a3c8471d4ccd98962cdc5378fdf197e41846668b3714de3f7c65f90291f66287c68f90571896418482990350c4e0ea466a907d1ef225ec83c824b1bce213479b8ba31a5e15dc0f08e8919e641dc1cf90851be141e65078b3714de3f7c65f90291f66287c68f90570d6a272c7134ccd999a379a660cd971a7235dc0f08e89198236f2830d06b211234ba829cf7912f62cba834cba71c71312e8168777189641a48299061206a40b41258d37160a2d841d48cd515b233ac5958d97166e29bc6bb900703c232fc7448cf31e7a41e4426839f1db237c4385904ea0c340dc69c87772059312e8299069189634dc5828b610752335456c8ceb1656287c6d5907d1b2e2cdc537902d0eee213469c8d77200e40dc0f08cbf1d123cf476c89d3209e4184679870b2125312e82990691a6e2b646758b2b0416287c83e8f7912f629bc81a8c21206e3cf469c8a990a8a3b6c5b68c4b1c71425613b8e78a1270e7c6f84c4b95b233ac65f8cfb172a2e9c5d58b9d19862c8c6258b5c9a7f3ddc69d8f5298970c1c0e68f5318964082829d053205940ee81d8d3e9a0b3d2c6828e0ea1232dbc83dc9cf2049274e4e5820b0d6a29b45318e1d1b6a270c4e989b720663562829d069199942161058b711af5333659b8a6f0eee3f7c8038cbea0d340b469b8ad919d62cac4998a1f19de41f47bc897b14de) (q (ReplayFast.packedGroup 6 0x2a140b386031ce206ec62d8ccb1b2a360c70e4d5397d237fc6ab8d52a1171e947a54fd194663f42850c6311be531666fc82f718b12ca63088b28a1732f7c85c509f974e3d5a562cba90dea3d62829ca6f1842414c79e89dd211e32fa82dcddd1ae238760ac8d4e98f72dcc2758d5f96d63ada6dbcdb71c8940e65f3851f1ef23772814c1350a3e37da6f9cdf320522a4c81c90351abe37cc5499039206a40a4832894d18f5357e6f38ad919d6419485d8c7aa05340a47d98d1f20ca2b646af8df3152640e481a906518962cdc6f08a6f15b21ad470e905b20ca2534562505b9bce33ac8308cbf1fbe416c83b8a0d2056059c85d8af319be3d445f386831aba427c76a4d5f965633ac6f38d5f07b212bc6a74c7b983a2a4c8328df318962cdc5378ad9038a092c07e8d971f6e31ec0898a93189642848454c7b9bce33ac8308b2b197e2bcc79e8fdf20ee413c8158ed91bf231ec0068683192a26d476a508593ba423a850caf315b200343418d3b192a121473e83170e3210f476a508ba0ca312c0b38f509abf37cc5499039206a2cdc5379057197e3f7c4e48f3d098e312c5618abd1abe257402d908b21963c8c81590a1198a041462986af0982197c440846f210a353a6afcb3714de415c65f8fdf1be62a4c81c903520ca312c6f0905b141a059c66f879115e63d445f38d5d001a1a0c4c68d3b1a9e3c4c64a8f171e16121421e8d3118ba3dfc6fb8317207a42d428f853d154a2a845598e7f045a109c6af50a1984a1a7c0fa90a11ae9427e2f58bfd1efd2b166f98a93207240d44e580d30d6a41946258af3158a423484f8af320ca272c67d8a931be6312c56c8e27141a330c0b38be71ea2357400683451a762cf464a8d311bee309485a8c2b213240aa84fcd97213e389a562caf320ca37cc5499039206a272c35a8c4b166e37845378ad915862af465f8da11fbe416c562907702ce28348158f5119be1a0c1a28d3b17ce314c6ae8c671989366654f8d4ca13f33ec5068cc302ce147c7a88f799ab637da843c9e3211d319e85a8b3c9c3b1ad46f98a93207240d459b8a6f0f220c646f38fb720c232fc7ef89d913b6416c70e8c67107e08026dbccf100192e1e5c38b851d75422e6f98c270a2238145ba902a9b171e946c55065943e419275aceb51f0a3c0a763ca351d8d27864f0908ea0cb40a47d98d1f20ca415c65f8a9314de3cf46108ad9165633ac6f3908b183a37cc62590c915e631a481a80fd1f6e044c2e290871b6d41968458df320ca32fc8308de71ef227748474f799ef225ec597909f15e624cc60e8df319822afc5608a0f049603f46cb8a931f6e33ec0898d990b4217147ae8e77186a421a84fd09f2069419684581c5026e30746f98cc118962cdc5378abf157a368479e8fdf184241dc8278a93211a3b6466e9065166e29bc7ef90771be62a4c8158f3d038a413c76c908d1842368440d8c1d18962c4c56281f5206a35e407e8c54a0cb379c8328ad919d633bc83b81c5126630746f98a0f0496412c8418d97135230d48538b22a0cb40d45428603217a41947388fb70026075c67f8d971352392262ac1131f6d36667bc897b166e2e545d08ba31986393479b4c8d991a3ad2863cba3158d4236549908ca11740a47d98d1f1be633046258b3714de2b648458df318962cdc5378ad91526431c542909f1bce33ac8308cbf15e618c47ef860313a241dc738902b0d16264c0dd8c631996366462a8c43167a309c51a82771d6639f45c88c351d89431e6f98a9320721ad466090351396283c713508b898e2cac67e905719d632fc6f38f3d1fbe30844e88a9319ba36f474481e10aee1e4463490352116283c32d86a912ba3c048398ed919ca431a865c70b16ea3812864c8ed1116353a863ca9313a240a47d98cfd098e347c6f98c4b1eba37ac6928d4908de16fc0118e051aea2dd416a902b0a2235e2672c9d11be637846578ac3157a2e545c48ba517322e847028d75191e337c613870b05aa07348158cc519ca408284fcc4b18d142366d0908c98d30b945428ad915822af43018c691ce21a2c0dd909f16792c4e1728a851be6312c59b8a6f15b22b0455e8cbf1b423f7c30189d1158a31a4738868b1326315c65e8b3d18c6121402e877316262ad404550c591da222c81f50c1957e2af486050479882411a861cc4f1e9940e67bc897b165e40dc4ee9038a11740d4507905a958b2b1466e908aa1831dec7244d179a2e2d124dac7191cf9365e31383a919aa365c4da8cf31f5e3fea726c93f1c9942fe5058ba11bd542f66f087a519be282c5d08a2aa17733bc0ac808d208942e61208d9aa0df33bc2fb8591208941f62f59026a14f2afc55e8af3214d34866c88e6ca0f334cc6864c5d95e2364e5fa8f7ea0bf3bbc1a250a997ae37726f9cad91a6e33ac50f902d194237ca85bd0b719dd31ce301846f1ce21efc859cc57090942165fe8ce89be740b46258df315b234dc6758b2b210a41dc8598c25205a1e445798b0516c20ea46258d97166e37845378c7321663094816879115e6421456c8d3719d62cac1058a1f160a312c537869f03ea2c8c8508f3d197e42a48428ad91a6e33ac5958933143e33bc7bc897b20be420c76d8a0f206942a680390ab059e42d46c18ea098e737c474481e10aee40dc6979035197e3cf46398a0f215131ce6bb90ab02ce) (ReplayFast.packedGroup 6 0x2c1466e8dbd1d1207842bb8c8714d234bc65f89b31a3a36cc63e8caf1e7631247eb8de3166a435474a8dcf150a07b489f8dab160a33746de8e8903c215dc6978cbf1366347463e81ed0d8a2a141f48e6d0376316c6ff8da51ba232bc86a8b7314222dec61e8a3f21b6282c6938e59178a3f3c5b34e59984a264c0f686c5150a2dcc50889cf16f630f41448f9b17a22f4c5eb8bf11cb2273c14f8ea89cb33aec4fd8ed10c86011457c8e5920862d9c5da870b001e34f289fd0d3188d3a565b989cf1b562c1466e8dbd1d123f3c75490250e763fec4d48eb30292301c1e6913da24a3692693cd1f073528fe0f085771a5e32fc4d98d1d17362e846528da50b3a35027e5ca3f1f9530f661e8a3f1a4d28de6d58b0519ba36f474481e10aee321c5348a37160234bc65f89b31a3a36cc63e8caf1e76312476b8fd71bc62cd44e78b6f19d62cac8488ffb07d2435489d8dcf150a16042448e0b0d1606ec6c88cbd18b644f402e83e9180e238c6d28d9516222c3c89c8e94a27b3acc39d8ea8a27329e44754a379b562c1466e8dbd1d1207842bb8c8714d234bc65f89b31a3a36cc63e8caf1e76312476b8fd71bc62cd451b90d52272424489d8ffb1972373a51bcdab160a33746de8e8914d2321c0f085771a5e32fc4d98d1d18fa32bc79d8c491fae378c5b78b7b166a0e6c8998aed15d2347c51b8a3b147e30f48488ffb07d243545088ebf17462e9c6d28c4721c2169489b83d499730fa42c08489150a382c0dd8c5b13261a2c6de8e8903c215dc6978cbf1366347463e8caf21aa2dbc4e78fcf1d522d9c609873b209e238c6d28abb18c22f4c5ea8bd721d639642f58ef09cb3264c629868b1dda396465c8e56a2772dbc4e785ef1d521cec7594ff9941a3fe289ccd4f149630f289bccbd06a144d608c8be71ae144ce33b8ceaa26344c473e50ad8a8637da862ca45148243127f3c93f22121dec3498351193e345465e84850f6e380c7f38aa1153e2a7421e90dd215a163a898cd5b1ea544be5c68ede9ef33de47a9512d95522ab45f98af91da140563a09014a2571d046fd4f9d94d63e72747caab1a2a441c7474bbb9c72235473a4e819d022e5c5dd8cb715ee17840128f3e9a47291c6918f34a2532b1437a8eff00aa04fc7184cc996ee3322893c3731d51449624d8dff1aae380a642c627075233548918a9319b93f5e7eb89ab1909448e4ee8f8d197e34bc2bb8cd9165e2ce2890d11f13ba2a4c66e4f31943a32da691c4c7148a29046918afb1e61447e6978cbf1f1d447654282e522321a2c738511b95222a3c7eb8b34a1c316948834c1f97ce2a4454781671fae366c59a800d0b4a34548834d099b7e0dbc7978b5103be4452664c3491bf6398e783806c9c9f3a246de83a919aa33cc72783a919aa33cc7448dbd184a398c7978cc903961a0c7a883d9095e3422727ce5d13163cbc2588e6383be14f454787772232398c1d888d30dae258c7278511183d445e1f48d9b131a328c0068f17068a1a0c7cc8caf1d1236f46df8e8d16a244647978cc91cba300c4c58c8f222e438457c84af087a2f3c7bf511983be14f47774cc9984a314c7658e891b7a0ea47978d010f9637c42888cc8a22f0fa41c2831f1dde35142378ed4a22b14f482fc77720be3592889d0cd15263372888cbf315f23c6a887d10f0de1430e54284890c7e430c705510f91c6228450f9072a21b2e741a18e749d1f2aac5308d151e2a2f047ca510797ce441a7c9c3d71f2530f659584c7073633ac61e8e8f15fa2c045218d0aa21725cc6448c9f1e7d349e2638d26a20f441c7ca4ff7955e2aac7fb51099e9a441e1638ac8a20b2d9c5b4c39f16d142ce29e8e0b2166258a881c1371eb143fe13590ff1cd9440654282e50b7a2d3287fcd9117d200346cd50fd9876008c6ba50fb89122d32690cd21001943e657b85e11c213f0e76d8b391a3a3f067e08a651f863b627e0cfc11dad43de31d90e09c83355c6734b7f96fe3902814caf3205143d60848245136143ce64190d4a1e331247e0cfc11e752d1643e85a5168943be43e8b44a1db0d2475450eb95da2b9c76850e992c23562723cbc503ea391a873caf3063237da872c3151a85438e0be8d24a1c30c7c68d4d43955e2aac6a14cbb94c221f465d50df826e3aa47ac8c131856392a68bc87d0936169468b8e02a1bb1efc165865e9c33085c70c4d0796560a246838d3d176a2c8a86dca3714763afa7decadb19d633bc5918fbd21b305f461f50ad961e3b52639c603150a0b947388c57090a31cc85684c0a1af3cdc5328feea1ab2d0c7428f3b18fe29926c5cbed1b15434e3628bed1bb12d8e76886829faf3f5c6424dd183da1b146e88b631cd943465979085167632fc4d98d1ca19f321c5348b391a3a36cc6e790cf1892276463e8dad195e2cd45308f3aa19f2ce468e8db31b9e31fc7428ce5195d373e7eb8dcea19b320c7cc4ce598fa2cbc59c8d1c9d8b3e944bd89dd1e6d420e56c8d3719d6287c55f8abd125a3154722504b8bde40d27e7c00f1f9d3156595813718560dd47ac8ba9164535e628f893f20752c4e3b28c679466388284cc1f51989428650f90a098972a7c7294df38c062f9c31f8c61189a39ba832ca9d1ca5428685090651be6312c56c8a8502ce180c738868b0376316c6658d951b06056459e49b58c0637fc6268e709c3b))) (q (q (ReplayFast.packedGroup 6 0x44f45b98c7d195e3cec5428fed1d563fb48679143134634745428c7d195e3cec5488a8f1fae2cd422a90cd222628dc2c084891c161a2c00981bb197a319488a8a91151e3f5c59a84550b022a142448e0b0376316c3458cbd16962a4c0b38119136a45946ca8ed7197212bc5834cb98232122454991891972387288acda51416311c2d29163192605fc0128adc9d57343475584eb150a2dcc22a89cf02ce40945b585ab173a4452755cda51416311c11291811dae400c5d18f6118f616ac6138feb177630945a48eab08ea0b948594b9d98fa3e44623811902ce2a1422a90cd16962a4c5d38b9d05ca44747388b4903760dbc62d8e5d2172262c6524b9d823246243188e1c9fdb433c8a189a31a3a2a1489e8c7d195e3cec5488a8f1fae2cd48898dbd1fda433c8a189a31a3a2a1489e8c7d195e3cec5488a8f1fae2cd422a90cd222628dc2c084891c161a2c00981bb197a31945ce8a91151e3f5c59a84550b022a142448e0b0376316c0098cff1326314c3458eed16e643345a59113139e2a4c0b381191a4237fc6308ca51dae2e548b8910516d244745b58b67169216ac3e58e1ea2e3122408c8a93231232e470e4b9d9b4a2e7422a8581150a122470581bb002633fc5af899318a61a2c5a58a9322e2126c0f6915122b2333c76a8bfb0faa43e28b8ceed16e62d2c4e78ed7200645c46e2910516d23c9c5b3870b1d7137165d091891a4a28ac6e290be973b311c2d28c9322c605fc0128adc9fdb34347f68a8508aa059c7c88c47173a44527f6cda51fda311c8c0900322d93fb62758b73139e2e847568eff145544568bc8ed6973b273c2758b731d5a3bfc5d38a2a9c3f262c72e4d5f985636ea8c4d15923112f6e0f68bd317b63e6a7c8c16702323e428c2d15919da2d4289ec9a31a3a435463e8caea2f31b1487f518183da434a882c4eb001e44147fd50cf95222a3c8a18fd7166a268c68e9113219a33ec6b3897b21a2273c867918122f22dcc89d8c7d204a3f3c7548caf1ff61cec79d8eb31dae301c1e689a9029244f28bcc9a31a3a435463e8caea303450c4d18d1d15222a3c7eb8b3519f6359c4bd90d1219e131c8c08c7d22f245f45068a0f230a311a8bcc9a31a3a460463e8caf1e7633ec6b3897b21a2433c5b98a91151e450c7eb8b3507d2444c6de90cd1696273c4ce89e7152628dc8bc8ed71c0a357c5068a0f188e36945f381671c3e059c5f38a91151e3f5c59a85a507d22a4c883869306a2319465e898d22c63d4c0ac8ed49c3f34342758f6118f63b7c2b785ab184e1c2c187895d0fb22d9c70f8f69173a0dbc1eb8b4903be445450f91591fda353c72f8af317fa34fa8bec49b1346347463e8b7307d2444c6de89cf133a279c7028c07079a36945f48cbb1bfe059c623800d131a3c5c5af916522fa04cc187895d0fb2462c6ff898d19462d7c0b38be9093643345a5814922a2339c8928a1f179a18847f690f71456461c6ba518b9a1a092c2758e1b1ed215c429b8e22a313287c7f65187973e32928c2ccbb1b4932664ce830f0fb232647b45183817238d28c0c9a31a3a435463e8caea2ff2dbc754517d939e451c76f8b6709d62f144d48e52a2ab273c8aa517b9462388a53ccbe71b36417c0068a791a2a3e528bccf3b21aa17bc76b5173939e45ca8b4c48922d145de09b8a0d229945d64b988a51da545ce1258e26a2e32e8c5b7820b14163fac61290dea2df3f5c6f1516d96e628444e78b7b133e13ac63d8f2711ca3dec75e4f91844a16945f38f90a2a73b7c8a9516b9fae2cd28b4ce0b1e23004c62b8c65192605fc7884f6196de273c7b05167974e228477f8a2a9e633a345668f30a2cb2bb4574808aa2c72bb457483d4a2c32e8c5058f56a2bf2ba45768bc90b4a43ac25583d49f131694112874f150a18c463c8c6f22ba1a2c64982571ad53aae63c8cce9d87273c5bd899f1a923b0c7608eab1f120a7c5034fed9fda2d426b9cbe71ae54576632801322b71d3c7055159959a333a8abc74f1cdd34863a78d2121714556275909d1e4e016a8a9c133145545460a4877b1c0538165b989d11abe389c4ae8edf0e7638126afcb7313a207144c38d5ea29f451c0998e06a29728344e7899f0cb61aa44ae8f811dfe452c76f8b891c0d452e77f89cf16f60a7c8a58f02a29333246f84d7f939e26747308e2701fa261c7b48ee31d5527de28a8bad141e27c4730851713ee45246bf514d974e28aa8a5cb8514553c460128e9c9ae7366c006898d1a2a35cc64480251e212ca627589cf14662ca28a4c12d05be3e045035147939e003c5bb8edea28b016c7928e2a9ec313ac5b54b9d9b6a38ac71c8217173a3d824fac9fb04593fe65068ba716de273c28a8ff9174e1aa477f8e069ff339847fc89f516d616ac73a5143934634748785141853e3b7a72ccebd1b8e28aa693c1ed093601741f48bed21a616946388ab306a232f47778b190b1d3a5635a89d11d661fac713513f9396092c4f84a379b562c1466e8dbd1d1207842bb8c8714d228dc89f8d2f197e26cc68e8db318fa32bc79d8c491fae378c59a8b7b139e30f424d90d514222dcc74a8dcf150a1b1422a81ed21a601747368c4721fe1a2c6d28cbd1dde282c5d08b1921b6022c6b189fb146a3aea74acdab160a33746de8e89195e43545348b351d2a378a51fcbe91ae144fe61e8a371b56) (ReplayFast.packedGroup 6 0x43845f3835118ca32f44c688eb161e3d4a664ccc9171a3a246de8c851f4a25ea5c6ca8f152233246f18fd719f6359c4bd90d1167234748784cb59c0632d44b1512195f22fa4257843d1bf21a0c4c68f7f16be433e5998ce6a15334ec8548f7e9993332431383a919aa268c66c8577219e3a246de9121133e2e346e78a85152633746978cbf15222a3c7eb8b351f3227746df911319f6359c4bd89cf146e44f46648627075233544d18cd90aee433c7448dbd2242267c5c68dcf15222a3c7eb8b35152633746978f9922262b7466f83e90b022a142448e0b0376316c3458cbd141635dc08c81671ea245940ac8b3ca27b33cc89e8a01150a0fa42bb8d2f197e27745058d7702ce45e408c84eb150a291c5228a41143628546de8dbf1d16273c5498b6f20663d847838cfd1e62176c34c8f2d2256129c79a8df1183a342c5798e71230a056462b90b518e545e68bc90d6a27b337c8c090d720663cc47c44add87d2160454284891c16004c632868b197a06ec2d28c9322c605fc0128adc9993189c1d48cd5134633642bb90cf1d1236f4890899f171a373c5428a91151e3f5c59a83e9152633746978cbf1f3227746df911319f6359c4bd89cf146e332431383a919aa268c66c8577219e3a246de9121133e2e346e78a8515222a3c7eb8b3507d22a4c66e8d2f197e28544ee8a1919f6359c4bd89cf227a189c1d48cd5134633642bb90cf1d1236f4890899f171a373c5488a8f1fae2cd45498cdd148a30fc8898dbf146e3c0c5488a8f1fae2cd41f48581150a12247058993148a30fc2bb8d2f08ea04646bb8ba3196d3c0e5b783e90b022a142448e0b002633fc4c98c530d163bb462b8627075233544d18cd90aee2a4c7448dbd19ba34bc7cc8a151432444c6df89cf16f6267c7818b6f07d2160454284891c1606ec62d801319fe264c629868b1dda189c1d48cd5134633642bb8a931d1236f466e8d2f1f3236fc7c88c6119be2e548b38fed16d2307c88b4f039aee2eb45d18cb716d237c40078fcf1e0e3c9c7568e8d00da3dec7818e81140a337a89ed0d71ba230944288df1001e44f2664ccf3199213ac7cc89cf16de40cc7568f311dfe3e2466f8ba71455332686b81ed0d8a37448c08e6d184a337c0dd8cc918b637c46ff81f51aee2e8460ad18519fa04dc5154c1f9f9e37c265bcf99148232dc7f68cde9c83059c6a08be91c813a4e3548eff14552e3631383a919aa268c66c85771526433c7448dbd19ba34bc65f8a45187e2a4454791211fae2cd47cc8a41143628544ee911319f6359c4bd89cf133e28dc5c68a01141a283c66f8d771976435c5b78e9315222a3c7eb8b351b7a36fc8708c1f0d261ddc65b4e9399d233ca5c6ca93219e3a246de8cdd1f32189c1d48cd5134633642bb8d2f146e33ec6b3897b15222a3c8908fd7166a32fc8898b8d1aee3a4c66f85a5175a0fa44ee89e71a12435c24d887d17da43bc1a88d1513621edc60a914f1526433c7448dbd19ba36fc51b8cfb1ace25ec31383a919aa268c66c857722423e646978a91151e3f5c59a8cbf22262e346bb8e9319be16944f389dd1a12435c8778d150f6e126c43e869317da291461f8a411a9a32da8a7ccf3049613ac8a78b791fe239446038c25228a45ca674c24b09d63c1c34c84a6a29f13ac12583e90936169443e90ef06a226c460a89cf22823c1c71383a5180e38ac6128d16996f46246678c3b15ee17840128b2997f63d028a0c9cf16f6267c8a04d09975a273c5bd899f16de34248a0c65b0d5225747c091411e053a4e4ee8e891b7a36fc4f383a919aa452c5d08d0921ae3a4c5bc8b771be22ca46de8dbf196e21348a74cb7a30a33f409b8a2a965333cc5948c9d03ea32dc09b8a2a996f14445238a4514823a2c7468f31196e3cb479a8af71f2e2cc46858105111633a264ed18519fa04dc64e4e939742452c7448dbd1b7e273c4f38cd51afe301c7f6914f19e6092c64c8e1aa29f126c0a491510f6e05846788ecb18a62da48a78df09a132dbc2c28d7e971b2a445478fd7166a0fa431383a919aa268c66c857715263a246de8cdd1a5e32fc7cc8a1513ba28646df8e8b139e2dec4f38167171a059c5488a8f1fae2cd41f48627075233544d18cd90aee2a4c7448dbd19ba34bc7cc8a1b142a285c6df89cf16de454c66f8be71a122a445478fd7166a16940b383e9133e279c25090e1183e0d446818c07152a32f47498d7f21ea23ac60a865b1a6630b477380fd1c2d3426679824b09d640cc8aa8f0719fa3a3460383a50d3234246cd9185094e38b4006894d141230ac64a9176971b435c24d8cbb0a8a2fa46ff8cdf001a26348a58f1716be45947968e6319e6092c2758e1b19322e345bc8b8916ee339c7298df114ea30940ad811f045a3cbc4fd91291cb230e46914c9989d6273c76f85371931398e6ff898d16be2fa42a2849b139e05246a9912519ce37c46128b79001e398a8bbc7911bed454e5b78a931d1236f466e8dbf139e279c31383a919aa452c5d391671afe301c7f69153174e2dbc5498e891b7a337431383a919aa268c66c857722ee445a8a9ccf309d6454a88bc867182e059c1f48f99195e291c5228a411526445c5f58bdf1c9e323a7f6d18519fa04dc515513d96ee398e7318e00a19f273c4d18a8f15222a4c51b8d1d219a444c5a58dbd22863f5c59a90cf08aa)) (q (ReplayFast.packedGroup 6 0x3c5c242822d154a3efc6c090c90f22342256ecda5141e2b7486a8c7d195d3a5650789cf16e60f3474a4c4b898215742428f17198e312c1164d099daa2bfe21e831698eb31d418b51559db2320c7424d1196ce3fec4d48295127e147c09a8d109d2b3a547544d7f98be1302819d0331d1236f45498cdca06740cc6028a3716963eec5338a61166a2d4c5358d1d1d0e32fc3a8897b21a22c7c4fb8da51afe31f46574d7fa1aa44ec2f78c7d1afe311c50f8be71d1e347c006905aa0672dbc4e78a3716963eec5338a61166a29ac603903322aa3a246de8a9319b945566038a3714ce298459a8b5314d62aac5568d1d1d0e32fc3a8897b15322a5c8688b1f1afe27dc6d28fd3220e0d4465e822ca0673fec8198c3d143e347c8aa8a3716a62cec68e8e891b7a2a4c66e5155963e45545078aff146e2d4c6d287771f7d27de5d68b6f139e2dec4cf8a0f228227dc6844d7f96de28345d38ff91d2635fa51bc6270752335451b8cc916063f846df911319ba27744f18fa51f3225ec89189a319b215dc88f8d2f197e446c6d18dcf08aa2a1402e8b511dde189c1d48cd519922c0c7f08cdd1f4a25ec8918b6f16a227744d18cd90aee447c4f18da31b9e34bc7cc805d150a446c22a91131a3a273c8b08627075233546648b031fc233747d2897b22462d444ee89a319b215dc88f89e31b46373c5428d2f1f32446c22a91131a3a3a246df8b01146e160473991390d16264c0098b1119be3bb46298cff1aee282c5d08f851be22da47f6516199e613ac76f813304ee18c4738868b162232f46bb88eb181216948b08cde9ddf3ec424d86c51a4e43fc7368cdf1aee1a2c777846f1742282c60a4b518c4e0ea466a8cc916063f8466e8fa512f6448c4d18cd9222627742bb911f13c6368c6e781191aee34bc65f81ed1f6211d47cc8a852236115468e8dbf160228dc5a88cf30b023a345c68cde9d1b2e8c5058fec96a3273c8198e8d16a139ce54284891ce5368e6648b031fc2337431383a919aa3e944bd9123134633642bb8d2f1f3201744f189dd223e32fc88d83e92226277c6df8a371b4643bc6d18cc916063f8466e8627075233547d2897b2246268c66c85771a5e3e6402e89e313ba447c65f911b07d2444c68e8e89139e28544ef8a191d16337c506914b22a63ec424d8a3f1ac2398c0068b1919e63c5c12588eb1c3629d464c8b791c8143be6bb8a0f1a123ec424d90ef093601741f48c9d08de3bbc0f58d80a1df337c2d290ef06a232f47778b1911d5368e6648b031fc2337431383a919aa3e944bd9123134633642bb8d2f1f3201744f189dd223e32fc88d83e9139e2dec6df89df2226368c51b8c07230a33245818fe119ba278c31383a919aa3e944bd912313ba268c66c8577223e34bc65f911b1f320fa48898d1d139e286c50a85451f622dbc8a98cdf21c245e46798a0119d146166bb8a0f1a123ec44268277230a452c66f85a51e5a43ba8c2ca0f175a278c4ef8e271cc2461407e85171ed233f2796d13711d5454e6648b031fc2337431383a919aa3e944bd9123134633642bb89e313ba447c88d91131a3a28dc50691529d1733245818fe119ba278c31383a919aa3e944bd912313ba268c66c8577223e34bc65f911b2226347474489cf160236fc7458f2d0f7635cc5f38cf31ae2092c0068683131a34545af8c89185645d46918fb1093621f46738e03178a30948a44d2389d6273c5b790331dbe348c18783d71c5945e66038627075233546648b031fc233747d2897b2246268c66c85771a5e32fc4f189dd223e446c8898d1d0a8a2f9c7d88b6f22aa45e467951398e9e16947888e6c9f0b451c099914c9ed33da475d8f8512e93f866648da31b7a3a240f08a69190e15dc7f08cc91b7a3a248a189a31a3a267c89c8dcf150a2e746d28bad00ba29a46438fd7166a0fa486689cf16f6279c6d18b031dc633246de8e892286268c68e899f2272373c5428b9d1b4a01745348c871fae2cd41f490cd1696273c4d089e7149a2bec5808b03146e2dbc5d18f6116de30145d690cd141631f465790d52006273c5bd899f143e3b0c51a85bf1d693d8689e82250b4a45a468690331ec2131c2d58eb111c631ec5dd85bf169230ec8c4847522393b8e7e0849b03da1b146938dd11cda44f43458a0b197a3bbc6148619121a2c645a48d4b011623ac4fd8c091fd221940998ee31dce451c6e48f671352145c0c88e189fc3378c7eb8fe11a3a26cc6978cbe9fc325846d98fe113b22cec6ac4b5188ea2d4289ccdbd1d12268c5ce8da5141e33ec6b3897b15ba43546728cae973b33246de8e892286268c68e8a69190e3f5c59a83e9139e267c51b8b9d199236f474491431346347402e8a69190e3f5c59a83e9139e28dc89c8b7322fa01747448a69190e3f5c59a83e9219a2d2c4e78afb227617bc2638e05141a44f45f390e11a1a31ec2df8c3b231211bc53c517d9f82151465d8dff1ac244f40068b19141a3c5c8be88eb098e29d47e790251352449289ccdbd1d1233ec6b3897b21aa33946574b9d9b9e2a1408c8b111cda1b142c08fc11a1a2dbc8198f610b562e72588c11900ba0fa434581bb197a316c6ca8b11161e44e47774a798eee29e4539905ea2f32bcc09a851f1912327c1679029161e383256ec3cd1c0944f663e8c46990b09dc73e4b8d8b4a45a2870c5a5097a) (ReplayFast.packedGroup 6 0x2bcc78d50cb97ce44b434181591bb9443e08c8abb150a2a4c76a8b3d13261a0c6558d9b11022a8c73850fb977e299c31f8a37155643ec0098c650a3e324a587cc7d194a32bc801910ca1f7122454290fb152e382a5dfca67146e29945a98aa915b62aac5568a9319ba36f47448d1d22aa3f4c5d38bbf026e2c3c6d28a0b14552c3e3018a851576059c587822d110232f46554bbf946e2d4c5498cdd1b7a3a2468e8fd314ca45545d38b4b1f76299c5308c3d143e31f468f8caf21aa27445b68bbf146e29945a98a9319ba36f47448d1d22aa31f465790d516da274450f8fd3174e299c60b910f169604647dd8a1f1a3e122470e510f9b4a282c801910f177638e451589d110ca04cc77f8dc721960e743c38da91cd12efe5df8aa915b62aac5568a850c622c3a5dfcda51416400c8878bbb1c722d246128fbf08ea14f438f90c90f7e15746c88f15177e2c2e3018e6e961f180c0b3811915762a4c738868b132606ec65e8ed118b6163c6ca8b0f16163b525b1caa9155a416c5798b6296132c246a74a67946e2d5c2bb8a6516a62b6c5558aad14c2189c1d48cd514ce27a450b8a1b148e36ac7cc8cb11f5e3ee47448fbb1f6a347c35a81370e4234bc7ce89cb13be26dc52f8a0f1f7e21345c08cdf17da43143c88fe719e6092c70d8bff189630dc41f8d330b8a333465983d493bf2d5c2bb8d2f197e3e744e589e91f723ed4499863304161ad45228a4113c6277c5328b531f622e1c0b38b570aee34bc65f8fb11f3a27a47dc8fb5026e29846588b531f5e3a246de8f99229a337c5f38e8f001a35947e44a67946e299c5308b3516a629ac8198add197e1d444bd8a9313ce33746de8e891a3a43446d98b1f1d6e1aac7498e611d2640cc51b8b53152633746de8e891a3a36cc75b86ab14ce298459a8a6b15ba32fc3a8897b21a22c7c5a58adb15562ab42a28be920e23a4c5f48545157628dc5338a61166a29ac56e8cbf0ea225ec5498cdd1b7a3a248688b1f16a634745a58aa915562ab435a8c3d1e4a28347e981671bfe2bcc0068d3b1e36345478b84850726053456486d1045a021455283171f7d3c9651b8b53152633746de8e891a3a3adc6d986b500b63c943548eff187a3a4c5f490330d56299c5308b3514d62b7465f875112f6434458f8b4b15562ab45b38fbf02ce37fc006898d1a2a3c5c651822d21ca16846528d4b01fa2e3c7e98d9915923fec61588c310e2388a5b3cb4b1f761ad450f8d1f17d22aec5498cdd155e2aa45558aad16ce2f140b38dff001a1a0c78b8bdd0da22ff413b8d4ea0e341c45068fd302ce37fc00686831a76345478b848522122b24368822d1ff630ac6168bff154a16841258d4b10e2385461e8fbf010a0f4413b8d08a0e328dc5498cdd15562ab44e581671bfe003478b822d17fe16848388e1a9cc336947308a0f139636cc5a58fbb155e2aa435a865b0d5225742638ee51dfe3c0450f8ee91a3e0f348658da916ce35d45e28bf1023e2fe46c68fd31bae07343498c9f17ba001c5f9909d1c75398663e89cb141e2d2c5328aab195e43547ee8c771cc2307412580fd17fe26e46a59137026e41dc7f48fd317da3442625c84d1f9e40946f88b7903ea14446254b81941e2e8451549b79bfe059c0068f17045a1b445ff85a1185a34cc07e8e12970f297c5d68ba313ee283c2c28ac71eba30dc7138e61170e05bc4dc89b71f023e2c73a8db5046605a45c08daf1eca1d5471f514d941a453289bcfbb15562ab461e8a1f1f7e2bcc2e28d1f21920f546598ffca13b1d0c6a74d8d974242fc5c78f65158d36a65d28deb1eba008c6a44e1581a61c8471187171c2935065f4859d1a8635541a28d40971f2e6c5c74d9997d2442449f8c651a2a26343db8d991a813a4e8198a3716a62a4c66e8dbd1d1234746d98eb70d56299c5308b3514d62b7465f875112f6434458f89cb13ce29948aa8e93146e29945a98a9319ba36f47448d1d22aa40cc6d98eb70d56299c5308b3514d62b7465f875112f6434458f8b4b1b523634105909d141a3f4c7478be704b6003489b85ef16da44346528ff7152a42e289bccbf0ea225ec86a8ce5195d427651b8b53152633746de8e891a3a2b7465f875112f642742f790d519ca32ba84ec13713962aac5568e61213a2ffc4dc8ffb213e3f4c8838167226d3636532915515262b6c61e8c7d195e43540b38d8d141a3f4c7478be71fc6003477c8f529b1b17bc4e58aab155a389c6c68c1d01fa2ffc7df8d4b045a25346598ccc9d27369450785851d2636cc32d86a912ba287c8398ee89d2739844db8e9321aa33946574e9397462db48878e74a26f44dc1164ef9811a3be275bc9d921e53c8e65790d49b5329948aa89cb1b663eec35a895d00b636a42638c3d1e46287c63e8d1f195e43544ec85ef16da1aac865910d1d6e2d9c6528c270b7e2f7c2ce8fbf18761ddc2578bfd1e9e1a0c57c8f7e95bb28dc5ab85771a5d2e3e3ef8f56970f082c35a89cb1cc2389c4db85171d762e1c5c78e74a06740cc7448dbd15263372819d033146e2d2c5338a61166a29945a98a6b1526347466e8e87197e1d444bd90d1163e455456e8aab155a3a4c63e8fcf16ce2f145f48545139e32bc86a81671bfe2dcc006898d204a3c5c5af89a920ca08b2749c5451f762b6c5558aad187a287c68f81671bfe00343418d3b192a))))) (q (q (q (ReplayFast.packedGroup 6 0x287c8168a9d23063a240f089b51aed2a768508c0715b231ca8c1cdbd16c20ea461282d503ea0c245918df11e5e2ea45da918299bb3ee47918200952730247b64fa3a26a3e8c5498c4119ba36f474481e10aee34bc54e4fa395b233ac8508c07159e31a46674ffb95263fea86bcfa321ad333e6678dbe98e72a4c6394fc39f463f0a672cfa319c9404657b9000a0572a4c8154b259526189c59290111e552c9e5498b269f6733f47d94edb9f463b6a67dccfb19852c1e5498b069d3f2a4c74f4ea395263a8a750ca931d413bc65498ef09dab2a4c76a4b2f9f462cba5a4ca931691329e5498ca69e6f3e8c79b4d1f9a3e3eca646ca9319b92d865498b609e472cdc53789d91f1d3ee659b8a6f13b63e3a812c9cf204942f65d08a0b1eb12a765958a9d026e42f254eccc1136b42846038a851369362e89a8d8b153a30f409b8fb915b233ac50f8ca120593ee6660906b1b7a3a240f085771a5e42f25eccba1141628aa673d08d143e32848164a9d9f66362c89a82f7143e34dc68f908d1982365c5d08a0b0a6e3d6409b90c91bcd362e89a90a1180e2a144da4fc982b2353a7e5cfb31cbe347a85dd0bb02b202347e54cb195b2287c65890bb19d532c66df8acf129a333a817cb371db229bc81750dba1422cdc53788e31f1d44d689a902d2142301c6345135a142301c59b8a6f15b242344fc9135187a41ac6758dbd1d1207842bb8d2f197e3cf476c8ba71fbe28444f588e321b6330485d8a85196242846038d910c0639c2658c00d02ce3d4289ad1351bcd423667d8de119be330c8465135a142301c6344fd1931e3f428bfca0f138e1ad48bf89871c4d354e45a8d52947f17847a0501f9662407a887c571070238c2885cbef17ee442a8bbcaf322ed36261208f529c432ecc15e835f1c41419e09b90671c0d26ae4e79025172233b24f4c9e91c753d265fb8aef2009378e58f8de29f5f28c47b74b4b96de3aa26b3c2cd1659351e5f68f4a94e318fc7a54b4d9ce229c45a64ced832e319a6fec4cf17e238ea724c2250b4a324a81dc6c50b7a455a6a9cbeb0c9637727dbcaf11cf934065ab857714ca2e645d18c8f1db232bc7424d1997ee1a7c80f86911c753c267848d191a0233126e7cde51b9d2c1662489b3195e3cea883d03720693fee6538ceb0b1537ce50f902d1bce36ac6f98ffb20a642846038be7183a059c6cd800d1b2232548838b0515b233ac60e82b31f6e42ec6665107a06a180c5428e709be741ac6de8e8903c215dc5379061197e3cf461e8353160a36ac82990a1180e37846578ad919d62cdc55f8abd17ce30747ef81671be6366c81a800d0bde34546788ed9220e24fc6a9824d207639248158c8f1856209c612895116462d245da8b9f0e0638d2899d1331f6637f468f4fb38736162c50e8dbf1f6628dc6768acd195933b66df8fb3146e33b46a34fa392f61d4465f8fa319f6359a6dfcdbf1b7a3a245a590cd94423ebc8665053a0a628da4d3c9a7134225844d58f48a1f734a456d8cea9a5329bc6948a3696c729a4643916e93d33d0427a4a67935a276c7d0cfa11f1d26ce69c8c7d1a5e35dc65f89b319b13a1e7438a211a3928de51b8a6713d22d8c51b8b53152633746de8e891a3a43ec53381ed15522aac5568a851b122fa455d8a8503da2aa456d8aad221e44b43418dfea21f443c51f800d1e3622044da4d899b4a362409b913493d327a45308cb116a63ebc7448dbd15b62aac5568a851f92180c55c868b132632f48968d8b1da9291e4e88b7320493efe3188a85225a264c3018e709b1701741164fbb88de43726a1cbe312be350a5b1ca3716a62a4c66e8dbd1d12347487d8a6703da2d2c5548aab155a2a145b18d8918fa32bc86a89d114223eec50f8d1f098e36cc4fc8a0b226a21940998d8b150a30f489689930d5e291c7df4d8b987628d47c08dc896c728dc5a58fbb152633746de8e8916a6369455d8a1f1a3e299c54290fb03da2fa45b14d899fa62fb46c487a51b1635f43498d15153a220476887b717b2339a712cc3521c638942605051946a414289acba1141628aa871c4c721fa35d457d90e295bb35d45da8c3b21fa102c7634bbf97723b1a87dd0fb1ff628dc5a98a9319ba36f47448d1d1d6e29948aa8db314ce2efc56e8cbf0ea225ec5a58fbb226a36947dc8f2317c22fbc50f8d1f191a42443558f3911c6400c6728cae9e73082c79c83d71a5a41748794f239f722a4c66e8dbd1d1228dc5a98a67177e347487d91351b4a3fec7918a6522aa2a4c56d8aab226630f44df8b0f18fa082c6158caf15924354801869306a22db482e8ed51aaa3fac526895f1f9a0f5c7d34f23946e2a4c5338b4b15b63efc79182cf1b023a82646d155098e30ec87e8d7518fa28d45d88caf21aa400c4e88b6d0b7e3232791cc570c062ae6542847505ca39c27dcca9319ba36f47448a3716a6299c5df8d1d21f644d46d28ffb16963ee45f08b0f15713ce66da8feb06862db479c8f22961f3adc53291551b6630f463e820b212232bc35590d516da2c3a7dcca85225a1a4c5558ac9185626fc55c4a478c622a1423a843d111639c4734caa5062d2ae65548aad1f7e11d455c49bf94ca45545d18eb71b6630f463e820b01a6424465786ab21aa400c5b6904f1cea071439d89bf1c4544d65428aa915b62ab455d811917ce432c8879135001a) (q (ReplayFast.packedGroup 6 0x35bc52e8dab1b7a323450f8c2b15b233ac7d18ead1b5636f4646902d17d230ac3bd8db69d5b34e46358cfb03ba2c8c5f88621205a24b45ec4a5d9a5e32fc66f8cdd03ba40b45918fcf0ef642026b7ca1f18562b646758fa3209633ec0ee8b23205a42846038abf15b22af449684771c8a35bc3c0855d0cca1a443df8d870a7a11bc7788a5d17ea2f9471d50e7943e2b646758ca1205942066ed8df0a2072b646758df51f462d841d48cd51bc2440c6158c3d026e2b6467589ed1bea3e8c5b083a919aa3784657908121ce2e3c60e8ead1bea2d841d48cd514de308481b8f3d0aee07848538cf29d5b40d407e8ead18562b646759133166e29bc87890a1180e37846578abf157a314456c8ceb1b562d841d490a1180e36f46998c8d143e07748168b23216e11dc841811319e2157486e4c519d1207842bb8d2f191e32fc635904b1aee2f8c85d8ddd001a33c472287711c1d3ab66798d9703c2287c0ee902d0aee2c8c85b8d2f191e2f9465f904b05aa2f62881ccdf19f6423450f8d2f18d640b42bb8d3903c2428c67990799f4633ec846902d2096428460390ab136936de8508c07157e2af44968db71bb942066fa8fa316c20ea466a8a6f14da31b45318a0d163e441c61085771e7a429c84049ed9f4642845368c6d14c6272c4f68b2f163d439e6fa8b61075233548738cbf1a5e15dc0f090a719e5439e61e81370d6a3e8c5378f3d18d6412c61090351c3620fc4dc8f57172a2ea46158ad919d637d450f8b23208a2d841d490a1180e439c1678d3b1bba330481682d50f222f62853ccbf143e2b646759047214e40b2873caf31bee439c09a90789beb3e8c59b8a6f1bea414c8469035220632fc7ef8ead187a14dc6284eada1423e8c5378b37220632fc7ef89eb1bea42348299035141a092c4e585371d5a37d48468fa320a640d45378b37220632fc7ef853718a2131c6f38da1191a36f474481e10aee31ac6608a1120963ee4506824b139627e456288650266371c782805b074a386c4dd8f811c460a7c6e44ac5943e347c29b8be92142301c6f08caf158a2e3c6ba8c8f192237fc16a8ad49d5b33742758ead1dbe3bfc187917b1ed93146506824b13961ad409b8c511d89440e6fa908d1f46414c81a8a0d0496272c60b8a1f2206421c4f08d1f1712415c29b90250d6a04dc7b682011372386a6facdf51a5e418c69b8c3d026e1ad47d18b371b72412c67d853716163e8c8c190071a6e30f46dc904b19f614dc09b820b16c20ea48508c07165e3b6c4f58ec5174e4074658902d137a1e448558e5d202a12146128def1be12c2e81a89cb0496283470d8f591eda2e9c4dc8ec51e6d37d669b8c3d026e1ad47d190a11bc22cdc5378cbf19be3cf47ef8537184227b4762903504962834628ce1b13723db26f7c5110981412e8508b3714de3cf47ef8c2120963b626dccdb92059460e69b8c3d026e3e8c6358cfb0a6e42f2635d0a1166e29bc79e8fdf18420f3481a4ec5a14227ac8128ec49b7334dc61e813715b233ac50f8c1714de36e479e8cfb0a6e42f480390a319cd36e669b8c3d05122b646758a1f182e2cdc7d18b61075242846038a63184231fc81a89eb13de0f34803816721462fa46cd90ab001a26342428f1516be36e47238df11bda31ac5914ce79a6e30f41a98ad919d6287c7d190a1180e298c0b38be91b3642ac006898d090a3c545af8db92306339a635c2d519cf43745508e02936b12145f490a1180e2b64433877b1a6226d2762c9d913b6080256ac98d1527328c5af879f152526d67dd8ea0a14f219c50f8ad919d6077459190b708ee429a549ce53179a2a4c68d4fa38c622cdc7d189b515aa423476289b515aa42345058ba11f4642846038ad915822af46738c8118d61a2c59e88ed1bde3142762d0db197e3b1450f8d1f20ae04dc5d08a0b220642846038abf157a37d46158e0f0826315c5854ec59d8a32346de8e8903c215dc81750db966e29bc79e90db1db1440e6cb8a1f1a3e14dc881905699cf379c61e813714552b5656c8d3719d6287c56a8ca120592b564da8ad51f46287c56c8d3719d6339c51e8c4315e230f409b8d8b199637dc61590bc99cf287c56c8d3719d633bc61e8137187e339c61590bc99cf362c13b8ccb1cf52b5656c8d3719d626d47d18b3714de2b545678cfb19ce3cf486d902d1db237bc6c58f211e3e332c345801319fe43046f48df71cf62bc413b8ef098a33e8c8508c0715aa2b3c5428af31902314400981bb1e1a332c4e94def97e20b546f749b5936a3e8c54e49b5998242846038c692059411667787430da64112710ca331c412a766c58c5b2142301c89a8c809b17428460381bb0c0639ba89ad0a1180e1a2c89a81671ea144d656c8159011a2cf2790d0a1180e180c7374fa39f46287c8468d3715b233ac7908fa3211a40b489a8d8b05aa2a72790cb23211a40b46f08cdf1a6e34bc2bb81e11d1236f45b083a919aa44d417b8cf3187a034c67d8d8b153a30940fa83091be23cbc4618fcf19ba125c1c08e2e99c7338c5ad4ddb97e23c846ed4bd999de42846038dbf188628f461f90af04ee39ea857c84b192a335c2ae90af1b0d36fe5fa8af120093e8e6c5913505ee3e8c69b8b61075233546df8cf303c22cdc53790f1187a04dc5ec89b51aed36fe29b8d37187a04dc85e8b3714de43c41a98ad919d6) (ReplayFast.packedGroup 6 0x34dc6758d2f19de2c8c2bb8c3f03c205f47448cf31b7a0e0484b4bc380462f0a830ca6f197e2b3c667cccf205a4182537cde121422cdc5378ad9159e412c6358fdf13d627bc8998a6f21422cdc7ef89ef13d637848258bed18d643c45b083a919aa2b646608de120962fb48508c0715b237fc341834518b6379c4318c3d209637fc62d8863068a379c0068f17192a3c4c34181671bc22fb48508c0715b22bcc3c88d5d1bee3b54213843d1bea40f261ecaf30f22357476a843d22422a8418b4cc1998235dc50f8d3703c230f46758e8905121e447268ca119e62afc8438b61075241542a18c531be62b0c55e8511213137ce6f68df0a0ab32843c88cef16c20ea48508c071b0230fc51e8c43087a37b482a84c0a10f2f645915133999e287c8168c3d226633ac8438cc101a60a2457990bb001a1a0c6f98c952052365c83e83192126291c2c38cdd10e22b046298ad915862af45e28cc5204e309476a8e3104ee30ac73c4ac1a05637b459181cd1b262b0473c507d9bc240a46cb8c5315e62fb456c8d5d1bee3b540e68b231bda40ac5e2907c958309dc76a4bd9839a0b545ec4abf99421e4457990a113de27ac6f08b6107522b642ae86af192a36046fb8ed5039a10f47bf8b2317fa37b46f84df5862e2acc552822ca1b732fc86d4de795b212bc1ec8b3c93c337848508c0717ce059c6cd4f239e46278465f50dba1b63302806ca852019421e8308cbf18d6412c6ff8cc09f732d841d48fb9197e287c8438d371a5e15dc0f08e891bce34cc81681131bea2b646758abf1582168473b889b199632846664de79bea276c5978de7206a3ee465f8a1f166e421c69b8d2f0aee078456c8ceb1bc22d841d48cd52142301c4e282b319e640b45798d7919423cdc81c85851a7127166fa89db165e379c81a8ad91f7232fc8438d3719d6287c68f90570e4227144e18de12142301c57989c10b0a40b48038ca117ce42ac6ae8167090a3a84898843d185a0c5c6148e1293832b6459b8fb9197e421c69b8af31bc237d44ed8b2f1bce40d450f8ceb1a3e415c39086b5138a270c4e090a1180e3cdc5f68e1b141e401c6ae81671bfe42ec898868318b630b476a88631c2630a457f902c9af337845f68d789beb3ee465f90870f2240b26f3cfb9197e421c8508c0718d240b26f0cde11a6e379c65f90871bea378469b8a1f1a3e36ac6f38cbf21122b3c3d78cce9beb378469b8a1f1a3e36ac6f38cbf211237d46cb89ed0c423e8c6f38cbf2206378469b908d20a640d4506906b171e2d744da8de11a6e3e8c6f38cbf210a414c81a90a1166e2f7c5f189b8936b26d461590851bea365c8508c07166e3cdc2c28af3026a0c546608df71ab63d3a4f6d1031bc234dc8468fa320a640d450689ed1eae2e547d18de7197e440c6f08d37211a414c81a8a0d20d62e3c5ae89ed1fd233042ce89b5185637d46cb90a1180e2afc55e8f4f001a33c409a8e44a1133ea46978c8d211126e666085851e6d27b64da8c2b1bce32fc8358de1143e347c82b86b51a6e42347d19053206a28346fa8d9713da2afc55e89b91c3630745798cd2936b379c65f906b1bc2440c69b908d1f46414c81a8a0d0cea3db26f3cdf51bc234dc6cb8fa32142301c635904b1bce33044a68df91a7626d2835d1031bc234dc8468fa320a640d45068a1f1a3e29b453189e120ae35647e7902b1456378469b90851b5637d46cb908d143e42846038b37172a2e6c5d38ba116ba3cdc660879f0b3a21445e28fcb1e9e355c7294dab9b56440e6f08d371f46287c68f813720ae32fc8258c6b19822fa46fa8d971bce1dec8508c0720b643244968d3b19cd36ae6f08d37211a07745d48fa320a640d45068f589bc337d47d18de1195e2b646d58c3d19d604dc881906b1a1a40b2835d053211a365c835908f206a36f465f8a0d1d1231ac82581e1198215dc7ac8ba91736323c50f859d17d242846038b2320de1884549898d1e9d343650f8ad919d632846868fa31bc241e46868a1f220630f41a98ad919d62d841d490811a5e15dc0f08e891b7a31546128477073e12c45918df11e5e2ea45da80b91c69315662a8d0d1f46426a83cccdf19f631ac83c9006a13742846038ad910ce426c818843d0aba3eec74f4c55943e4204686877b15b233ac6779103187a04dc8508c0710ce339c69d8c550ef6219c6738d3b217a401c5f48d6898ab30fc51e8c4318aa282c8524a9397c62a4a840cd0d15b233ac50f8cef14de3e8c8508c07197e3cf48258c210ef640d45068c55188628f461f846f21ba157464a8d8098ab219c8508c07157e2af421e84c10aba33c462a8e4499cf42846038ad9090a1efc260846f087a3a82686ca1f22062b646758df5166e29bc7d190f116c20ea466a8de119e634340f085771a5e32fc66f8c6b209635dc8518ce6a2072b646758c3d1bea3e8c5b083a919aa378461591032102440c6158ad919d630f46fa8b3714de3e8c8788de11ade3a240f085771a5e32fc66f8c6b209633746bb8fcf135235bc74481e1166e29bc7d190f10aee34bc65f8c6b1aee412c5f48c2b21ce40b43bd8db6935341ac81589a9143e07745918fcb1bb542066798d971a1a078450f85771a5e32fc66f90e7209633740ee902d1f9e2c8c16a90809adf36ac6de8c8d21ce36ac6de8c8d143e440c6158ad919d630f45b083a91bc2))) (q (q (ReplayFast.packedGroup 6 0xb547954dfda05a04dc5958fb3228e3fec1d48cd5144233642bb8d2f205a04dc59590fb14123b046938a1f1a3e34948a38dfd15e61d0c0e682771cf20b3c2a1884b193e335c8048e3b17ee3b4a6fec13716563b0450490fb19be3cec76b8a37026e2cac50f8d1f1a4a451c6758af30e8609dc6fe8a1d195937f62678dfd192e39e2693cbf117de3b5c66f8f3a9faf40b409b8b2b143e3ecc4328d49146a371c7ea8f7b1d82347c6928a0921f62eb45348c87144234748788fc1227a2d8c7eb8b7b139e2cd475e8a0f1a4e373a760cfa1026e287c7d988651a92371c7608b6d0b7e274475c4ec1a05a04dc5958fb3228e3fec1d48cd521f6288466c85771a5e32fc76081371faa3ecc5018864934f2cac87d8ec09f4340b409b8fd516563ecc8a38ffb0752335487d8f291032238c75889af1f42269a501c9e71dd1282609b8a091fab40b45958fb3228e3fec1d48cd521f6299c6f24a09826e451c504516f95222a3c8b74c1185aa37f28a3ca1f1a3e2bf45808d4e941340b45108a0b1b8e3dec0998bad13f228246e489d1026e2cac87d8fb31ff60ea466a8cd90aee34bc65f8f8f146e04dc5958ceb1416371c7bd8133175a27e45048dc9143e3ecc7fd83a919aa3cac50e8cad15ee206c2f889cb228e2e8468f8f05074a30444d38b631faa373c50182e5186a438c2678bf71bee150c7a085e119e614dc3ce8e229d833e3c4d34a09946e04dc5958a1f1f663ca45048a3514663b048508afd19d632b47958bfb1742282c6e387871bd6301c3c8888b087a3dfc3578543098230946b384cf1bed359e09b8a1f1a3e3ca443484c721c635d40ee8d66a28f282c4fc8a1f1b8e2eb44cf8f7b139e3af414f91471342267c50589f9026e2cac6e38fb31e5204cc4328bad1ef6273c75e8a35214235246878afd075233ac68f8cd51a7a28dc8168ba11416371c3c38deb180e04dc40c84531eaa3cac8718791087a389423b82d519e63f0a69eceb116e63b7a575cb731725408e67590229ccf2bec6928d1ea28f26844cf8ba1141627e478283a51e52013c6e38787026e3ecc0998865175a3dec4e784eb228e3af476f8a350a2e2dcc5b785371a9238b47118ee908a61d9c7aa8e671f66008c0be8d489437285450d84a698c72904522903ea2b716048ad4ec99d92318c57587729f532c8c7d48ffa96eb1c2c5ba8d3c95a728dc5698acb195a2c9c6208cea9e8b1f542f08f449407280c4ff89f2a23b11d422a911c9c3b18c408c8e1c9f3707b43628f9a9bb308946ec4dd3980230bc6e94bdb8d8a2f6a666c31919992c4e5d981971625422e5f6908aa1d336c4874511b93c6446a51dca3b1f0d3df651d8f7c93ab27547c14b7f95162dfa575caeb15063062509ca191472284a675cceb0b1531ce23a8c729e93133c7a44dfd97ee37f26e8c4551ba131661358c58a2ff16148bf50e597c643927decba714552efe2058bbe935718444d550bba17619da694cfbd1a5131763698c5c94df29bc4d34fd59bca3f526c7caab155a363a830c2a705aa2134237855d21b92b665448a8b1a352cfe50f8ca72002162c5668b3ea143131c61d8d1e9a1f131c7d98d0e946f40b451b4de1931a335c71d4a6f93b23cda810cbe1204140b68168bf3156229bc6f090a1180e2b6483087a519021a2c65e8b3d0c0609dc02e808aa0c3418453790a1180e31a4667502da0c229bc8508c07205a2bcc5678a6f150a37846008bc92142301c5368bed0f4a32046be89930376318c7668ed1199609343018c69207a09445bf8e7d161a3d8c5e28b65077a34aa816cc69199f333c81690daa0c32b3c5378a852142301c83081bb18b644d2830c6031ce1306e2058c1a959f18c45374ccf959e333a537cde12142301c56c8a6f197e2bcc8308791166e2fb46ff8de114de32fc57990610f222cdc6df8e4d0f2242846038ad905e614f41848b5b011e17e46708c95076236044f0888b1da939365f68e4d143e347c8508ad920ae0f34597904719d634dc6cb908f2111415e8308de1166e2fb45378cbf1c9a1e4450f8d1f20ae0a245b083a919aa42846038a6d15b231b45318b1f220e414c59785771a6e07846758e8919e6328455f89e117b2425a6ffd0071bfe059c4a68d5d001a1a0c62d8ed51e26325478b8863087a40f46fb831715662a94550822d084e44826dfcde117da42846038ad9039a1ebc16a8df71b7e150c8578ed4a11f34dc3c88a1f1a3e415c1a98ba5211e2d2469b8f230f22287c68f90572142301c5b08abd1a5e15dc0f08e891b7a3cbc815801f1432285c2eb82891f7229b45318dfb1ab200ec05c8e82a05740ac28881f51e1208145228a410f7e1304237843d207d2d265a4801f207242846038abd0a2207d47848205098140e68158bb5070202e471a508fa18a423a823cde117da393450f90a1180e411c6509039212e0bcc29e830919c6278281ccca11bc22fb45ec49e18a7a0c243df4b37a0c229bc65f90a114da31b45318b370f222bcc6f090a1180e2b645f389e1129a3574341898d18b634ec81c8ed51e16218c673843d216a0c5c62e844b1cfd2cde8038b37079a238c76d8b1e966f428459b8b2f1e6e161481a509796c20ea466a8a1f1a6e34bc2bb81e119e62b646758b2307022e947448dbd1a3e415c1a98f2f003e425c5e18d62a12f287c68f905706a62d841d48cd515b2) (ReplayFast.packedGroup 6 0x2cac6758c1309d6003c1af8cf31be232b45f1839f15de2cc46e64a559442390c1d48cd519b22fb45f38a549d8f451c5958d24977f2dbc4e784eb1dbd27ae03889ea945b38d45168e2ea0771c7c81d4c979e86212a6fecbfb151537367a08dcc9dbb10f45e54add85aa451c5958e3b17ee408a7ebcbeb20153d165058f449e0b282c5154faf9f5e38ba6bfc3291bed29566bb8fc09cb7396c52a8e349407273c2758ede9efb2ddc6f64b9397fa20547bf4f959a2a3e525becd77194940b608f89e89e2340b47885169a05a45a2533d02d14cd3a1e8168e86960b40b458249b3a05a26ca8bad02d22e93e268168f88a28740b48a14cbba05a32ea672d02d19c940668169018a01f40b48074f339e6628da795cf2b146d349e7e38a3699b340b466c4e9da05a3a726b5d02d1ad53b4e8168ed29e3b40b478e4e91a05a3a42656ccad146d2ef68168bbc995340b46544ecfa05a3b3a68ed02d1a3936968168da497972be47bf4b0982ce1ddc7a84b7f98fa32bc67c4bdd96fe2f725f1d14716561f54811500d97c640328c0ca852301313e112825718de313c7244ff38942324a5e6c8d71e812ca657c85e11651427650f909d1a3d3e6e8168b2b1442390c1d48cd519b215dc69790fb1892450c79d8cf30a6e337a806c31f062a126c54281ed0d8a3e6c8064f459d823d127cdcf9b0d162f347f94f4597423d628a8c49b22a1383609a8af31656287c68f9147192a38346fb902304ee2c247a24a8b97962a2a7d0caf31f92356a51fcaf717ee28fa6adc2772016356c73c4a8b8d06322c5438a8b17b927ae57b8b311e7d31ce1e68e669a4b0ca48114b1f95222c7c59a4efba05a2a445478efaa13b1b4c84e4fc9943e347c0468fc89423131c50f8d1f1dd235d419487d5185640b451b8a11165643ec5108e430752335466c85771a5e32fc8a38ceb1a4a40b472183a919aa2cac50f8d1f21f628842758cf31a3a450c89e8dcf1c3a31ca692c96113fa36a47954c739b4a42f676090bc942340b414f85f11c860ea466a8b2b21f628847ea8a1116f613ac6798d1d18fa44f46578a0d1752381c6398cf8942340b459590fb1442390c1d48cd519b215dc6978cbf1faa258475e8a09142227e45068ba915d63daa639ca1115d5390e8a38e429c0b17bc7024e4396563ecc7fd4a599e7633e46248ed72276373a575c86502663e046e449d58eee1eec7a8516f9e7a3b648b749fd93b2399a62eca1f1a3d455e81690190b02455a7e2cfc5146d31166208a1d164d29ae5308a6b163e3112811d023146d353e6a78d1e9f6f40b43c88af315fa222c21e8f75192a3c746fb8ae31f6d36a68168cbf1e7a30845488a8f20322cd44c98dad0c062ae2504ccdf1e762a445478c4922d5399e7c78f2995222a3c8b54a43948628f457e8c429d7b3e3c8b74f7b9ef63af2760ca37026e2cac50f8d1f1d8229346a78af9228e33ac7948e67186a438c7958bf5087a1e447bf85431bed399e8168a371e52399c09b8b2b143e347c7608a4d1a9e2be47d991471ff60ea466a8a2119b215dc5048ceb21f6371c3c384c7026621945d68da9146e04dc8a38b2b19d631747954da99aea2e946d48f5f13fa114c29389a713aa3cac21e888b0f2237dc2a18b411efe25845cb8aea968334bc1678543193e2d046578cdf2042323a62ec137143e347c7608a4d1a9e1b4c7948af9087a1e4462e85431bed3ca68168a371cce04dc5958a1f1a3e3b045268d4f1f66451c7fd83a919aa288466c85771a5e282467590fb1e5221a46e38787098e21946158ee921c635d45d28da91ebe283c52c8e43165a2ecc6128cad06523cac66f888b1e7631cc6a44e67946e04dc5958a1f1a3e3b045268d4f15f2451c6758f2910d2131c6038f2b087a399c615888b1dd21e448718d75174a0b348584e67946e04dc8a38b2b19d63cac50f8d1f1d8229346a7888b146e04dc5958a1f1a3e451c7608a4d1a9e33ac795843d15f2399c8168a371a4a27ac4ec8137098e2cac50f8d1f21f628247d991471ff60ea466a8a2119b215dc6978ec1149a353c7d08ceb1e56349c6ba8ba521c610f46038f2910d204cc5d68b9717f632b45be8b931efa24547218e330f22280c6128d7e9ccf3dfc2a187911bed42c67218b2d172e30948584d2593ce269a693cd2717ea2be4117843d1b261a4c3e284f51c7a38ec16a87b11dae3cec66f9009204234d26a4cc491b9d3ba651b9147165633ac2678a1d1959269e816813716563ecc8a38ffb075233545108cd90aee34bc65f8fd510ca269c7744ec1946e3b0409b8b2b143e3ecc4328d491a3e349473391471ff633ac2638f051fae3a2456e902d146e3f5c7448ec1026e2cac50f8fb310ca352487d91471ff60ea466a8a2119b215dc6978cbf1e7a33ac0998edd1bfa309464b8bbf149e3cac23b869f19e637c44618b75168d2efe51b81371656287c7d988651a923f5c7448dfd228e3fec1d48ceb1e0a2efc6f8869f1e552b768718d7515ba2e945d88ec71e56309c75c89d11cca007c4d281e521921e44031855d192a3602732ca37026e2cac7d991471ff60ea47448df119d63cac4e88eb919aa3ca4434804f19e639944338295184618247848e431096280e6158137143e347c57990c91bed27467948869144d391667f8f0908ce391275ccf2910d230945134c97946e04dc8a38b2b19d6)) (q (ReplayFast.packedGroup 6 0x34547478f7f159235045cb8c2b1d4a323a655cc311a4e30d45558aad19561e4421e87771776287c87d8b23195e3a146108c311a4e1ddc5fe8fbf14d52eee6239069001a316c78b8863062e2a94553822c97fb2ea487d8b2b026e28345154cab943e34a45a98da51d1232bc7428c2121f62c8c6188d2715e230d45328aab155a1e4421e8c7f19562a145358c7517fa287c6948a6521f631fc5a98da51d1230c46938af1186a2cac1058b5507522eec50f8c2b1a522d5c6bb8a6521f62d4c6d28e8919de30c457d8c3f15e230d45918b2b06a62d545da8da7090a1abc77a8cc71efe2f5c5998d1b143e43ec5918a6517562e7c8aa90e51949346e72d8c25054a132c8aa89a505e6394a5ddcdf117261abc18b84c11b4e14f40fa8b8b1722269476c85ef17752ff66fb82cf192a3bcc2ae8317154a2a9c1164cab943e2d4c6948da51d12299487d8c7f18622c8c6778afb187e349c21e879116ae35dc5788bf3186a2cac1a98b5507522abc5548aab155a32ac78d8efd1aaa15747ba82cf172e2f5c5fe8df71be230ac68d90fb1656301c83b4d1b862e13045508aa7184a346c8c38e5a98eb43ec595820b16aa0ea45328c07109a2a6c76c8bab16da38e461282a500c637c45c986ae9d4b2e7c72d4da7943e30ac6948b531b4a3a2487d8b2319de30c457d8c3f1a4e30d4595835301a62d541d48cd5062e1304089853d184a34cc4d28e5b1b4e147c67982b3042e38c2618ca1f1a5230d487d8b2316aa0ea466a8cef188628f45d88c3f1a4e1e446188c2b1d4a287c57990fb1886349c6778a3d187e30d45548aad18e93a964d98caf04ee3a946c04c318f222bcc6fb82cf1de601746c74c75957631d478d800d13a931d63c8839313aa11bc3bb8c749d4b0b3c64a8ef30aba2d4c6d28e8916ae35dc7428c2121f62cac1a98b55075229945558aad18fe11bc02e8ea50b1e30c43018a9714d6437418b89c9184a41fc71a85ef22aa2e5451b8d69001a32546c04a37973e2e945ab8d77194a28dc6a1825b192a36047e34b5996b2346c0568f72990f287c87d90a3161131fe8038cbf1fbe31fc5ab8e851aee320a68fca1f1a3d353e50f8d4e95032a0453f822c94d329a4643914322d5282664f84131c9527e60388f40966b2fc408f8e3a9b5b36b459a4bdd9ea62a646ee4a139e76312479449d78bd62f2a71bc26b1bb92b7e56f8a8a98b3122462c4a6f8a560a9c6c34e0995ee1a2c4c981bb19963604778900b91163c3a75fcfc5159a05647784fad97ca03fc71e4baf95222a3c5de4fa9950229f47684c5d943a2c9c5668a1f1f523172611c7d51bed29065208a1d202633541d48c2319ee2ebc66a83a9095e28745938bfb148a34ec5844bafa0822cfc0f283d9175e27746198c5d14422d545a78447054a32a47d68fee984733541d48a1d164e2cc4611901303ca0f6475f8c5b10c61ddc86e4c23a0822bd425788151eee34ec5844ebf87b22752520ccd50752404c50e8a4b2082079450f8b27159a29047fd90a313aa1ddc62d886321b92ebe45a8df918b6218c86e501399aa0ea462e8e4306a6309418487b1089608c42588cf7169e28745938a1f159a3fec5918bb520262ebc525904111da2bbc75f8c2314a6289c5ca8277097a356c8058c2b068a2cb46188e0898472aec57788ed143e1ec4612830918ba2d3c5668ffb16462ed42588c231c860d4c5108b5514de2bbc4768a1f0f6230941848c5d169e2b347fd8b23176a12c42258c231c860d4c1448bab16e238dc4eb8a13034213cc5ee89f914120e0471a8c3104ee12f47528ea7192a34ec73e88971ea129be5378b8916ee25848b78cbf1a5e15dc65483811c6a30c42028b5d17be224c7a9898d1516322c6518bcf1512303275fce4306a6287c62e8b4f159a3fec5918bb5202e308c144820b14422d5475f8a531476401c65f8a2116aa2e245d58d071f8245bc1a48bc6947728ec5b88e3713ae284c2798d85051237b26c2cca91aee36cc8788d851c7227942f7805d223a3ca251dd007197e28845aa8fc122de35dc5bb8ca90692341a75fd0511c85404e67b8cd50752287c6128c5d169e2b347fd8b2319de329c59f9013187e32845da8c251c860d4c1448b55215a30ac1948e5b17562ea467d8f3d22de003c5ba8b4694df2d5476b8f3b14de287c62e8b4f159a3fec5918bb51c860a245108e3717ba284c0d08ebf1c860a246f64ebf995215dc6978cdf175227e61a989f903ba3afc71a8405147528265108ca90aee34bc5b88e4304162d545048cdf12c23cec4cf8c491b0a38e44f285ef097a44725eecaef11da0ca45f38d5aa23b44746e74bc7995235da80bcba50046289a856caf50f223c3c8564b4f969e2ddc5b890169a332f145a34c5f91da1e446c08c5f00c53bde609807119ee111c7004f0f97f610f47bf5009943a2c9a4e8c9d1039a2fbc57987911bee0b3c64f90091e96408464a855d1096335c7878ef71de6150c5e48bf71a323d246088f411c7a1ec45e38bc105f634d45ee8277162e2c54558808b0f160c5a6f1c96115222a3c6f14a4595ea10f47bb4d499e7611d46a45041964e31745668a1f18c63fec59f904119dd2c9e50f8c45164e347c8118a41148a2bf4580903e9ccb19b44e8cc45143e347c8118afd160228746318b269c933b1c7244eb9879e37da6e6ce8912c2390c1d48cd5228e) (ReplayFast.packedGroup 6 0x282c87d8ad7208a2abc78b8b2b126633bc5558aad16362abc87d8ad7208a3c5c6778aa3152e363c61f8a3d1a4e310c3c88bf5087a2f2c5524b1b845a0f546078b1b158e30fc6038a3d1a4e310c3c88bf5087a2f2c5524fd399be3f4c7428d1d199a30847448a6b1a66283c4e58fdd01fa389a837d11120de2abc64a8d1515ae43ec59586b516aa0ea466a8a6516ae2d4c5558aad136636946bb8caf1d1236cc59d8e8514d6272c8228dd7199a2bcc6238d33141a03f486a89d91c4e386c2f78bff107e349c76c86ab0f222fc466889cf189533466688df6a2232a145578c9515ae43ec6779111188628f461f8aa9156e41143188c8495532a145578aa9155a2bcc78d4b4f969e347a631cc631a3d411650f9044a1fb43f468f50e3a1c6347a7e5ca1f1f9543168628d1ea087410c68f505ba0b6347a864d0c91a3d428e50f90a29cbf397c68f4ca1943e3282621ca1f188534b66968d1e987730ec68f4a49943e2922677ca1f19dd3b8650f8ee09f4f3e9c68f4d759aea347a591ca1f164544465578aa9155a4442837d06f155e3c5c5558aad15322a5c116506f943e2b5c87d906f17d637743418abb155e32545548adb155a2bcc78d8393029a364c6c18ed4955f349c50f8aaf001a2b5c87d90b718362fac6ee4c1b943e2b5c87d90b7155e15745a98adb1a02310c74f846f21ba309416a869f08ee306c68e8da518fa32bc8019060983743ec595828916aa0ea466a8a651d1233cc6f888c318362ee45ba8b711e6d34065fa8af9087a3dd2557cd27001a2abc6808ff7180e42fc5578d27180e418285fcad716ae15dc87d8d2f165624cc5aa83a919aa32bc64789b3173236041678c9f1de6375c6c78cdf181e282c5635061943e3a1487d8afb18862b5c5958a6521aa418482e8ed89a03287c56b90fb20de3f5a557ca1f1fee2b5c87d8cef187e2abc5f58bf117de349c6038d0116ae15dc87d8d2f165624cc6108b3b1d0a35dc85f8cde9a0311d487d8b2b026e2d541d48cd514ca2d5c6808a6b136635dc63f8c471b663adc6529155141a2e3c70286aa955f2b5c56d8e9f17ea2fcc5578aa91d36349c117884d1e8e205457c8f749a03301c87d8b2b1266213423a8d0114d6283c6f54ff784b62b5c5f28a951fed2b5e50f8b570aee43ec595893316aa0ea466a8cef155e2b5c5558b2315a244b45fe8c07190e26cc5d28f5f181e349c694904916b2287c87d8d27194244b45aa83a919aa321c4d98b23174a2ff46038b2b12662b445798791192a39f46168df71e2e3d7c6078b5318fa34747448b570aee1c846778aab155a412428f8cb3045a3ff46798c3f17fe34cc0eb8a5b0ae238a25acccb304b6199461f8527191e2f845ac4d29943e349c87d8b2b12662c8c5688bfd180e44b45aa83a919aa321c4d98e691d0a11d46944c8797fa1ddc6934b1d97be36225fed12d16aa0ea466a8adb1a4e2ff44d98b1d190e00343418c95087a360476a4b1d9a4e1e448968b55075233545fe89b31a4e2c742428d3b190d2c7650f912d16aa0ea466a90fb17fa26cc6938ca119de2c7450f8b5516a643ec8968c7d1a3a3a246938ca109820c5c22589a5184a0ea466a8bfd13662b445918b2b06a628f430e8c43165a2bc46158df7059e42a42a14b1d987e2c747a8800d192a36025feca1f21f6349c6508cef17fa30fc51e8c43087a1e445528a1f1a4e43ec5918b2b19de2ff461f8791147a310c21e8af1174a328456883531efe2e5c719855d192a37dc61582cd216138ce50f8d2721f62c8c5958cef17fa30fc3c88a3d188610f45d28ca116a644b463e8d1d1d122b441a98b5509820c5c612844b1c6618744d24aa589561abc552831697fb349c02e8cb39b0232cc6c74e69974a283c7ae512d943e43ec6938ca1143e32bc7428c2121f62cac5918ad121aa32ac621912d14d639a457986b514ca2d4c3c8843d17fa301c4268c751db23a248278da5038a31da5feca1f21f62cac5918ad1195e43546558c43087a1e447428c21225a29ac5fe8c4719de2bec61f8e6915e60d4c5558fe5143e43ec5958b2315a232bc86a8cab188610f43c88e85184244b45358bfd188e33bc57d8c3f1cd22bcc1a98aab14c2345464a8f151e2e40a46fb8c2b154a0c5c24286af1dea3dfc5eb8f4d178243945be82cd21613f9612d855d1eea0c5c2608b9717ae2a845528c251fee1eb45be8c651fca396a5becb57174a2e7c5be4aa595562ab45528aa7045939a650f8caf15a243ec5918b2b15562ab485d8d270f2243543bb8b0902ce32ac0068c5b18863c5c431843d1cd208b2896ca85225a264c3018ab91a4d32ae2df904d97624132694cc2114d52b466938791143e2b446948b550752335487d8cab13662c8c6778c3115f630fc6938af1186a2d5c2bb8d2f16560d4c21e90cb19be2ea43bb8c87001a1a0c62d8c951efe218c6fb8b97098230ac6128e5a95a3287c7428cab1a522d541d48cd51366349c3bb87912196287c5aa83a9195630c46938d2919aa26cc643843d143e43ec5918cef18622bec61f8d2715e230d4595835314ca2b5c568800d0d06316c64a8f191efe218c6fb8b97098230ac6f48c250ef6396c5d58ed8a197287c61890fb164633bc57d8c3f1a4e10f43c88d2916aa0ea466a8cab13661ddc5788c3516560d4c5ab857715562f9c8348d31219600343418c25150a)))) (q (q (ReplayFast.packedGroup 6 0x18c45e98bd108aa2a1408c8e710d16264c0dd8b1121d6316c0b38ef102b23d42626ce71189a31828a1d06f1d0e450c6e78b6321e2268c68e8b7e9b3742ec6fb4a7b8f2235fc8114b63a0de301c74391431b9e268c68e8b631b4a0f3467c8c7d195d2d8e74389a31a3a29a45b18a7b20de3a1c8a189a31a3a29a45b181671512451c5f48d9b001a3c5c6e78a0d138e2dec8978b8517122e6c7548ca5130e0a7c18f8e1b1d762ffc4fa512f9c86381c6e74a7b997644f2878d147138e2dcc759873b1d512d8e83791471d0e268c68e8c7d195e2962743ce87197e2d8c8378f3d21e2308459c8d1c9f9341bc5f88bef19f63fba80bcb23202e2c8c5258fc92085405e6968afd19d53e3e83789dd1f1d2ec651e8bb1202d383e6498a7b1c1d3ece19482cf193e16946494a97959a2a5a52aca1d20813f265808cea9ceb39445b78ba71ce93b1e52391469e4f2bec6774da9a0de32fc4fe8da8943739241378d5095f72bec61f4ec19d82286a7eaca850e9e0b947054a3d86a6451a724c289228d3b06214914696d7034c8a34be39266451a6a7c633228d390e09b91469ca3082c8a34a898d6a451a543ca8715123942864c48922b541a68348a991ea52cae8378f3b142635246248b4d1b9d451e8a38b2b19d63cac8648e43059e2bcc8a38b2b1b02353c21e902317f63dda721d06f1df641bc64f8a211c860ea466a8cd90aee34bc65f8f3d17c62dac7608e4920de288472183a919aa33647608be318ae327c51e8fd51442390c1d48cd519b215dc6978f269fab3cec6248dcf1faa3b1c5f68c889fab44f468e8cf31faa35dc7e48baa9c933b5c7e08ed91e76347466f8cf31c923b1c6448dcf14aa3f564b089cf16f63f547d98bad225e283c8b9865b0d5225748a08f811e022e246e48deb146a3b82760cb6b17c6258462b8ec117122dcc68f8a3d1e8a3f245d54f45a0de302c72183a919aa3d1472183a919aa28348a58f9b19e614dc89f89a71eb13e6e5108d1d18fa32bc86a4f459b9e2c147cd8f449a3f41bc4b08b731442390c1d48cd519b215dc6978cbf1fdd3b068378b6b17c6258469d8c571442390c1d48cd519b215dc6978cbf1e7a3b047e48bab1db2347c72183a919aa288482d8d1d19e613ac29b8a0302660c3c7b6505b9f822fa482d4ec1a0de258476089cf1442390c1d48cd519b236946bb8b0519e63f0427585371dbe04cc1878a3d1ed92eae69d85451bf13db66e7824b141a388c5188f6c947b18c43628a3c96d72dac8a38b2b1446408a5b5cc9f17c625845b78a211c860ea466a8cd9098e2dac5d5906f12c2288472183a919aa33642bb8d2f098e31248a18b051e7633cc7608caf177e337c3598ec71fb640846ba90e3191e0e047c94bab975627dc6d289b31aee33cc6578bbf1fa604cc3788a11229a44f46448fdb172a35d41eb8e389757315c6e78a850c622d348a38b2b19d611d47954b6b96d62cac8a38ceb0f223caa5b5d06f1f92451c5958ceb17c625845798b6b228e2cac6758cad12c2288472183a919aa33642bb8d2f098e32bc63e8d1d19e613ac5df8133061e2eac61583291dd2337c6ba8ba707ae3eba5d5cfc9228e2cac6758af31bee325487d8f2a96d73cec6248d1f1b9e3f4c5088df7192a43ec7954a11a28e2cac6758cad16de273c72183a919aa288426383291dd228446ba8b6b1dbe2eac2d58133229a44f471c8d1d07ae33ca68fce1d1a3d2f8e8378c9f15e6288472183a919aa33642bb8d2f228e2cac6758be3026a38146248f3b195e38347f98cdf1d8226cc7e48df70a863e8483781351442390c1d48cd519b215dc6978e0518923cec5f18af3195e327c7f98cdf1d8226cc7e48df703d63bcc8a38a231ad610544b58d269f4332b42f08d9d1e823a7c5eb8fa09d833b0458d515b950a456a702cc571c0a04d46e78a8522b528f6542874f1c1538168378e0517c6258464f8a211c860ea466a8cd90aee34bc8a38b2b19d628f47068691026a2f8c5068f7b1456451c5958ceb12c2452c7958a0d139e28840998dc71d823fe457588491b4a27c47358dcd16e63b7a515ca2b172a288472183a919aa33648a38b2b19d6131c5d48ba1174e35d46bb909d1f822b747954f7b92c228348a589cf16f63f5471389870a2e2bac5158b8517123dea51eca3d136627dc7f98cdf1e763b5c7958cc7109a4542897d06f12c227dc5108e430752335466c85771a5e32fc1e68fef19f23c9e5a28cde9ef73c9c7bd4aeb8a2e261c4e78b7b1faa04cc8978aea9c0b3f2469d9147165633ac5848f2a9ff328347fc8e05134d416e7e4905b15323d4a693c3e902ce23aa51ecc471fe716947f94e0d97c638326c7cbeb0b223772509d06f14252a5e50e8b26954714447644b1b9742282c5154aad8dda382a555c6750a6e3dba7e9d06f0bde33e2876cb77138e43b2701d06f1e76312479485450936380a71bcbe91c6d29a68378a689baf41bc7e78ebc96a70e041a980d311862ed42238a2c94cb0e045d486751edd31ce8378c731cd143668378efa94fb29f453f8e6ca1fb410c86c90fc96ab41bc5738af51e3943ee0068b0898772bf45808c3f18752d5e7958f33159a33aa56bc2fb17952abe66c857695f72bec621511195e618c46fb506fa0de44445578c951a2a2b5c5ab857721f634bc59586b516aa0ea45328b53208a375c7e9906f1742) (q (ReplayFast.packedGroup 6 0x305c5108d311a5e15dc66c8cd51b6226ac593853709d641ec5c48f6f16d60ccc5188c2516ba388c5ef8c1d1e922c9462e8a41003e336a6d8cd3118c62aec4b08db1172a2ea45cd8c5d16ba362454f8b549b6334c46318537155636c40068f6f06662d745ef8d88953f2bbc54f4eb995de0b3c75c8f3e9a6332fc6988dd122de2e9c5538c5d12c227f47c690d31e7a308455d9001229a2bbc54f8c611521374665f8d3112c2434c55d8dd117162ea462e8d530c2233b26a9cb2715de2a7c6a98b249ba3318c65f8f3d184234c44b089fd0a6e25846a78aab141a36c4548800d1c6d34c665f90d31e7a26ac5938aef0a6e42442758a4720f62e247b78b6b146230947118c1d1aba2c948208d31116a2d1a869cf3d172a2fac5f48c5d154e45bc5238b46954f1bd41eb8f6f16d628c421b8e309b5b007c66d8a4116493e567ca8cfa95232a445478dac953f2fdc5454b439e76284c4b08ec716852c4665485769907133c5aa4d8f8da61d0c8204bbd899e28fc2a18bbc9bc316446f08d8e97a733345904ac78faa2d52631ca97217605640468c631ff5319e1af8c669be321f46a38d1386522d527cac5a521463e5487d4e518d062c2277bc9610942268c65485771a5e32fc4e78faf92c221f47548b6f16e63fba5decaf3026a39946fb4db192c2017c6d88bbc9c87095c5644b1b9c862c6a555ce4315552f8e87691469baf375c8a34b5396a6451a532ce4314c931ce5f18c7296d7390c5b58fae9cd32f8c7344e499c923bda7bece491ef935268378d48975f41bc5d74f599c863d62893d127228d3c167218f04a09b41348a34cab9956451a516ca3d16d628b252cd14720de29628abd06f22ad3bee8378efa968341bc5a049fda0de27f2733d06f1ccd33e68378cf89d7b41bc75e516fa0de45ba828d051228d2d2e5a59146935726ac8a34c6798ce451a710ce21228d3f467e8914696272c4c8a34a47948e451a788d06f1e2145a68379168a21f2dac8875067a0ce451a676cced228d3a5674a9146a29b390c8a6517fa2fe451a8bad06f22e93e268378f88a04b40948a3510d9ca2443289dd13b228d437e86f9146a0f741ec8a35091a122451a80ace51202940668379018a01f41bc8075077a0ee451a80ece432039417682e91469d533aa48a34fcf9f9e451a759ceb3228d450e68991429d1337c47444f9f9c92285450c8c25023e3e7a6f5cbe31bd53e368378f8c9d3b41bc74e4ed3a0de3b4a78ed06f1e393a468378e90987330e48a34bbda0de2ef25d0ccf322853b3e8378ece9e7741bc79d4f3da0de3cf2544d06f1fbd3fbe8378fee9bbf28f46ef4d7b9ca235ea703ce431c0d289e51e8a269bab28f46ea4dbb9c8636ea6a8ce491aa13dbe7218f6e9ed7390c7b54f5f97c63d7a7aecbe31eb93d6e5f18f5a9a9f390c7ac4e5d9ca239726e0cd4f1b81370e6a78dc2965b28f45964db59ca236d2700ce491c0138d651e8e349c632dac7184e2f96d638ba716cb6b1c5938ae5b58e2a9c4f2a247134e2396d6388a6fdce49134633646548cf71bf62ddc1a48b3f14a6354257acaf516a9446e7c7911a96ab28745934dfd801a2d546fe4ea395d209dc7514e0f804a383c64482d917ae3d02627c74f189d383e2508e0e9a3b451c5d48b5294d319b451f4c118f5e3042743cd772279369651e8bb5088e0e0471a4e558a223952652ce95228d3a267449143a2862a64652514397c641bc8a18a85194a303c6d28e8714d2268c68e8ba10e9e2b1c74389a31a3a29a46d2914317a6320c5884bd3a2863a1c6528da514d2268c68e8bd317c62a7c553805d150a1d3c7368d910aba06ec665801316be264c6078ba121a637448678bdb227a282c7aa8c35160e30d417282d5062e10f487e4b07960e2fcc57c8bcb1da205dc2c38e7c97a7400c63e8cae958f2b1c505913d1bb22f448af8f88960f06ec5838acd1f8932968a38ca5228636947438a69134634745d08bd313f62bb455a8ab316f62eb44e790cd181244f45058ebb146a0a7c5a58fc120de18c4603874f0d8a39b40dd8ccb00262d7c24d90cf1abe38246c08fb7160d357e6af85271e4e3caa6afcbe31c86282c7aa8c351bee0ccc6af4c09980e2acc8698c091f8143368378da51d0e450c53489a31a3a2e845e989fb194a2bb48668a5114163e2489e4a5197c6451c4e78b7b1342267c5d68ebb1bd63d745638a5111ca075452490751d5d32968a18da51d0e29a44d18d1d17422f4c5598ca51fea40347e08fbd227a31c4318915c9f7b390c7de500d9d0e29a480691429f7b282c7de4c7197c231c2604d06f11c633e463e8cae97432e645d08ca497a7450c7438a690e9e268c68e8bd31e5630241728e709813390c6d28e8714d2268c68e8c090b4a44f45058f56a19f2f5c8674e71980208b45428cbd0d16320c5954bd39c862f8c5e991431d0e29a43a789a31a3a369454286311ce2390c3a78c090b4a29d489e8c6f141636ec3458d9f185632f480b8dd322ca41146754e71845a32f43458c6f1ce208943628c07227a3f0473a8a0b213e237c8634f2798763c9c6754b118d8a400a5e9d1431d0e29a43a789a31a3a3694652831f045a32f43458c6f1feb390c11286c5227a3f045058fbc97432e8c5d08fc1227a07b47fa4da59d0e268c5e98da4a1ff1b1487f4bd3a2863a1c5348c4d82322a143a78631189a) (ReplayFast.packedGroup 6 0x1b145428e6c9e773cec6248dcf142625844e38e7314b215145f4849b21aa46047638fcf06be456c50989611ce6296486a8fcf1d8e15147cc8a971ff62c946508df91756355c341898d090a2e845af8cf703ea43728adc3a919aa456c7448ba1178a052472987b702c233c47658c5316d23ccc3ea901e94b3284c4b08a591ce604645098e03150a18c45a64e039ce606ec75f8c5b02ce365275fc68b1ce625340468ebe9aaf284c0a48e7321461dec6fc8d571c0543767398be9152e3e647fd90a321ba2a842378e5314aa2ccc76e4e739e76284c4b08e731dae2dbc4e78ea91ce6284c4b0913b19aa0ea41af8b271d0a31e452c4e859d0a308450989610e763cec7378b391ce63b5c8488ca9139e2dbc89e8d7720063acc67c513da27633541d48a1312c20d7c5938f3b1ce63b5c89e914d164a3cec6248dcf0c622a1489d8cd507522a5c7048b2a9cdb1d3c7364e73a27633541d48b251cde3a146108b391ce632a47cc913b19aa0ea46538f3b189240ec6e7902d172a2fb45f890171c0e3d22816d13b1d0a308479d8c492076373c7378b391ce632a45098961205a44ec66a83a9152e3e647fd8ca120023a8c509502da05a44f46bb8ca519f140b666a83a91f3240045778f3b1892373c5098961139e329c54b8ffb1c0e419c7e78ba9182633dc81690169d47344c5778c89193e31941678e791d462fec5224f49a27a35dc5078f491cd237ac5a1518196e63aa281dca1d142640ec89d8cd507522a5c7048b269ce7284c4b08ec721a940b65988bf1208a133c8164e6fa27633541d48b55227639bc7398cd5075211d45924e739cde44ec66a83a91426258452c884d164939be89d8cd50752284c7378d9119e239cc59291810ef627342f087d514ed273689d8cd50752219c5924e738b0211547394e6fa27633541d487b71cde1edc5098961139a454452c87d5139a033c8ab801319fe284c2c088390522258486a8b73227633541d48f990bc22ca45b48a77167e33dc612826f001e3542737c993164a284c8a891810b0211540678e6ea303284c52c8960939b44ec66a8b2507512ece5d98c66a27744ec79d8a13139a460450989611c8e284c4b08c0514b244ec8618a129c8f42445d051819dae46043bd884d1a2d460650989611e7631248c08dcf138e21f45f68ba117c62d143498d1521aa1edc24d884d16e6391c8678ea91d12450c60983a9164e2bdc1948f40a303460450950c38e9e169454290c317a208942d28f11219127364e6913a9e232f244c990eb1e21273679d8a13139a311c5098455044a25842d29091150a2e848b490c317a2457a623d1811dad2736509896114b2284c4b090d5164a0ea48ad89cc9c1f1784707515b9d8e3f3c5d088511d112736509896121aa27345b98ea90e76345c6038eb29e930f3467c513ba2763d24509896121aa2dcc4e68f3b1d520d7c8ad8a1312c243544e68b731d520d7c609913b08aa311c24d81ed14261b144b090251f9e2e844288e731d12004c1d48b5f164e433c57b87d51e85456e76b8b251e660ea457b90911f9e18c45d08e8922b61f545988bcd132544ee6238f4921aa3cec6248a1312c2373c89d8ed71d8e2c945d083a910a23f3c7444c479426258486a8c471d8e2e82623cc471e921224509858108aa258486a8b73139a3aa4609873b1d66301c739801319fe29dc3ea8fc4988f3cec6248a131b9e44ec76b8149026a3a146108f3b1892373c7a48b3919b23cac7e28acd19d6311c64d8e87164544ee86a8a1322762582623ce07188e3a544d94f499426258486a8b73139a3cec6248f49204a2e846a48e851842284c4b090d516e62ce466c8dad1aee44f48128ba11e92273479d8c49029221343bd91510f6e05846c88cf11d96314c8ab8b691b9e2e9c7e78ea921be3a246098e870752392c7328c5c9a933b5c89d8b4b1b9e35247e7835f08aa16045428e731b961a2c4c98eed18a62da474483a9152e38245934dada1aa3d2450989611e76312474a8dcf1a9236b45238ba09b5b2a14509845521aa3cec7cc85811ce6372c345899300263bb46298b5f16d2454476b900320ee417474483a9167e222c5638dd29d2b284c4b08e9521a93d26509896110ce3b1c5d04ba7941e28345d34b4380463c9a520ca971ff52e9e4d98c469cbb2dbc5d38e5c9d0f2ea45d28e8695932d545118c63964e2bbc6988be71a26318c6ad904117f63ae456b8c9f1a76150c5648f53003a39e2698ca1d164e2bbc5698d3119f629047c68ca712c228845a18cdf1a5e15dc66c8c63152e3d2462e8dad070236245ae8b9f080a2cb471a8da5149e2e0c5cb8cf7167e3c9c2f58a571eee37046e189bd201d36265778abb17be36243418a8b1bfa3b545708d5a9e9328745f58f48948329045c4907a9e933d2469a4a41968634c466f8a4117d631745108d2f0aee33646d68a2c948329045118b54948328845a18d3119be34bc2bb8cd9148234d462e8dad14592f4e64a8bd29a6b2c9c5778ad318c6320c5fb8d5b20822b5c71ec7c509ea38ec71e87451a692b5e56b8f40948329045938aef14422d0c6988cdf1a5e15dc66c8c631b5a36240068683192a3334590910f183a36c2520cc5d1e932c9c5fb8c8318c6362469d8eb89b6335745928f0f20812e4612085c5226128b6275838120f62e445164dad99aa305c6d64d3198c6))) (q (q (ReplayFast.packedGroup 6 0x3402808ca21159234bc2bb8cd919ee28645a18c8320222c4c0eb8b21183a3ffa828ca21159234bc2bb8cd919ee28645208cef20a22d0c6418a332022329c58981d716423c9c61f8cd70e3239e2828ca21159234bc2bb8cd919ee28645108ac91a5e15dc66c8cf720a22c4c5928c1d202228cc5a18b3f1906340464a8df694332c4c21b8a19142a3e3470089cf16ee449a589cb1316aa3b045a18a21159234bc2bb8cd92002414467b8bf91496295464190111822150c0388f40a0033b045a18c8320222c4c5258a5520022fdc608854319ae01c47a04c119686320c519901104ee39e266bca21159234bc2bb8cd919ee2d0c525900117ee29546318d31200e2c946418a3319aa0b3c4258cd718223eb45ae8b9914a630940bc8d87105e336a529ca21159234bc2bb8cd919ee230c5298a4b18c6305c6fd8d51201e2dc45558cfb22dd2c4e5928ec116862cfc6418a33215a40025a1cca71592318c698900718ba2d0c62e8b131592318c6989007144234bc2bb8cd919aa2c945c98a4b209a2ec48208c27184a007c66d81e518bd2e4e6538c5d164a28845648d2f0aee33646318d31200e2e9488d8cf7070228cc8088f27167e0b345c98815165a1abc612879100c62a6c51e90b0968705f45a14a33948232845924ec19d8243145924ec19f1a424463189cf09d63b045198c3919f63ec45938a21159234bc2bb8af313ba33647cf907b1f1a424463189cf09d63b045198c3919f63ec479e8b27140228845648d2f0aee28544ee8a191a62401c66c8ba51c923df47ae8cf7164a301c5988d190f22395a7cfcc5d17ee3e7c7e480711bae33da72bc51103ea395c67a84c0a0f730d47c6909118c6273c2758ec1146630e467d8fb1164e28845648d2f0aee336466a907b1f9e38b45bc8cf7184a388c5988c2b0702407c62e86911669388e711813f0ae2336c5908b251f2e0e3462986af20353f266418fc913d13e365648c631a62401c7c68b1b19f5318e5aa8a2318c6363c62e8a231a2628845648d2f0aee33648038ba516a633dc5928c97111623b48204c9795de2cc40388c9722ed363e4b98bef1446363c75c8aef17ee2b2c5108ac91a5e15dc66c9021212a38ec5778a2304ee27f271dce79059e212c66b8e3b169a305c4ce896113a22c925a6d00f1f9e2d3467b4e2d9c5a28a471549fd95ae410284ac543212a38f275ccbf7193e3ae2564ca59159232fc79e8c2112c227f44ed90e90f3a26ac6128e31164a299465f8ac91f1a29048228961182e2742718ccdf0a6e38c24d5ca59159232fc7c68a6516aa2fdc52089ab14ca2d545fb8cbf15923e3479e8c2112c227f44ed90e914822aac5ca90049357337c5f79005a08a4012564ca5914ca2b2466f8b551446344c60b8b271b1e2fdc75c8c9f1fb627445924ac99ce613ac56489ab204a2c9c5c48b1b0a6e2fdc69c8f6f16d6363c1998c25191e2f948024a6594b239cc62e9009070229942758f59197e29948bf8a471ccd3d666988cdf204a2ea47ac8d1d16f228b45058f6f184a26cc5178a31164a33dc6ea8e231f2e30d40eb8bd310713ca679e8ed91e5145fe65f8a65164a4244804917f148232847518bed1d8e3fba8bfd0911f622fb48628ea294cb296462e8cbf1e7a30844b089fd13b643a45328cdf164a32fc80483291f1a2904650896122ee3bec16749db93b63af2717c79d1c6338c421b8e2e969b1a7c5924d7d950a08946be511b976a111c5134f8f9f1e446c7c689dd1e7a2d346e7917f17c63ec467b81f51a323e5a805caf720152d3654282e508ea2d3256fcae115bd39b66108e6d0752335475f4f3b93462abc79e4e6d9cda3cec61089dd14422a5c7fd8f3d197e401c69787770aee336466a8e6518ba35a452a87bb08de428c006834518b62ebc4b083e91ac2446474b8edb19b6300c53981cb1cba3e52851c9dd1ad2295454b8ffb1e7639b46108f3d197e401c85189d49ad3277479d8e6d18423cf465f90071a5e15dc7328a971ff6428c6b48b09144233648098af50eee428c80c8b931efe3774006898d1a2a32547858e7f10ae2b1c6cd4e7f944232a473f8df11a612c263418b089ad3308479e8e6d197e401c4ee8f3b1a5e15dc54b8ffb15ea1ddc8518a211ad240647bf8ddd1912308479e8e6d197e401c79d87771ad932260068ca91a2a34c46898c889eff2f5c21e8f7e9ad31a0c5844e658eee2a5c7fd90a314422fac5648ca91cca11dc6b48a5517ea37826b4cbeb1ad2263469d8cd71c7629bc5fb8e9c9cdb30847368cd507523cf465f8d2f0aee2a5c4ee8ffb14423cec7ba8c4314aa11bc5b98edb109a3c3c65488670ef6311424d915102921edc65a8cf105f62b1c53b4b7391c64172787ca4712c2311679d8efb059e39b466a83a91eea360452a4f759e7639b466a83a915ea2a5c4ee8ffb19423dd42a18f0f18893dd679d8e6d19aa0ea454b89dd1ff632846108f3d197e34bc2bb8f7512c22dcc8bb8a21158e40946544f75994210f457a8baf1eea2fec8044e6d98423afe5108cd90aee34bc65f8f3c94272bdc54b8ffb217636746ad8a549e773cec69785771442336466a8b2507513cee6108cbf1e792abe5578cbea00b320c57990051c760f3c27a8f4116a928265048f4a9ce732bc52c4aaf955e34ba52cca591ce63cec50981bb1d7e316c71b4a139e7639cc52c85451426) (ReplayFast.packedGroup 6 0x2e842758ec71f5e3ecc6bf8e79168a161c13b869317f6410a79ecf3d143a39b459c8a590aee345c80b8d2f195a31e466f4f3d92c239b459c8a590aee3cf44b08fcb1db232942d2887d168a1a4c1a88d15197a1edc34883e90936458c5f8917517422fe45648fd117c6373c5bb8b2e9e7b34bc66f8f3d168a1a4c53d8fd118ce2b245cb8bb713ad29ee79e8b45193e0b3c57e8b23202e32b457b8a7b16ad345e542874f1a2e2fbc2d28fd9044a37641a88c9f18ca32f40098a951532458c70589b111d622041e78ae522163a7268bce6d167229642bb8d2f19bd3cf62d28e6d167229642bb8d2f197e3cf457e8b2312c23b1c5d08d171446408a763d0911d8e2d1a68bd017195a12840128c93193e0b3c8144b7792c22d1468a869117f22b245bb887d0f6e126c5f88ba109d61a4c83b8c071a2e433c61282d514362d5c7998c4315ee2b5a652ce6d167229642bb8d2f19bd3b668368a698b4a25841f48e731e7629a45d09091168e3b646528dce94d32fbc884869306a229a465e9163144a3b4a836ce6d167229642bb8d2f19bd2fc65f88621104e41b27e5cfcb17d62bf45918b011446408a4ebc9d71a5931665428c5896032fac80b8b01195a397c29b8ba11ea6367425e90429cbf2fac80b8cad15fa2c0472f8abb1d7a362471b8be9001a2b7c64a91109b1328947368b3914b215dc794901d066636246474ebd944a39b459c8a590aee3af45068d4f173636246474beb9f96397c5f58bca9e77335479d4ebf99aa3afa597ccd5165e2a2459c8aae9d7b3af4548506f99aa41bc8a389a319b215dc6978cbf21aa3f7c6578dcf19ca43b46794b0599aa41bc5824e7399aa26cc7394f8b9bca3e2a564cac91d11296666a8cd899bf337c52c4ba199aa2e82874cde51d7a43a2647cc8f1ce53ac66f28ebd1d6132466488e729977335452c8b3919b215dc6978cde96033f2c52c8cd51cda2ce466c85771a5e337c72f8be717952bf657e8b0120853ca666a8b3919b215dc7948d2f197d397e72f8b35197530fe6778b01148630fa59ac1671ea52fe65fc8b349ea733546158a1d0a6e3f2c5d08f5317ae2fac80b8cad15ee178409a8f431096308a7a9ccd50a6e2e845128c2b1ea600343418ae7159a2bdc5948d5b1da92b9e64a8f1d15d22b9c73c4cbb9f9632ea72fce5f1f9643fa72fce5f1f96344a87fccd51cda2ce466c85771b2a34bc65f4d9599aa2a143a7896102ce365487f800d1b2243245d09091148e435a689ccd51cda2ce466c85771a2634bc65f4d1399aa25848338ba116aa059c1f48a251ea6003464a8f1722ca3c7457b813518452d5666a8e731cda3cf459c8cd90aee2e545ef8be91c0e373c76c8c8f06664072833c9cf09d6291c8338a891b9d41a60068be720d1397e72f8cbb9976296466a8e6d167233642bb8d2f19bd32ee66a85a517ce25847368b3919b215dc0b38cbb1ea6003468a8d2f221232fc5d08f3d2122291c5a34ebd99aa3af26f2cde519ab3354564c3a91ce629645648b551a26288465485771a5e337c51f8c7d164a42f46bb4a3f94b2344c5648a2116aa32a42bb8d2f19be28fc0ee8c5c964b2c9452c8b55135e2b245108ca90aee34bc65f8f3d1842276c86290e91a26337c51f8c5d175219d47b750c594b239cc5648a2116aa32a42bb8d2f1a26337c51f8c5d1752431454b8bb315a62c9c6c48c8f06663dba592ca3f218a31744b08bb3164e2c943c890fb192a360c52a900b1ca136560b38d9496ab2d54563813515e643146fb85e1215a2b1c09a82cf109633fc53b90d8a15b2c947398a5916aa288c2f08c25158e2bcc51f90c518ba344c63e8a21215a29641cf877b09622d542f08c25158e04d45798a3f18ba344c66a8cf719b62ed45a780b914822e7c5138e3503ba337c6538023200e366c2a18f4117ae284a856ccd90aee34bc66f8ba903ba45dc856854320823d045cb8bd71c6a356c5178d77141636ea653cca7147e317459f8f271b3a05f48034b9f94b228fc8628c5d1a262e545d28b9f1752337c8038b5d0b3a3de251fce7316aa2b245108a3f18fa320c6bb8ca9218a2ef2641cb5515e643145f58c831ab62b2c5118bf720822b5c3418beb163a3f5c71e4f7995e61e447bc4a3f963629645928c83218a344c5648a2119be34bc8bb85770a8632a451f8b5495df0f347334d139a26288c5aa4d139a2643145929177059e2bbc77d4e4590ce0e7c2888e44979740643418bdc97f72fec5e549a191c6399a577cb2715de26841948b269343431464b8b2495df2c9c1948b2715de2b244d08c9f1c1e25848628ac9001e3bdc5928fb322ed383e67b8ba1026a383a4d0cb2715de43141678d7f0f222c92588cc7d1ce526be75e8cd507522b244d78b1113413af64d08577135e33624d0c9a11a5e32fa4d0c9a113b23af2736ce6d165d276e4ed8577135a379466a83a9159232a24edc9db1a5e32fa6f2cde520de299a4edc99f13b535f61728d7ca18b2c948628ca114812b265928ac9218a28ca564ca21159234bc2bb8cd91626075c5908b25183a318c69890071cf6320c62e900916862e945778ffd059e150c62b8f0518a633ec7c74e7b94422b24697857719b22c4c0eb8b21183a39ec5798543143227e48044e7b8b8a39ea4fccb3113f128665928a21159234bc2bb8cd919ee28645198b4320a2293452a9011192a)) (q (ReplayFast.packedGroup 6 0x316471b800d192a3c648888adf1bd12a167368b3914b215dc5828e73162235dc50e8f3d150a18c40ee89cf217630d4794901d16963f3c1998c1315922bcc6478c9117be2c745c891311aba1a0c7648ae90bd63b525d4cf3d143a2ea40ee86751edd39ce7398e6d167229642bb8b051a5e32fc85d8c351b292c165828a0d12c230fc1f48acc941b283458f4b05960a28346e750bb9cda2ce452c90bb174242ec6268e7297432c446bb8e6d174243a479e8a1d1752077433a8f6e97433cf450e8ba917422bec79e8a1d03ba39b459c8a590aee10845428af31c42273c57b8c591e5240746ef8b4b06662b246098c8f17be2c745c88f3315461a0a5d0cba10dea40947b78a2f1ba92bde57b8f3d143a07747368abb167229642bb8c591e5240746ef83331592323c5988bdf15162c7285dd0bb1c0e30fc7394e07943a258479e8ba91c0e373c58283e9159942ee5068b1e987f25847368b39187e29642bb8d2f197e42ec5798f3d143a28940ee906716aa2e845ee8135001a32546118f1c959b39b450e8b3914b215dc79e816703ba2bcc6978cbf20ce2d545d08acd026a003469d8d5d1e2e45948118d9d1d41283650e8a0d1e7a2ea40ee8f6a959b2bec5ee4a1d943a2b3465d8fd516ae40643494cbb9cda32ea5abcb57187e39b47ea8de317da3cf45ab8e6d167229642bb8d2f197e3f546f18ba5134242446508f4b17420f5c7d58d7aa1233f546f1909117923cca848d09117412fb67948bed0f4a351c72183291da6264c8808f3297932bdc5428bc90c7e12240128acb0bc2324c5e88bd71c223d0c74c81bb15592d5e5ab8e6d1faa378c6008b3914b215dc6978da89fab378c3a78fd5187e08946278c7919d631ba7eac5a5044a2a145e48b5708ea3f546be899317a243ac7c44de39e7a39b46f18c731e7a2dec61a802302fa30ec6778b571afe3afc5a24b7b92c22dec79e8ba5193e310461f8f3b168a1a4c4f38bad18862ca44fc4c73963e31cc61a802302fa30ec6778b57167229642bb8d2f197e399c5778e2720ee2e84564851f2052325c14a8543109639147694b29994235fa4fccaf31e660ca44fc8b291592446c5d04bad9bc62eb479e8cab146a2cbc7588dcf1f16283c5034c9f9d7e16945a28351193e32f416783e922c62d5c6bf8d8111162cf25a2c961168a3b1c5d0851f1fe5325e1948c969e972bcc5428bc90c7e147c8148f4b1ba60b3c5e88efc9aff1e445798693193e0b3c6bf91771cfa2b8c7694c739e7a39b459c8a590aee31cc6978cbe959b28745664afb929a42ec5ab4cef95f633ba566ce6d159a337c73990691a2a332a66fce6d167229642bb8d2f19bd2b3665d8e6d167229645888d77159a39b459c8a59162235dc5f38bca959b2534799894d159a3caa565c63f09122a1456580250bc229c46828a0906a231943e88eeb002641647b85069a0d2332c1a885a502ce0fa465e8d451d3d332e4b08f3b199529c60128a70a1233cf41c08e6d21220f5c71790e899d73b4c4c94acd959a42ec6754e43913a390a682c5e1004a122431f8d049d3f05640468e9e99972f9c6654f3d9cda3cf459c8a591f962c4458d8d769e7b39b47e58f3d1df632ec7ae8b3914b22c446bb8c3516462fbc59c8a59162235dc5b68693193e0d446aa8cbd15023ca43d28d03180e31940098d150f6e15dc6978cbf14462b2408f8a871d9e29fc6374b23964640643494b2396462bf4692908b15fa2c8c59c8a590aee34bc65f8ba313423d7c6929021191e149c733905d1f4d3d767368b3914b23f2c77d8b111aee32ec79e8c35163e378c5078b3914b215dc6978cbf15de389c7ae8f5b17422e545cc8c0f191e0934884869314fa0d42845d08b1e512a065f78b3914b215dc6978cbf186a2e8c4d08f5f181e2a045d18b3914b215dc6978cbf13423d7c126889d191e288c2938ac91cce417461d917513d63b4a540ca811d9e2b6464785271cce417461d8b4096db02645b64a7d9aaa32f456c8a811d9d340e68a8c651a061edc0098a7c9df73cf47368efb18a62c8c5ab88ed1116410a629cbef12c23cec665869307d20d4465e85a522c62d0636987431da9332e2d28961168a44247638ba09df72ce452c85771a5e337a79ecfcb1cda2ce452c8f3d162232ec6bb8efb199607347368b3914b23f2c5888d7716da327c167911099972c8c57e8d25167229642bb8d2f197e2bf45918ccb193e0b3c8884ccb99762f2459c8a590aee422c7948ba313422a148888af3059e150c6658b4118a644345e88bd517ae3bf47d48e91151a374c31f8ba1212243a45ab8343202a36d45648c251ca944367a5863f20462e844fc9091159243a45b8910c9ba7324c3768dd2944741dc7334b6d967229642bb8d2f197e2fbc8458f4b20423ca431f8c8f13422e8484890e9221a2db47334fab96da399a53eca7d1f563a425abcb5714463f1277dce6d167229642bb8d2f197e3f2c79e8b111aee2c7c65d8de31c4e2e848148efb059d389e733824b141e389a58fce6d151e2c7a713c3cd1c4d378e73689cf1396378a79eca1d1e7a39b459c8a590aee405c6978cdf044a1d3c6158dd2a02f3cf461589611cda2ce452c8577202e3cf461589611f9641b47ed8d150f6e1a44534887d09362fe45f88ac916ee41ba80bd0171a5e32b465f8cdf1e76273c57b8faf1fe6327c16790289f5f) (ReplayFast.packedGroup 1 0x287458d8e6d160a2ea48744b05960a39b459c8a591ce62c446bb8abb217630d450e8c0b1e7a30cc5128a8517d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180009000000000000481000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180009000000000000481000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,96,103,106,156,159,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b48,b51,b53,b78,b79,b87,b88,b93,b102,b120,b121]) rfl
